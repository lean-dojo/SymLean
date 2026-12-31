/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.HypergeometricReader
public import CAS.Command.SeriesSearch
public meta import CAS.Command.DefiniteSumSolver
public meta import CAS.Command.HypergeometricReader
public meta import CAS.Command.SeriesSearch

/-!
# Reading and enclosing series

`readSeries` writes the summand of a series as a sum of hypergeometric terms over a polynomial and
proves it, with the rules of `CAS.ClosedForm.IsFraction`. `Series.bounds` proves convergence and
bounds of the sum from a certificate of `CAS.Command.NSum.certificate`, and `Series.exactValue?`
proves the value of a series whose tails are found exactly.
-/

public meta section

namespace CAS.Command.NSum

open Lean Meta
open CAS.Verified CAS.Polynomial CAS.ClosedForm CAS.Tactic
open CAS.Command.Algebra CAS.Command.Telescoping

/-! ## Reading the summand -/

/-- The data of a quotient: the terms of the numerator and the denominator. The variable is the
first coordinate, and there are no parameters. -/
structure Quotient where
  /-- The terms of the numerator. -/
  terms : List (ClosedForm.Term (0 + 2))
  /-- The denominator. -/
  denominator : Verified.Expr (Fin (0 + 2))
  /-- The proof that the number is this quotient (`IsFraction`). -/
  proof : Lean.Expr

/-- The variable of a series. -/
structure Index where
  /-- The first index. -/
  first : ℕ
  /-- The variable `k`. -/
  k : Lean.Expr
  /-- The proof of `first ≤ k`. -/
  proof : Lean.Expr

/-- The point with the variable `k` and the facts about it. -/
def Index.frame (index : Index) : Frame where
  m := 0
  point := mkApp (mkConst ``seriesPoint) index.k
  facts := seriesFacts index.first
  quotedFacts := mkApp (mkConst ``seriesFacts) (mkNatLit index.first)
  factsProof := mkApp3 (mkConst ``seriesFacts_holds) (mkNatLit index.first) index.k index.proof

/-- A reading at the index `k`. -/
abbrev QuotientM := ReaderT Index ReadM

/-- Run a reading of `CAS.Command.Telescoping`. A summand with parameters is refused. -/
def run {α : ℕ → Type} (read : ReadM (Build α)) : QuotientM (α 0 × Lean.Expr) := do
  let build ← read
  if let some parameter := (← get)[0]? then
    throwError "the summand contains {← renderTerm parameter.value}, which is not a rational number"
  let index ← readThe Index
  let result : MetaM (α 0 × Lean.Expr) := build index.frame
  result

/-- `run` for a reading that may fail. -/
def run? {α : ℕ → Type} (read : ReadM (Option (Build α))) :
    QuotientM (Option (α 0 × Lean.Expr)) := do
  let some build ← read | return none
  some <$> run (return build)

/-- A value without a denominator. -/
def ofValue (value : List (ClosedForm.Term (0 + 2)) × Lean.Expr) : MetaM Quotient := do
  return ⟨value.1, .nat 1, ← mkAppM ``IsFraction.of_value #[value.2]⟩

/-- A polynomial. -/
def ofPolynomial (value : Verified.Expr (Fin (0 + 2)) × Lean.Expr) : MetaM Quotient := do
  ofValue ([⟨value.1, []⟩], ← mkAppM ``ClosedForm.Term.value_polynomial #[value.2])

/-- The sum of two quotients. -/
def Quotient.add (a b : Quotient) : MetaM Quotient := do
  if a.denominator == b.denominator then
    return ⟨a.terms ++ b.terms, a.denominator, ← mkAppM ``IsFraction.add_same #[a.proof, b.proof]⟩
  return ⟨a.terms.map (.scale b.denominator) ++ b.terms.map (.scale a.denominator),
    .mul a.denominator b.denominator, ← mkAppM ``IsFraction.add #[a.proof, b.proof]⟩

/-- The opposite of a quotient, or of its reciprocal. -/
def Quotient.neg (a : Quotient) (rule : Name := ``IsFraction.neg) : MetaM Quotient := do
  return { a with terms := a.terms.map (.scale (.int (-1))), proof := ← mkAppM rule #[a.proof] }

/-- The product of two quotients. -/
def Quotient.mul (a b : Quotient) (rule : Name := ``IsFraction.mul) : MetaM Quotient := do
  return ⟨ClosedForm.Term.mulSum a.terms b.terms, .mul a.denominator b.denominator,
    ← mkAppM rule #[a.proof, b.proof]⟩

/-- A power of a quotient, or of its reciprocal. -/
def Quotient.pow (a : Quotient) (c : ℕ) (rule : Name := ``IsFraction.pow) : MetaM Quotient := do
  return ⟨ClosedForm.Term.powSum a.terms c, .pow a.denominator c,
    ← mkAppM rule #[a.proof, mkNatLit c]⟩

mutual

/-- Read a real expression in `k` as a quotient. -/
partial def readQuotient (e : Lean.Expr) : QuotientM Quotient := do
  let e := (← instantiateMVars e).consumeMData
  if let some p ← run? (readPolynomial e) then return ← ofPolynomial p
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (← readQuotient a).add (← readQuotient b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let sum ← (← readQuotient a).add (← (← readQuotient b).neg)
      return { sum with proof := ← mkAppM ``IsFraction.of_sub #[sum.proof] }
  | (``Neg.neg, #[_, _, a]) => (← readQuotient a).neg
  | (``HMul.hMul, #[_, _, _, _, a, b]) => (← readQuotient a).mul (← readQuotient b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      let product ← (← readQuotient a).mul (← readInverse b)
      return { product with proof := ← mkAppM ``IsFraction.of_div #[product.proof] }
  | (``Inv.inv, #[_, _, a]) => readInverse a
  | (``HPow.hPow, #[_, _, _, _, a, c]) =>
      match c.nat? with
      | some c => (← readQuotient a).pow c
      | none => ofValue (← run (readValue e))
  | _ => ofValue (← run (readValue e))

/-- Read the reciprocal of a real expression in `k` as a quotient. -/
partial def readInverse (e : Lean.Expr) : QuotientM Quotient := do
  let e := (← instantiateMVars e).consumeMData
  if let some p ← run? (readReciprocal e) then return ← ofPolynomial p
  if let some (p, proof) ← run? (readPolynomial e) then
    return ⟨[⟨.nat 1, []⟩], p, ← mkAppM ``IsFraction.of_inv #[proof]⟩
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      (← readInverse a).mul (← readInverse b) ``IsFraction.inv_mul
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do
      let a ← readInverse a
      let b ← readQuotient b
      return ⟨ClosedForm.Term.mulSum b.terms a.terms, .mul b.denominator a.denominator,
        ← mkAppM ``IsFraction.inv_div #[a.proof, b.proof]⟩
  | (``Inv.inv, #[_, _, a]) => do
      let a ← readQuotient a
      return { a with proof := ← mkAppM ``IsFraction.inv_inv #[a.proof] }
  | (``Neg.neg, #[_, _, a]) => (← readInverse a).neg ``IsFraction.inv_neg
  | (``HPow.hPow, #[_, _, _, _, a, c]) =>
      match c.nat? with
      | some c => (← readInverse a).pow c ``IsFraction.inv_pow
      | none => ofValue (← run (Telescoping.readInverse e))
  | (``Nat.cast, _) => ofValue (← run (Telescoping.readInverse e))
  | _ => do
      let a ← readQuotient e
      unless a.terms.all (·.factors.isEmpty) do
        throwError "the divisor {← renderTerm e} is a sum with a factorial, a binomial coefficient \
          or a power in it, and the search does not take such terms"
      let terms := (← instantiateMVars (← inferType a.proof)).getAppArgs[3]!
      let polynomial ← KernelReadBack.decideByKernel "nsum" (← mkEq
        (← mkAppM ``List.all #[terms, ← withLocalDeclD `t (termType 0) fun t ↦ do
          mkLambdaFVars #[t] (← mkAppM ``List.isEmpty #[← mkAppM ``ClosedForm.Term.factors #[t]])])
        (mkConst ``Bool.true))
      let sum := Expr.addList (a.terms.map (·.coeff))
      return ⟨[⟨.mul a.denominator a.denominator, []⟩], .mul a.denominator sum,
        ← mkAppM ``IsFraction.inv #[a.proof, polynomial]⟩

end

/-! ## Series -/

/-- A series `∑ f(k)` over `k ≥ first` with its summand as a quotient. -/
structure Series where
  /-- The first index. -/
  first : ℕ
  /-- The function `fun k ↦ f(k)` on the natural numbers. -/
  summand : Lean.Expr
  /-- The terms of the numerator. -/
  terms : List (ClosedForm.Term (0 + 2))
  /-- The coefficients of the denominator. -/
  denominator : Dense
  /-- The proof that `f(k)` is the quotient for every `k ≥ first`. -/
  proof : Lean.Expr

/-- Read the summand `fun k ↦ f(k)` of a series from `first` on. -/
def readSeries (first : ℕ) (summand : Lean.Expr) : MetaM Series := do
  let (quotient, proof) ← withLocalDeclD summand.bindingName! (mkConst ``Nat) fun k ↦ do
    withLocalDeclD `hk (← mkAppM ``GE.ge #[k, mkNatLit first]) fun hk ↦ do
      let index : Index := { first, k, proof := hk }
      let (quotient, _) ← ((readQuotient (summand.beta #[k])).run index
        |>.run { first := k, second? := none }).run #[]
      return (quotient, ← mkLambdaFVars #[k, hk] quotient.proof)
  let some denominator := denseOf? quotient.denominator
    | throwError "the denominator of the summand is not a polynomial"
  if denominator.isEmpty then throwError "division by zero"
  return { first, summand, terms := quotient.terms, denominator, proof }

/-- The certificate of a series with an enclosure of width at most `2 ^ (-bits)`. -/
def Series.certificate (series : Series) (bits : ℕ) : MetaM SeriesCertificate := do
  let zeros := zeros series.first series.denominator
  if let some k := zeros[0]? then
    throwError "the summand is not defined at {k}, where a denominator is 0"
  runSearch (NSum.certificate series.first series.terms series.denominator (bits + 1))

/-- A certificate as a closed term. -/
def quoteTail (C : TailCertificate) : Lean.Expr :=
  mkAppN (mkConst ``TailCertificate.mk) #[toExpr C.num, toExpr C.den, toExpr C.positive,
    toExpr C.top, toExpr C.bottom, toExpr C.step, toExpr C.node, toExpr C.coeffs, toExpr C.offset,
    toExpr C.length, toExpr C.scale, toExpr C.error, toExpr C.remainder, toExpr C.exponent,
    toExpr C.power, toExpr C.up, toExpr C.down, toExpr C.start]

/-- A certificate as a closed term. -/
def quoteCertificate (C : SeriesCertificate) : MetaM Lean.Expr := do
  let groups ← C.groups.mapM fun G ↦ do
    let majorant ← match G.majorant? with
      | none => mkAppOptM ``Option.none #[mkConst ``TailCertificate]
      | some majorant => mkAppM ``Option.some #[quoteTail majorant]
    return mkApp3 (mkConst ``SeriesGroup.mk)
      (← mkListLit (factorType 0) (← G.factors.mapM (quoteFactor (m := 0)))) (quoteTail G.tail)
      majorant
  return mkApp5 (mkConst ``SeriesCertificate.mk) (mkNatLit C.first) (mkNatLit C.cut)
    (mkNatLit C.multiple) (toExpr C.denominator) (← mkListLit (mkConst ``SeriesGroup) groups)

/-- An index from which on the numerators of a certificate keep their signs, when the series
converges absolutely. -/
def signIndex? (C : SeriesCertificate) : Option ℕ :=
  search? C.cut (2 ^ 40) fun K ↦ C.isAbsolute K

/-- The summand `fun k ↦ f(k + first)`. -/
def Series.shifted (series : Series) : MetaM Lean.Expr := do
  if series.first = 0 then return series.summand
  withLocalDeclD series.summand.bindingName! (mkConst ``Nat) fun k ↦ do
    let index ← mkAppM ``HAdd.hAdd #[k, mkNatLit series.first]
    mkLambdaFVars #[k] (← Core.betaReduce (series.summand.beta #[index]))

/-- Apply a theorem about a certificate with the check `check`, which the kernel evaluates. The
theorem is `absolute` when the series converges absolutely, unless `ordered` asks for the limit of
the partial sums, and `conditional` otherwise. -/
def Series.apply (series : Series) (C : SeriesCertificate) (absolute conditional : Name)
    (check : Lean.Expr → MetaM Lean.Expr) (ordered : Bool) : MetaM (Bool × Lean.Expr) := do
  let quoted ← quoteCertificate C
  let shifted ← series.shifted
  let same ← withLocalDeclD shifted.bindingName! (mkConst ``Nat) fun k ↦ do
    let index ← mkAppM ``HAdd.hAdd #[k, ← mkAppM ``SeriesCertificate.first #[quoted]]
    mkLambdaFVars #[k] (← mkExpectedTypeHint (← mkEqRefl (shifted.beta #[k]))
      (← mkEq (mkApp shifted k) (mkApp series.summand index)))
  let .forallE _ _ body _ ← instantiateForall (← inferType series.proof) #[]
    | throwError "internal error"
  let fraction := body.bindingBody!
  let arguments := fraction.getAppArgs
  let terms := arguments[3]!
  let denominator := arguments[4]!
  let valid ← mkAppM ``and #[← mkAppM ``SeriesCertificate.isValid #[quoted, terms, denominator],
    ← check quoted]
  let prove (rule : Name) (test : Lean.Expr) : MetaM Lean.Expr := do
    let checked ← KernelReadBack.decideByKernel "nsum" (← mkEq test (mkConst ``Bool.true))
    mkAppM rule #[checked, series.proof, same]
  match if ordered then none else signIndex? C with
  | some K => do
      let sign ← mkAppM ``SeriesCertificate.isAbsolute #[quoted, mkNatLit K]
      return (true, ← prove absolute (← mkAppM ``and #[valid, sign]))
  | none => return (false, ← prove conditional valid)

/-- Prove that the sum lies strictly between `lo` and `hi`: the result is a proof of
`Summable f ∧ lo < ∑' k, f k ∧ ∑' k, f k < hi`, where the filter is
`SummationFilter.conditional ℕ` when the series does not converge absolutely or `ordered` holds. -/
def Series.bounds (series : Series) (C : SeriesCertificate) (lo hi : ℚ) (ordered := false) :
    MetaM (Bool × Lean.Expr) := do
  series.apply C ``SeriesCertificate.tsum_bounds ``SeriesCertificate.conditional_tsum_bounds
    (fun quoted ↦ mkAppM ``SeriesCertificate.isWithin #[quoted, toExpr lo, toExpr hi]) ordered

/-- Prove `HasSum f v` for a certificate with the radius `0`. -/
def Series.exactValue (series : Series) (C : SeriesCertificate) (ordered := false) :
    MetaM (Bool × Lean.Expr) := do
  series.apply C ``SeriesCertificate.hasSum ``SeriesCertificate.conditional_hasSum
    (fun quoted ↦ do
      mkDecide (← mkEq (← mkAppM ``SeriesCertificate.enclosure #[quoted]) (toExpr C.enclosure)))
    ordered

end CAS.Command.NSum
