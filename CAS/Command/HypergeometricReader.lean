/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.HypergeometricReading
public import CAS.Command.Syntax
public import CAS.Command.TelescoperSearch
public meta import CAS.ClosedForm.HypergeometricReading
public meta import CAS.Command.Syntax
public meta import CAS.Command.TelescoperSearch
public meta import CAS.Tactic.KernelReadBack
public meta import CAS.Tactic.RealExpression

/-!
# Reading real expressions as hypergeometric terms

`readValue` writes a real expression in two natural numbers `n` and `k` and in parameters as a sum
of hypergeometric terms (`CAS.ClosedForm.Term`) and proves that it has this value. It reads sums,
products, quotients and powers of polynomials, factorials, binomial coefficients and powers with
exponents in `n`, `k` and in natural parameters. Every other real term without `n` and `k` is a
parameter. `quoteTelescoper` and its companions turn the data of a certificate into terms.

## Implementation notes

The number of parameters is known only at the end. So a reading of type `Reader α` first collects
the parameters, and returns a function that computes the terms and the proof for a given `Frame`,
the point with all its coordinates.
-/

public meta section

namespace CAS.Command.Telescoping

open Lean Meta
open CAS.Verified CAS.Polynomial CAS.ClosedForm CAS.Tactic
open CAS.Verified.Expr.Alg (mvTotalDegree)

/-! ## Quoting -/

/-- The expression `m + 2` as it occurs in the types of the certificates. -/
def quoteDimension (m : ℕ) : Lean.Expr := mkNatLit (m + 2)

/-- An affine form as a closed term. -/
def quoteAffine {m : ℕ} (L : Affine (m + 2)) : Lean.Expr :=
  mkApp3 (mkConst ``Affine.mk) (quoteDimension m) (toExpr L.const) (toExpr L.coeffs)

/-- A factor as a closed term. -/
def quoteFactor {m : ℕ} : Factor (m + 2) → MetaM Lean.Expr
  | .gamma L => return mkApp2 (mkConst ``Factor.gamma) (quoteDimension m) (quoteAffine L)
  | .gammaInv L => return mkApp2 (mkConst ``Factor.gammaInv) (quoteDimension m) (quoteAffine L)
  | .power b L => do
      let base ← quoteVerifiedExpr b
      return mkApp3 (mkConst ``Factor.power) (quoteDimension m) base (quoteAffine L)

/-- A fact as a term. -/
def quoteBound {m : ℕ} (f : Bound (m + 2)) : Lean.Expr :=
  mkApp4 (mkConst ``Bound.mk) (quoteDimension m) (quoteAffine f.form) (toExpr f.strict)
    (toExpr f.integral)

/-- The type of the facts. -/
def boundType (m : ℕ) : Lean.Expr := mkApp (mkConst ``Bound) (quoteDimension m)

/-- The type of the factors. -/
def factorType (m : ℕ) : Lean.Expr := mkApp (mkConst ``Factor) (quoteDimension m)

/-- The type of the terms. -/
def termType (m : ℕ) : Lean.Expr := mkApp (mkConst ``ClosedForm.Term) (quoteDimension m)

/-- A sum of terms as a closed term. -/
def quoteTerms {m : ℕ} (ts : List (ClosedForm.Term (m + 2))) : MetaM Lean.Expr := do
  mkListLit (termType m) (← ts.mapM fun t ↦ do
    return mkApp3 (mkConst ``ClosedForm.Term.mk) (quoteDimension m) (← quoteVerifiedExpr t.coeff)
      (← mkListLit (factorType m) (← t.factors.mapM quoteFactor)))

/-- The groups of `Term.sumVanishes` as a closed term. -/
def quoteGroups {m : ℕ} (groups : List (List (Factor (m + 2)) × List ℕ)) : MetaM Lean.Expr := do
  let factors := mkApp (mkConst ``List [.zero]) (factorType m)
  let exponents := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  mkListLit (mkApp2 (mkConst ``Prod [.zero, .zero]) factors exponents)
    (← groups.mapM fun (fs, es) ↦ do
      return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) factors exponents
        (← mkListLit (factorType m) (← fs.mapM quoteFactor)) (toExpr es))

/-- The data of creative telescoping as a closed term. -/
def quoteTelescoper {m : ℕ} (T : Telescoper m) : MetaM Lean.Expr := do
  let expression := mkApp (mkConst ``Verified.Expr [.zero])
    (mkApp (mkConst ``Fin) (quoteDimension m))
  return mkAppN (mkConst ``Telescoper.mk) #[mkNatLit m,
    ← mkListLit expression (← T.lower.mapM quoteVerifiedExpr), ← quoteVerifiedExpr T.leading,
    ← quoteTerms T.primitive, ← quoteGroups T.groups, ← quoteGroups T.boundary, toExpr T.poles]

/-! ## Readings -/

/-- A parameter. -/
structure Parameter where
  /-- The parameter as a real term. -/
  value : Lean.Expr
  /-- For a natural parameter, the natural number whose cast `value` is. -/
  natural? : Option Lean.Expr

/-- The point at which a reading is evaluated. -/
structure Frame where
  /-- The number of parameters. -/
  m : ℕ
  /-- The point `point n k y`. -/
  point : Lean.Expr
  /-- Affine forms that are nonnegative at the point. -/
  facts : List (Bound (m + 2))
  /-- The list `facts`. -/
  quotedFacts : Lean.Expr
  /-- The proof of `∀ f ∈ facts, f.Holds point`. -/
  factsProof : Lean.Expr

/-- The variables of a reading. -/
structure Variables where
  /-- The first coordinate `n`. -/
  first : Lean.Expr
  /-- The second coordinate `k`, when there is one. -/
  second? : Option Lean.Expr

/-- The monad of the readings, which collects the parameters. -/
abbrev ReadM := ReaderT Variables <| StateRefT (Array Parameter) MetaM

/-- The data of a value over a frame with the proof that it is right. -/
abbrev Build (α : ℕ → Type) := (frame : Frame) → MetaM (α frame.m × Lean.Expr)

/-- Whether an expression contains `n` or `k`. -/
def dependent (e : Lean.Expr) : ReadM Bool := do
  let v ← read
  return e.containsFVar v.first.fvarId! || v.second?.any fun k ↦ e.containsFVar k.fvarId!

/-- The coordinate of a parameter. -/
def parameter (value : Lean.Expr) (natural? : Option Lean.Expr := none) : ReadM ℕ := do
  let known ← get
  for h : i in [0:known.size] do
    if known[i].value == value then return i + 2
  for h : i in [0:known.size] do
    if ← withReducible <| isDefEq known[i].value value then return i + 2
  set (known.push { value, natural? })
  return known.size + 2

/-- A coordinate as a runtime index and as a term. -/
def Frame.coordinate (frame : Frame) (i : ℕ) : MetaM (Fin (frame.m + 2) × Lean.Expr) := do
  return (Fin.ofNat _ i, ← RealExpression.finLiteral i (frame.m + 2))

/-- A proof that the point has the coordinate `value` at `i`. -/
def Frame.coordinateProof (frame : Frame) (i value : Lean.Expr) : MetaM Lean.Expr := do
  mkExpectedTypeHint (← mkEqRefl value) (← mkEq (mkApp frame.point i) value)

/-- The natural number `c` as a rational term, and the instance that it is at least two. -/
def atLeastTwo (c : ℕ) : MetaM Lean.Expr := do
  synthInstance (← mkAppM ``Nat.AtLeastTwo #[mkRawNatLit c])

/-- Read a natural number as an affine form. A difference must not be truncated. -/
partial def readNatural (e : Lean.Expr) : ReadM (Option (Build fun m ↦ Affine (m + 2))) := do
  let e := (← instantiateMVars e).consumeMData
  let v ← read
  let coordinate (i : ℕ) : Build fun m ↦ Affine (m + 2) := fun frame ↦ do
    let (index, term) ← frame.coordinate i
    let cast ← mkAppOptM ``Nat.cast #[mkConst ``Real, none, e]
    return (.coord index,
      ← mkAppM ``Affine.natCast_coord #[term, ← frame.coordinateProof term cast])
  if let some c := e.nat? <|> e.rawNatLit? then
    return some fun frame ↦ return (.ofRat c, ← mkAppOptM ``Affine.natCast_const
      #[quoteDimension frame.m, frame.point, e])
  if e == v.first then return some (coordinate 0)
  if v.second?.any (e == ·) then return some (coordinate 1)
  let binary (a b : Lean.Expr) (f : {m : ℕ} → Affine (m + 2) → Affine (m + 2) → Affine (m + 2))
      (rule : Name) (premises : Array Lean.Expr) :
      ReadM (Option (Build fun m ↦ Affine (m + 2))) := do
    let some a ← readNatural a | return none
    let some b ← readNatural b | return none
    return some fun frame ↦ do
      let (L, ha) ← a frame
      let (M, hb) ← b frame
      return (f L M, ← mkAppM rule (#[ha, hb] ++ premises))
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      if let some read ← binary a b Affine.add ``Affine.natCast_add #[] then return read
  | (``Nat.succ, #[a]) =>
      if let some read ← binary a (mkNatLit 1) Affine.add ``Affine.natCast_add #[] then return read
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      for (constant, other, rule) in [(a, b, ``Affine.natCast_const_mul),
          (b, a, ``Affine.natCast_mul_const)] do
        if let some c := constant.nat? then
          if let some other ← readNatural other then
            return some fun frame ↦ do
              let (L, h) ← other frame
              return (L.smul c, ← mkAppM rule #[constant, h])
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      if ← dependent e then
        let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[b, a])
        let remaining ← try KernelReadBack.runTacticOnGoal goal.mvarId! (← `(tactic| omega))
          catch _ => throwError "the difference {← renderTerm e} of natural numbers may be \
            truncated in the range of the sum"
        unless remaining.isEmpty do throwError "internal error"
        let h ← instantiateMVars goal
        return ← binary a b (fun L M ↦ L.add (M.smul (-1))) ``Affine.natCast_sub #[h]
  | _ => pure ()
  if ← dependent e then return none
  let value ← mkAppOptM ``Nat.cast #[mkConst ``Real, none, e]
  let i ← parameter value (some e)
  return some (coordinate i)

/-- Whether a natural number is a factorial or a binomial coefficient. -/
def isFactor (a : Lean.Expr) : Bool :=
  a.isAppOf ``Nat.factorial || a.isAppOf ``Nat.choose || a.isAppOf ``Nat.centralBinom

/-- Whether an expression without `n` and `k` is read by its structure rather than as one
parameter: it contains a factorial, a binomial coefficient or a power with an exponent that is not
a numeral. -/
def hasFactor (e : Lean.Expr) : Bool :=
  (e.find? fun a ↦ isFactor a || match a.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, _, k]) => k.nat?.isNone && k.rawNatLit?.isNone
    | _ => false).isSome

/-- Whether a real term is a sum or a variable, positive by its form and the hypotheses. -/
def isPositiveSum (e : Lean.Expr) : MetaM Bool := do
  unless e.isFVar || e.isAppOf ``HAdd.hAdd || e.isAppOf ``Nat.cast do return false
  let goal ← mkFreshExprSyntheticOpaqueMVar
    (← mkAppM ``LT.lt #[← CAS.Elaboration.RealExpression.realNumeral 0, e])
  return (← observing? <| KernelReadBack.withSuppressedMessagesMeta <|
    KernelReadBack.runTacticOnGoal goal.mvarId! (← `(tactic| positivity))).any (·.isEmpty)

mutual

/-- Read a polynomial. The reciprocals in it are read with the option `whole`. -/
partial def readPolynomial (e : Lean.Expr) (whole : Bool := false) :
    ReadM (Option (Build fun m ↦ Verified.Expr (Fin (m + 2)))) := do
  let e := (← instantiateMVars e).consumeMData
  if let some c := e.nat? then
    return some fun frame ↦ do
      let arguments := #[quoteDimension frame.m, frame.point]
      let proof ← match c with
        | 0 => mkAppOptM ``polynomial_zero (arguments.map some)
        | 1 => mkAppOptM ``polynomial_one (arguments.map some)
        | c => do
            let instance_ ← atLeastTwo c
            mkAppOptM ``polynomial_ofNat
              (arguments.map some ++ #[some (mkRawNatLit c), some instance_])
      return (.nat c, proof)
  let binary (f : {m : ℕ} → Verified.Expr (Fin (m + 2)) → Verified.Expr (Fin (m + 2)) →
      Verified.Expr (Fin (m + 2))) (rule : Name)
      (a b : Option (Build fun m ↦ Verified.Expr (Fin (m + 2)))) :
      ReadM (Option (Build fun m ↦ Verified.Expr (Fin (m + 2)))) := do
    let (some a, some b) := (a, b) | return none
    return some fun frame ↦ do
      let (p, hp) ← a frame
      let (q, hq) ← b frame
      return (f p q, ← mkAppM rule #[hp, hq])
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return ← binary .add ``polynomial_add (← readPolynomial a whole) (← readPolynomial b whole)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return ← binary .sub ``polynomial_sub (← readPolynomial a whole) (← readPolynomial b whole)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return ← binary .mul ``polynomial_mul (← readPolynomial a whole) (← readPolynomial b whole)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      return ← binary .mul ``polynomial_div (← readPolynomial a whole) (← readReciprocal b whole)
  | (``Inv.inv, #[_, _, a]) => return ← readReciprocal a whole
  | (``Neg.neg, #[_, _, a]) =>
      let some a ← readPolynomial a whole | return none
      return some fun frame ↦ do
        let (p, hp) ← a frame
        return (.neg p, ← mkAppM ``polynomial_neg #[hp])
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      if let some c := k.nat? then
        let some a ← readPolynomial a whole | return none
        return some fun frame ↦ do
          let (p, hp) ← a frame
          return (.pow p c, ← mkAppM ``polynomial_pow #[hp, k])
  | (``Nat.cast, #[_, _, a]) =>
      if isFactor a then return none
      if let some a ← readNatural a then
        return some fun frame ↦ do
          let (L, hL) ← a frame
          return (L.toExpr, ← mkAppM ``polynomial_natCast #[hL])
  | _ => pure ()
  if (← dependent e) || hasFactor e then return none
  let i ← parameter e
  return some fun frame ↦ do
    let (index, term) ← frame.coordinate i
    return (.var index, ← mkAppM ``polynomial_var #[term, ← frame.coordinateProof term e])

/-- Read the reciprocal of a numeral or of a term without `n` and `k` as a polynomial. With `whole`
the reciprocal is a parameter also when the term is a positive sum, that is a linear factor. -/
partial def readReciprocal (e : Lean.Expr) (whole : Bool := false) :
    ReadM (Option (Build fun m ↦ Verified.Expr (Fin (m + 2)))) := do
  let e := e.consumeMData
  match e.nat? with
  | some 0 => throwError "division by zero"
  | some c => return some fun frame ↦ do
      let arguments := #[quoteDimension frame.m, frame.point]
      match c with
      | 1 => return (.nat 1, ← mkAppOptM ``polynomial_inv_one (arguments.map some))
      | c => do
          let instance_ ← atLeastTwo c
          return (.rat 1 c, ← mkAppOptM ``polynomial_inv_ofNat
            (arguments.map some ++ #[some (mkRawNatLit c), some instance_]))
  | none =>
      if (← dependent e) || hasFactor e then return none
      if (e.find? fun a ↦ a.isAppOf ``Nat.cast || a.isFVar).isNone then return none
      let inverse ← mkAppM ``Inv.inv #[e]
      let known ← get
      -- The reciprocal of a factor is a parameter already.
      let split := (e.find? fun a ↦ known.any fun p ↦
        p.value.isAppOf ``Inv.inv && p.value.appArg! == a).isSome
      if (!whole || split) && !known.any (·.value == inverse) then
        match e.getAppFnArgs with
        | (``HMul.hMul, #[_, _, _, _, a, b]) =>
            let some a ← readReciprocal a whole | return none
            let some b ← readReciprocal b whole | return none
            return some fun frame ↦ do
              let (p, hp) ← a frame
              let (q, hq) ← b frame
              return (.mul p q, ← mkAppM ``polynomial_inv_mul #[hp, hq])
        | (``HPow.hPow, #[_, _, _, _, a, k]) =>
            if let some c := k.nat? then
              let some a ← readReciprocal a whole | return none
              return some fun frame ↦ do
                let (p, hp) ← a frame
                return (.pow p c, ← mkAppM ``polynomial_inv_pow #[hp, k])
        | _ => if !whole && (← isPositiveSum e) then return none
      let i ← parameter inverse
      return some fun frame ↦ do
        let (index, term) ← frame.coordinate i
        return (.var index, ← mkAppM ``polynomial_var #[term, ← frame.coordinateProof term inverse])

end

/-- A sum of terms with the proof that it is a value. -/
abbrev Value := Build fun m ↦ List (ClosedForm.Term (m + 2))

/-- The factors of `value_choose`. -/
def chooseFactors {m : ℕ} (L M : Affine (m + 2)) (inverse : Bool) :
    List (ClosedForm.Term (m + 2)) :=
  let difference := (L.add (M.smul (-1))).addConst 1
  if inverse then
    [⟨.nat 1, [.gammaInv (L.addConst 1), .gamma (M.addConst 1), .gamma difference]⟩]
  else [⟨.nat 1, [.gamma (L.addConst 1), .gammaInv (M.addConst 1), .gammaInv difference]⟩]

/-- Read a factorial or a binomial coefficient, or its reciprocal. -/
def readFactor (a : Lean.Expr) (inverse : Bool) : ReadM Value := do
  let argument (a : Lean.Expr) : ReadM (Build fun m ↦ Affine (m + 2)) := do
    let some read ← readNatural a
      | throwError "the argument {← renderTerm a} is not a linear form in the summation \
        variable, the upper bound and natural parameters"
    return read
  match a.getAppFnArgs with
  | (``Nat.factorial, #[a]) => do
      let a ← argument a
      return fun frame ↦ do
        let (L, hL) ← a frame
        let L' := L.addConst 1
        return ([⟨.nat 1, [if inverse then .gammaInv L' else .gamma L']⟩], ← mkAppM
          (if inverse then ``Term.value_inv_factorial else ``Term.value_factorial) #[hL])
  | (``Nat.choose, #[a, b]) => do
      let a ← argument a
      let b ← argument b
      return fun frame ↦ do
        let (L, hL) ← a frame
        let (M, hM) ← b frame
        return (chooseFactors L M inverse, ← mkAppM
          (if inverse then ``Term.value_inv_choose else ``Term.value_choose) #[hL, hM])
  | (``Nat.centralBinom, #[a]) => do
      let read ← argument a
      return fun frame ↦ do
        let (L, hL) ← read frame
        let double ← mkAppM ``Affine.natCast_const_mul #[mkNatLit 2, hL]
        return (chooseFactors (L.smul 2) L inverse, ← mkAppM
          (if inverse then ``Term.value_inv_centralBinom else ``Term.value_centralBinom)
          #[← mkAppM (if inverse then ``Term.value_inv_choose else ``Term.value_choose)
            #[double, hL]])
  | _ => throwError "internal error"

/-- A polynomial as a value. -/
def ofPolynomial (p : Build fun m ↦ Verified.Expr (Fin (m + 2))) : Value := fun frame ↦ do
  let (p, hp) ← p frame
  return ([⟨p, []⟩], ← mkAppM ``Term.value_polynomial #[hp])

/-- The value of a rule with two premises. -/
def combineValues (rule : Name) (a b : Value)
    (f : {m : ℕ} → List (ClosedForm.Term (m + 2)) → List (ClosedForm.Term (m + 2)) →
      List (ClosedForm.Term (m + 2))) : Value := fun frame ↦ do
  let (ts, ha) ← a frame
  let (us, hb) ← b frame
  return (f ts us, ← mkAppM rule #[ha, hb])

/-- The value of a rule with one premise. -/
def mapValue (rule : Name) (a : Value) (arguments : Array Lean.Expr)
    (f : {m : ℕ} → List (ClosedForm.Term (m + 2)) → List (ClosedForm.Term (m + 2))) :
    Value := fun frame ↦ do
  let (ts, ha) ← a frame
  return (f ts, ← mkAppM rule (#[ha] ++ arguments))

/-- The power of a base without `n` and `k`, or its reciprocal, whose base has the reading `p`. The
base is written as a product of powers, so that equal powers have equal factors. -/
def powerValue (rule : Name) (p : Build fun m ↦ Verified.Expr (Fin (m + 2)))
    (exponent : Build fun m ↦ Affine (m + 2)) : Value := fun frame ↦ do
  let (p, hp) ← p frame
  let (L, hL) ← exponent frame
  let some polynomial := polyOf? p | throwError "the base of a power is not a polynomial"
  let bases := if polynomial.isEmpty then [(.nat 0, 1)] else basePowers polynomial
  let some product := Term.baseProduct? bases | throwError "internal error"
  let expression := mkApp (mkConst ``Verified.Expr [.zero])
    (mkApp (mkConst ``Fin) (quoteDimension frame.m))
  let int := mkConst ``Int
  let quoted ← mkListLit (← mkAppM ``Prod #[expression, int]) (← bases.mapM fun (b, c) ↦ do
    mkAppM ``Prod.mk #[← quoteVerifiedExpr b, toExpr c])
  let quotedProduct ← quoteVerifiedExpr product
  let hq ← KernelReadBack.decideByKernel "sum"
    (← mkEq (← mkAppM ``Term.baseProduct? #[quoted]) (← mkAppM ``Option.some #[quotedProduct]))
  let same ← KernelReadBack.decideByKernel "sum" (← mkEq (← mkAppM ``vanishesAt
    #[← mkAppM ``Verified.Expr.sub #[← quoteVerifiedExpr p, quotedProduct],
      toExpr (pointExponents (.sub p product))]) (mkConst ``Bool.true))
  return ([⟨.nat 1, bases.map fun (b, c) ↦ .power b (L.smul c)⟩],
    ← mkAppM rule #[hp, hL, hq, same])

/-- Read the exponent of a power. -/
def readExponent (k : Lean.Expr) : ReadM (Build fun m ↦ Affine (m + 2)) := do
  unless (← inferType k).isConstOf ``Nat do
    throwError "the exponent {← renderTerm k} is not a natural number"
  let some read ← readNatural k
    | throwError "the exponent {← renderTerm k} is not a linear form in the summation variable, \
      the upper bound and natural parameters"
  return read

/-- The affine form of a polynomial of degree one. -/
def affineOf? {N : ℕ} (p : Verified.Expr (Fin N)) : Option (Affine N) := do
  let p ← polyOf? p
  let degree := mvTotalDegree (n := N)
  guard (p.all fun (_, exponents) ↦ degree exponents ≤ 1)
  let coefficient (test : (Fin N → ℕ) → Bool) : ℚ :=
    (p.find? fun (_, exponents) ↦ test exponents).elim 0 (·.1)
  return .ofFn (coefficient (degree · == 0)) fun i ↦ coefficient (· i == 1)

mutual

/-- Read a real expression as a sum of hypergeometric terms. -/
partial def readValue (e : Lean.Expr) : ReadM Value := do
  let e := (← instantiateMVars e).consumeMData
  if let some p ← readPolynomial e then return ofPolynomial p
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return combineValues ``Term.value_add (← readValue a) (← readValue b) (· ++ ·)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return combineValues ``Term.value_sub (← readValue a) (← readValue b)
        fun ts us ↦ ts ++ us.map (ClosedForm.Term.scale (.int (-1)))
  | (``Neg.neg, #[_, _, a]) =>
      return mapValue ``Term.value_neg (← readValue a) #[]
        (·.map (ClosedForm.Term.scale (.int (-1))))
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return combineValues ``Term.value_mul (← readValue a) (← readValue b) Term.mulSum
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      return combineValues ``Term.value_div (← readValue a) (← readInverse b) Term.mulSum
  | (``Inv.inv, #[_, _, a]) => readInverse a
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      if let some c := k.nat? then
        return mapValue ``Term.value_pow (← readValue a) #[k] (Term.powSum · c)
      if !(← dependent a) then
        if let some p ← readPolynomial a (whole := true) then
          return powerValue ``Term.value_power p (← readExponent k)
      throwError "the base of the power {← renderTerm e} depends on the summation variable or on \
        the upper bound, so that the terms are not hypergeometric"
  | (``Nat.cast, #[_, _, a]) =>
      if isFactor a then return ← readFactor a false
      if a.isAppOf ``HDiv.hDiv || a.isAppOf ``HSub.hSub then
        throwError "the {if a.isAppOf ``HDiv.hDiv then "quotient" else "difference"} \
          {← renderTerm a} of natural numbers may be rounded or truncated; state the equation for \
          real numbers"
      throwError "{← renderTerm e} is not a polynomial, a factorial, a binomial coefficient or a \
        power"
  | _ => throwError "{← renderTerm e} is not a polynomial, a factorial, a binomial coefficient \
    or a power, so that the terms are not hypergeometric"

/-- Read the reciprocal of a real expression as a sum of hypergeometric terms. -/
partial def readInverse (e : Lean.Expr) : ReadM Value := do
  let e := (← instantiateMVars e).consumeMData
  if let some p ← readReciprocal e then return ofPolynomial p
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return combineValues ``Term.value_inv_mul (← readInverse a) (← readInverse b) Term.mulSum
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      return combineValues ``Term.value_inv_div (← readInverse a) (← readValue b)
        fun ts us ↦ Term.mulSum us ts
  | (``Inv.inv, #[_, _, a]) => return mapValue ``Term.value_inv_inv (← readValue a) #[] id
  | (``Neg.neg, #[_, _, a]) =>
      return mapValue ``Term.value_inv_neg (← readInverse a) #[]
        (·.map (ClosedForm.Term.scale (.int (-1))))
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      if let some c := k.nat? then
        return mapValue ``Term.value_inv_pow (← readInverse a) #[k] (Term.powSum · c)
      if !(← dependent a) then
        if let some p ← readReciprocal a (whole := true) then
          return powerValue ``Term.value_inv_power p (← readExponent k)
  | (``Nat.cast, #[_, _, a]) => if isFactor a then return ← readFactor a true
  | _ => pure ()
  let some p ← readPolynomial e
    | throwError "the divisor {← renderTerm e} is a sum, and only products of factorials, binomial \
        coefficients, powers and linear factors can divide"
  return fun frame ↦ do
    let (p, hp) ← p frame
    let some L := affineOf? p
      | throwError "the divisor {← renderTerm e} is not a linear form; write it as a product of \
        linear factors"
    unless L.isPositive frame.facts do
      throwError "the divisor {← renderTerm e} is not known to be positive in the range of the sum"
    let difference := Verified.Expr.sub p L.toExpr
    let quoted := quoteAffine L
    let same ← KernelReadBack.decideByKernel "sum" (← mkEq (← mkAppM ``vanishesAt
      #[← mkAppM ``Verified.Expr.sub #[← quoteVerifiedExpr p, ← mkAppM ``Affine.toExpr #[quoted]],
        toExpr (pointExponents difference)]) (mkConst ``Bool.true))
    let positive ← KernelReadBack.decideByKernel "sum" (← mkEq
      (← mkAppM ``Affine.isPositive #[frame.quotedFacts, quoted]) (mkConst ``Bool.true))
    let value ← mkAppM ``affine_of_vanishesAt #[hp, same]
    return ([⟨.nat 1, [.gamma L, .gammaInv (L.addConst 1)]⟩],
      ← mkAppM ``Term.value_inv_affine #[value, positive, frame.factsProof])
end

/-- Evaluate a reading over a frame, with its terms written out as literals. -/
def evaluate (value : Value) (frame : Frame) :
    MetaM (List (ClosedForm.Term (frame.m + 2)) × Lean.Expr) := do
  let (terms, proof) ← value frame
  let terms := terms.map (Term.mergePowers frame.facts)
  let some (_, _, right) := (← instantiateMVars (← inferType proof)).eq?
    | throwError "internal error"
  let merge ← mkAppM ``Term.mergePowers #[frame.quotedFacts]
  let same ← KernelReadBack.decideByKernel "sum"
    (← mkEq (← mkAppM ``List.map #[merge, right.appArg!]) (← quoteTerms terms))
  return (terms, ← mkAppM ``Term.value_merged #[proof, frame.factsProof, same])

end CAS.Command.Telescoping
