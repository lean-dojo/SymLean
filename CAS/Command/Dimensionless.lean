/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.DimensionalAnalysis
public import CAS.Command.Digits
public import CAS.Command.Headline
public import CAS.Command.LinearAlgebra.Basic
public import CAS.Command.PolySystems
public meta import CAS.Analysis.DimensionalAnalysis
public meta import CAS.Command.Digits
public meta import CAS.Command.Headline
public meta import CAS.Command.LinearAlgebra.Basic
public meta import CAS.Command.PolySystems

/-!
# Dimensional analysis: `#cas [dimensionless ρ : M/L^3, v : L/T, …] (F : M*L/T^2)`

`dimensionless` finds independent dimensionless products of quantities with given dimensions, and
writes a dependent quantity as a monomial times a function of them. The theorems are those of
`CAS.Analysis.DimensionalAnalysis`, stated for an arbitrary function of real numbers.

## Main definitions

* `search`: the repeating quantities, the groups and the matrices of the certificate.
* `Analysis`: the data of a certificate, with `Analysis.quote` and the statements
  `Analysis.lawStatement`, `Analysis.relationStatement` and `Analysis.independenceStatement`.
* `logDimensionless`: the command.

## Implementation notes

The repeating quantities are the first ones, in the order of the input, whose dimensions are
independent. In units in which they are all `1`, every other quantity has a value that is a
dimensionless product, and these products are the groups. So each group contains one of the other
quantities, to the first power, and the user chooses the groups by the order of the quantities.
-/

public meta section

namespace CAS.Command.Dimensionless

open Lean Elab Command Meta
open CAS.Analysis.Dimension
open CAS.Command.InfoView CAS.Tactic.Explanation
open CAS.Command.LinearAlgebra (QMatrix)
open CAS.Tactic.KernelReadBack (decideByKernel)
open CAS.Tactic.RealExpression (vectorLiteral finLiteral)

/-! ## The search -/

/-- What the linear algebra finds for quantities with the dimensions of the rows of a matrix. -/
structure Search where
  /-- The repeating quantities. -/
  repeating : Array Nat
  /-- The exponents of each group, with the quantity that it belongs to. -/
  groups : Array (Nat × Array ℚ)
  /-- The exponents of the factors of the units. -/
  scales : QMatrix

/-- Coefficients that write `row` as a combination of `rows`. -/
def combination? (rows : QMatrix) (row : Array ℚ) : Option (Array ℚ) :=
  if rows.isEmpty then if row.all (· == 0) then some #[] else none
  else QMatrix.solve? rows.transpose row rows.size

/-- Find the groups for the matrix of exponents `D`, with one row for each quantity. The result is
the index of a free quantity when its dimension is not a product of powers of those of the positive
quantities. -/
def search (D : QMatrix) (free : Array Bool) (bases : Nat) : Except Nat Search := do
  let count := D.size
  let mut repeating := #[]
  let mut rows : QMatrix := #[]
  for i in [:count] do
    if !free[i]! && (combination? rows D[i]!).isNone then
      repeating := repeating.push i
      rows := rows.push D[i]!
  -- Column `i` of `scales` solves `rows * x = -eᵢ`.
  let columns : Array (Array ℚ) := repeating.mapIdx fun i _ ↦
    (QMatrix.solve? rows (repeating.mapIdx fun j _ ↦ if i == j then -1 else 0) bases).getD #[]
  let scales : QMatrix := (Array.range bases).map fun b ↦ (Array.range count).map fun i ↦
    ((repeating.idxOf? i).bind fun c ↦ (columns.getD c #[])[b]?).getD 0
  let mut groups : Array (Nat × Array ℚ) := #[]
  for i in [:count] do
    if repeating.contains i then continue
    if (combination? rows D[i]!).isNone then throw i
    let exponents : Array ℚ := (Array.range count).map fun j ↦
      (if i == j then 1 else 0) + (Array.range bases).foldl (init := 0) fun sum b ↦
        sum + (D[i]!)[b]! * (scales[b]!)[j]!
    groups := groups.push (i, exponents)
  return { repeating, groups, scales }

/-- A product of expressions. -/
private def product {n : ℕ} : List (Verified.Expr (Fin n)) → Verified.Expr (Fin n)
  | [] => .nat 1
  | first :: rest => rest.foldl .mul first

/-- A quotient of products. -/
private def quotient {n : ℕ} (above below : List (Verified.Expr (Fin n))) :
    Verified.Expr (Fin n) :=
  if below.isEmpty then product above else .div (product above) (product below)

/-- The monomial with the exponents `e`, a quotient. Halves of exponents become one square root. -/
def monomialExpr {n : ℕ} (e : Fin n → ℚ) : Verified.Expr (Fin n) := Id.run do
  let mut (above, below) := ([], [])
  let mut (rootAbove, rootBelow) := ([], [])
  for i in List.finRange n do
    let q := |e i|
    let mut factors : List (Verified.Expr (Fin n)) := []
    if q.den ≤ 2 then
      let whole := (q.num / q.den).toNat
      if whole = 1 then factors := [.var i]
      if whole > 1 then factors := [.pow (.var i) whole]
      if q.den = 2 then
        if e i > 0 then rootAbove := rootAbove ++ [.var i] else rootBelow := rootBelow ++ [.var i]
    else factors := [.rpow (.var i) (.rat q.num q.den)]
    if e i > 0 then above := above ++ factors else below := below ++ factors
  if rootAbove.isEmpty && !rootBelow.isEmpty then
    below := below ++ [.sqrt (product rootBelow)]
  else if !rootAbove.isEmpty then above := above ++ [.sqrt (quotient rootAbove rootBelow)]
  return quotient above below

/-! ## The certificate as a term -/

/-- Dimensionless groups of `n` quantities in `m` base dimensions, with a dependent quantity. -/
structure Analysis (n m k : ℕ) where
  /-- The quantities that may be any real number. -/
  free : Fin n → Bool
  /-- The dimensions. -/
  dimensions : Fin n → Verified.Expr (Fin m)
  /-- The groups. -/
  groups : Fin k → Verified.Expr (Fin n)
  /-- The exponents of the factors of the units. -/
  scales : QMatrix
  /-- The values of the quantities in these units. -/
  normal : Fin n → Verified.Expr (Fin k)
  /-- The dimension of the dependent quantity, a monomial of this dimension, and the value of the
  dependent quantity divided by this monomial, as in `CAS.Analysis.Dimension.Law`. -/
  dependent? : Option (Verified.Expr (Fin m) × Verified.Expr (Fin n) × Verified.Expr (Fin k)) :=
    none

/-- The names of the bound variables of a statement. -/
structure Names where
  /-- The factors of the base dimensions. -/
  bases : Array Name
  /-- The quantities. -/
  quantities : Array Name
  /-- The dependent quantity, or the relation. -/
  function : Name
  /-- The function of the groups. -/
  result : Name

/-- `![e₀, …]` for expressions. -/
private def expressions {n k : ℕ} (e : Fin n → Verified.Expr (Fin k)) : MetaM Expr := do
  let type := mkApp (mkConst ``Verified.Expr [.zero]) (mkApp (mkConst ``Fin) (mkNatLit k))
  vectorLiteral type (← (Array.ofFn e).mapM quoteVerifiedExpr)

/-- `![b₀, …]` for Boolean values. -/
private def flags {n : ℕ} (b : Fin n → Bool) : MetaM Expr :=
  vectorLiteral (mkConst ``Bool) (Array.ofFn fun i ↦ toExpr (b i))

/-- The quantities as a term. -/
def quoteQuantities {n m : ℕ} (free : Fin n → Bool) (dimensions : Fin n → Verified.Expr (Fin m)) :
    MetaM Expr :=
  return mkAppN (mkConst ``Quantities.mk) #[mkNatLit n, mkNatLit m, ← flags free,
    ← expressions dimensions]

/-- A rational matrix with `n` columns as a term. -/
private def matrix (rows : QMatrix) (n : ℕ) : MetaM Expr := do
  let vector := mkForall `i .default (mkApp (mkConst ``Fin) (mkNatLit n)) (mkConst ``Rat)
  vectorLiteral vector (← rows.mapM fun row ↦ do
    vectorLiteral (mkConst ``Rat) (← row.mapM SpecialFunctions.quoteRat))

/-- The value of an expression at a vector literal. -/
def valueAt {n : ℕ} (expr : Verified.Expr (Fin n)) (xs : Array Expr) : MetaM Expr := do
  return mkAppN (mkConst ``Verified.Expr.eval [.zero]) #[mkApp (mkConst ``Fin) (mkNatLit n),
    ← vectorLiteral (mkConst ``Real) xs, ← quoteVerifiedExpr expr]

namespace Analysis

variable {n m k : ℕ} (A : Analysis n m k)

/-- The groups as a term. -/
def quoteGroups : MetaM Expr :=
  return mkAppN (mkConst ``Groups.mk) #[mkNatLit n, mkNatLit m, mkNatLit k,
    ← quoteQuantities A.free A.dimensions, ← expressions A.groups, ← matrix A.scales n,
    ← expressions A.normal]

/-- The variables of a statement: `k` receives the locals with the hypotheses that those that are
not free are positive. -/
private def withPositive {α : Type} [Inhabited α] (names : Array Name) (free : Nat → Bool)
    (act : Array Expr → Array (Option Expr) → MetaM α) : MetaM α := do
  let real := mkConst ``Real
  withLocalDeclsDND (names.map (·, real)) fun xs ↦ do
    let zero ← Elaboration.RealExpression.realNumeral 0
    let facts ← xs.zipIdx.filterMapM fun (x, i) ↦ do
      if free i then return none
      return some (`h ++ names[i]!, ← mkAppM ``LT.lt #[zero, x])
    withLocalDeclsDND facts fun hs ↦ do
      let mut rest := hs.toList
      let mut all := #[]
      for i in [:xs.size] do
        if free i then all := all.push none else
          all := all.push rest.head?
          rest := rest.tail
      act xs all

/-- The binders of `withPositive` in the order of the statement. -/
private def binders (xs : Array Expr) (hs : Array (Option Expr)) : Array Expr :=
  xs ++ hs.filterMap id

/-- The entries of a vector variable. -/
private def entries (v : Expr) (n : ℕ) : MetaM (Array Expr) :=
  (Array.range n).mapM fun i ↦ return mkApp v (← finLiteral i n)

/-- The type of vectors of length `n`. -/
private def vectorType (n : ℕ) : Expr :=
  mkForall `i .default (mkApp (mkConst ``Fin) (mkNatLit n)) (mkConst ``Real)

/-- A proof of `Domain ![…] ![…]` or `∀ b, 0 < ![…] b` from the hypotheses about the entries. -/
private def domainProof (xs : Array Expr) (hs : Array (Option Expr)) (units : Bool) :
    MetaM Expr := do
  let real := mkConst ``Real
  let mut (count, flags, vector) := (0, ← vectorLiteral (mkConst ``Bool) #[],
    ← vectorLiteral real #[])
  let mut proof := if units then mkApp (mkConst ``positive_nil) vector
    else mkApp2 (mkConst ``domain_nil) flags vector
  for (x, h?) in (xs.zip hs).reverse do
    let n := mkNatLit count
    proof := match h?, units with
      | some h, true => mkAppN (mkConst ``positive_cons) #[n, vector, x, h, proof]
      | some h, false => mkAppN (mkConst ``domain_cons) #[n, flags, vector, x, h, proof]
      | none, _ => mkAppN (mkConst ``domain_cons_free) #[n, flags, vector, x, proof]
    flags ← mkAppM ``Matrix.vecCons #[toExpr h?.isNone, flags]
    vector ← mkAppM ``Matrix.vecCons #[x, vector]
    count := count + 1
  return proof

/-- The statement that a function changes with the units as its dimension says:
`∀ u … > 0, ∀ q …, f (d₁ * q₁) … = d * f q …`, or for a relation
`f (d₁ * q₁) … ↔ f q …`. -/
def covariance (names : Names) (f : Expr) : MetaM Expr :=
  withPositive names.bases (fun _ ↦ false) fun us hus ↦
  withPositive names.quantities (fun i ↦ if h : i < n then A.free ⟨i, h⟩ else false)
    fun qs hqs ↦ do
      let scaled ← (Array.ofFn A.dimensions).zipIdx.mapM fun (d, i) ↦ do
        mkAppM ``HMul.hMul #[← valueAt d us, qs[i]!]
      let left := mkAppN f scaled
      let statement ← match A.dependent? with
        | some (d, _) => mkEq left (← mkAppM ``HMul.hMul #[← valueAt d us, mkAppN f qs])
        | none => pure (mkIff left (mkAppN f qs))
      mkForallFVars (binders us hus) (← mkForallFVars (binders qs hqs) statement)

/-- The statement that a function is the monomial times `g` of the groups. -/
def dependence (names : Names) (f : Expr) (g : Array Expr → MetaM Expr) : MetaM Expr :=
  withPositive names.quantities (fun i ↦ if h : i < n then A.free ⟨i, h⟩ else false)
    fun qs hqs ↦ do
      let value ← g (← (Array.ofFn A.groups).mapM (valueAt · qs))
      let statement ← match A.dependent? with
        | some (_, factor, _) =>
            mkEq (mkAppN f qs) (← mkAppM ``HMul.hMul #[← valueAt factor qs, value])
        | none => pure (mkIff (mkAppN f qs) value)
      mkForallFVars (binders qs hqs) statement

/-- The type of the values of the function. -/
private def codomain : Expr :=
  if A.dependent?.isSome then mkConst ``Real else mkSort .zero

/-- The type of functions of `count` real numbers with these values. -/
private def functionType (count : ℕ) : Expr :=
  (List.range count).foldl (init := A.codomain) fun type _ ↦
    mkForall `x .default (mkConst ``Real) type

/-- The function of the groups that a function `f` of the quantities gives: `f` at the values in the
units of the certificate. -/
def ownFunction (f : Expr) (xs : Array Expr) : MetaM Expr := do
  let value := mkAppN f (← (Array.ofFn A.normal).mapM (valueAt · xs))
  match A.dependent? with
  | some (_, _, correction) => mkAppM ``HMul.hMul #[← valueAt correction xs, value]
  | none => return value

/-- Whether the kernel will accept the certificate. -/
def isCorrect : Bool :=
  let groups : Groups n m k := {
    free := A.free, dimensions := A.dimensions, groups := A.groups, normal := A.normal
    scales := fun b i ↦ ((A.scales[b.val]?).bind (·[i.val]?)).getD 0 }
  match A.dependent? with
  | none => groups.check
  | some (dimension, factor, correction) =>
      Law.check { groups with dimension, factor, correction }

/-- The parts of a proof that are the same for all statements. -/
structure Checked where
  /-- The certificate. -/
  term : Expr
  /-- The proof of its check. -/
  proof : Expr

/-- Check the certificate. -/
def check : MetaM Checked := do
  let groups ← A.quoteGroups
  let sizes := #[mkNatLit n, mkNatLit m, mkNatLit k]
  let (term, check) ← match A.dependent? with
    | none => pure (groups, mkAppN (mkConst ``Groups.check) (sizes.push groups))
    | some (dimension, factor, correction) => do
        let law := mkAppN (mkConst ``Law.mk) (sizes ++ #[groups, ← quoteVerifiedExpr dimension,
          ← quoteVerifiedExpr factor, ← quoteVerifiedExpr correction])
        pure (law, mkAppN (mkConst ``Law.check) (sizes.push law))
  let proof ← decideByKernel "dimensionless" (← mkEq check (mkConst ``Bool.true))
  return { term, proof }

/-- The function `f` as a function of a vector. -/
private def onVectors (n : ℕ) (f : Expr) : MetaM Expr :=
  withLocalDeclD `q (vectorType n) fun q ↦ do mkLambdaFVars #[q] (mkAppN f (← entries q n))

/-- The hypotheses about the entries of a vector `q` from `h : Domain ![…] q`. -/
private def entryFacts (h : Expr) : MetaM (Array (Option Expr)) :=
  (Array.ofFn A.free).mapIdxM fun i free ↦ do
    if free then return none
    return some (mkApp2 h (← finLiteral i n) (← mkEqRefl (mkConst ``Bool.false)))

/-- The type `∀ i, 0 < u i`. -/
private def positiveType (u : Expr) (m : ℕ) : MetaM Expr :=
  withLocalDeclD `b (mkApp (mkConst ``Fin) (mkNatLit m)) fun b ↦ do
    mkForallFVars #[b] (← mkAppM ``LT.lt #[← Elaboration.RealExpression.realNumeral 0, mkApp u b])

/-- The type `Domain ![…] q`. -/
private def domainType (q : Expr) : MetaM Expr :=
  return mkAppN (mkConst ``Domain [.zero])
    #[mkApp (mkConst ``Fin) (mkNatLit n), ← flags A.free, q]

/-- The hypothesis of the theorems about vectors, from a proof of `covariance`. -/
private def vectorCovariance (h : Expr) : MetaM Expr :=
  withLocalDeclD `u (vectorType m) fun u ↦ do
  withLocalDeclD `hu (← positiveType u m) fun hu ↦ do
  withLocalDeclD `q (vectorType n) fun q ↦ do
  withLocalDeclD `hq (← A.domainType q) fun hq ↦ do
    let positive ← (Array.range m).mapM fun b ↦ return mkApp hu (← finLiteral b m)
    let proof := mkAppN h ((← entries u m) ++ positive)
    let proof := mkAppN proof ((← entries q n) ++ (← A.entryFacts hq).filterMap id)
    let proof ← if A.dependent?.isSome then pure proof else mkAppM ``propext #[proof]
    mkLambdaFVars #[u, hu, q, hq] proof

/-- The proof that a function with `h : covariance` is `ownFunction` of the groups. -/
def dependenceProof (c : Checked) (names : Names) (f h : Expr) : MetaM Expr :=
  withPositive names.quantities (fun i ↦ if h : i < n then A.free ⟨i, h⟩ else false)
    fun qs hqs ↦ do
      let sizes := #[mkNatLit n, mkNatLit m, mkNatLit k]
      let point := #[← vectorLiteral (mkConst ``Real) qs, ← domainProof qs hqs false]
      let h ← A.vectorCovariance h
      let proof ← if A.dependent?.isSome then
          pure <| mkAppN (mkConst ``Law.eq_of_equivariant [.zero]) (sizes ++
            #[c.term, mkConst ``Real, ← synthInstance (← mkAppOptM ``MulAction
              #[mkConst ``Real, mkConst ``Real, none]), ← onVectors n f, c.proof, h] ++ point)
        else
          let proof := mkAppN (mkConst ``Groups.eq_of_invariant [.zero]) (sizes ++
            #[c.term, c.proof, mkSort .zero, ← onVectors n f, h] ++ point)
          pure <| mkAppN (mkConst ``Iff.of_eq) #[mkAppN f qs,
            ← A.ownFunction f (← (Array.ofFn A.groups).mapM (valueAt · qs)), proof]
      mkLambdaFVars (binders qs hqs) proof

/-- The proof that a function with `h : dependence` for `g` satisfies `covariance`. -/
def covarianceProof (c : Checked) (names : Names) (f g h : Expr) : MetaM Expr :=
  withPositive names.bases (fun _ ↦ false) fun us hus ↦
  withPositive names.quantities (fun i ↦ if h : i < n then A.free ⟨i, h⟩ else false)
    fun qs hqs ↦ do
      let sizes := #[mkNatLit n, mkNatLit m, mkNatLit k]
      let onGroups ← withLocalDeclD `x (vectorType k) fun x ↦ do
        mkLambdaFVars #[x] (mkAppN g (← entries x k))
      let given ← withLocalDeclD `q (vectorType n) fun q ↦ do
        withLocalDeclD `hq (← A.domainType q) fun hq ↦ do
          let proof := mkAppN h ((← entries q n) ++ (← A.entryFacts hq).filterMap id)
          let proof ← if A.dependent?.isSome then pure proof else mkAppM ``propext #[proof]
          mkLambdaFVars #[q, hq] proof
      let point := #[← vectorLiteral (mkConst ``Real) us, ← domainProof us hus true,
        ← vectorLiteral (mkConst ``Real) qs, ← domainProof qs hqs false]
      let f' ← onVectors n f
      let proof ← if A.dependent?.isSome then
          pure <| mkAppN (mkConst ``Law.equivariant_of_eq [.zero]) (sizes ++
            #[c.term, mkConst ``Real, ← synthInstance (← mkAppOptM ``MulAction
              #[mkConst ``Real, mkConst ``Real, none]), f', c.proof, onGroups, given] ++ point)
        else
          let proof := mkAppN (mkConst ``Groups.invariant_of_eq [.zero]) (sizes ++
            #[c.term, c.proof, mkSort .zero, f', onGroups, given] ++ point)
          let scaled ← (Array.ofFn A.dimensions).zipIdx.mapM fun (d, i) ↦ do
            mkAppM ``HMul.hMul #[← valueAt d us, qs[i]!]
          pure <| mkAppN (mkConst ``Iff.of_eq) #[mkAppN f scaled, mkAppN f qs, proof]
      mkLambdaFVars (binders us hus) (← mkLambdaFVars (binders qs hqs) proof)

/-- `∀ f, covariance f ↔ ∃ g, f = factor * g groups`, with its proof. -/
def equivalence (c : Checked) (names : Names) : MetaM (Expr × Expr) :=
  withLocalDeclD names.function (A.functionType n) fun f ↦ do
    let given ← A.covariance names f
    let type := A.functionType k
    let predicate ← withLocalDeclD names.result type fun g ↦ do
      mkLambdaFVars #[g] (← A.dependence names f fun xs ↦ return mkAppN g xs)
    let result ← mkAppM ``Exists #[predicate]
    let forward ← withLocalDeclD `h given fun h ↦ do
      let witness ← withLocalDeclsDND ((Array.range k).map fun i ↦
          ((`x).appendIndexAfter (i + 1), mkConst ``Real)) fun xs ↦ do
        mkLambdaFVars xs (← A.ownFunction f xs)
      mkLambdaFVars #[h] <| mkAppN (mkConst ``Exists.intro [← getLevel type])
        #[type, predicate, witness, ← A.dependenceProof c names f h]
    let backward ← withLocalDeclD `h result fun h ↦ do
      let step ← withLocalDeclD names.result type fun g ↦ do
        withLocalDeclD `hg (predicate.beta #[g]) fun hg ↦ do
          mkLambdaFVars #[g, hg] (← A.covarianceProof c names f g hg)
      mkLambdaFVars #[h] <| mkAppN (mkConst ``Exists.elim [← getLevel type])
        #[type, predicate, given, h, step]
    let statement ← mkForallFVars #[f] (mkIff given result)
    let proof ← mkLambdaFVars #[f] <|
      mkAppN (mkConst ``Iff.intro) #[given, result, forward, backward]
    return (statement, proof)

/-- `∀ f, covariance f → f = factor * f (values of the groups)`, with its proof. -/
def similarity (c : Checked) (names : Names) : MetaM (Expr × Expr) :=
  withLocalDeclD names.function (A.functionType n) fun f ↦ do
    withLocalDeclD `h (← A.covariance names f) fun h ↦ do
      let conclusion ← A.dependence names f (A.ownFunction f)
      return (← mkForallFVars #[f, h] conclusion,
        ← mkLambdaFVars #[f, h] (← A.dependenceProof c names f h))

/-- The statement that the groups take all positive values, with its proof. -/
def independence (names : Names) : MetaM (Expr × Expr) := do
  let groups ← A.quoteGroups
  let sizes := #[mkNatLit n, mkNatLit m, mkNatLit k]
  let proof ← decideByKernel "dimensionless" (← mkEq
    (mkAppN (mkConst ``Groups.independent) (sizes.push groups)) (mkConst ``Bool.true))
  let values := (Array.range k).map fun i ↦
    if k == 1 then `x else .mkSimple s!"x{(i + 1).toSubscriptString}"
  withPositive values (fun _ ↦ false) fun xs hxs ↦ do
    let vector ← vectorLiteral (mkConst ``Real) xs
    let both := mkAppN (mkConst ``Groups.values_representative)
      (sizes ++ #[groups, proof, vector, ← domainProof xs hxs true])
    let positive ← mkAppM ``And.left #[both]
    let values ← mkAppM ``And.right #[both]
    let zero ← Elaboration.RealExpression.realNumeral 0
    let conjuncts (qs : Array Expr) : MetaM (Array Expr) := do
      return (← qs.mapM fun q ↦ mkAppM ``LT.lt #[zero, q]) ++
        (← (Array.ofFn A.groups).zipIdx.mapM fun (group, l) ↦ do
          mkEq (← valueAt group qs) xs[l]!)
    let proofs := (← (Array.range n).mapM fun i ↦ return mkApp positive (← finLiteral i n)) ++
      (← (Array.range k).mapM fun l ↦ do mkAppM ``congrFun #[values, ← finLiteral l k])
    let own ← (Array.ofFn A.normal).mapM (valueAt · xs)
    -- `∃ q₁ …, p₁ ∧ …` from the last quantity to the first.
    let rec build (names : List Name) (chosen : Array Expr) (written : Array Expr) :
        MetaM (Expr × Expr) := do
      match names with
      | [] =>
          let types := (← conjuncts written).toList
          let real := (← conjuncts chosen).toList
          let some last := types.getLast? | throwError "dimensionless: internal error"
          let some lastReal := real.getLast? | throwError "dimensionless: internal error"
          let some lastProof := proofs.back? | throwError "dimensionless: internal error"
          let type := types.dropLast.foldr mkAnd last
          let (_, proof) := (real.dropLast.zip proofs.toList).foldr
            (init := (lastReal, lastProof)) fun (p, h) (q, rest) ↦
              (mkAnd p q, mkAppN (mkConst ``And.intro) #[p, q, h, rest])
          return (type, proof)
      | name :: rest =>
          withLocalDeclD name (mkConst ``Real) fun q ↦ do
            let value := own[chosen.size]!
            let (type, proof) ← build rest (chosen.push value) (written.push q)
            let predicate ← mkLambdaFVars #[q] type
            return (← mkAppM ``Exists #[predicate],
              mkAppN (mkConst ``Exists.intro [.succ .zero])
                #[mkConst ``Real, predicate, value, proof.replaceFVar q value])
    let (type, proof) ← build names.quantities.toList #[] #[]
    return (← mkForallFVars (binders xs hxs) type, ← mkLambdaFVars (binders xs hxs) proof)

end Analysis

/-- The data for the statement that a quantity of the dimension `d` is `0`. -/
def vanishingAnalysis {n m : ℕ} (free : Fin n → Bool) (dimensions : Fin n → Verified.Expr (Fin m))
    (d : Verified.Expr (Fin m)) : Analysis n m 0 :=
  { free, dimensions, groups := nofun, scales := #[], normal := fun _ ↦ .nat 1
    dependent? := some (d, .nat 1, .nat 1) }

/-- `∀ f, covariance f → f = 0` for a dimension `d` that the vector `w` separates from those of the
quantities, with its proof. -/
def vanishing {n m : ℕ} (free : Fin n → Bool) (dimensions : Fin n → Verified.Expr (Fin m))
    (d : Verified.Expr (Fin m)) (w : Array ℚ) (names : Names) : MetaM (Expr × Expr) := do
  let A := vanishingAnalysis free dimensions d
  let term ← quoteQuantities free dimensions
  let d' ← quoteVerifiedExpr d
  let w' ← vectorLiteral (mkConst ``Rat) (← w.mapM SpecialFunctions.quoteRat)
  let proof ← decideByKernel "dimensionless" (← mkEq
    (mkAppN (mkConst ``Quantities.excludes) #[mkNatLit n, mkNatLit m, term, d', w'])
    (mkConst ``Bool.true))
  let real := mkConst ``Real
  withLocalDeclD names.function (A.functionType n) fun f ↦ do
    withLocalDeclD `h (← A.covariance names f) fun h ↦ do
    Analysis.withPositive names.quantities (fun i ↦ if h : i < n then free ⟨i, h⟩ else false)
      fun qs hqs ↦ do
        let binders := #[f, h] ++ Analysis.binders qs hqs
        let conclusion ← mkEq (mkAppN f qs) (← Elaboration.RealExpression.realNumeral 0)
        let proof := mkAppN (mkConst ``Quantities.eq_zero_of_excludes [.zero])
          #[mkNatLit n, mkNatLit m, term, d', w', proof, real,
            ← synthInstance (← mkAppM ``AddCommGroup #[real]),
            ← synthInstance (← mkAppOptM ``_root_.Module #[real, real, none, none]),
            ← Analysis.onVectors n f,
            ← A.vectorCovariance h, ← vectorLiteral real qs, ← Analysis.domainProof qs hqs false]
        return (← mkForallFVars binders conclusion, ← mkLambdaFVars binders proof)

/-! ## The command -/

/-- A proof of a statement with evaluated expressions, in ordinary notation. -/
def inOrdinaryNotation (statement proof : Expr) : MetaM Expr := do
  let cleaned ← Digits.cleanProof (← mkExpectedTypeHint proof statement)
    [``one_mul, ``mul_one, ``div_one] (simprocs := true)
  mkExpectedTypeHint cleaned (Digits.restoreNames statement (← inferType cleaned))

/-- The quantities of the brackets of `#cas [dimensionless …]`. -/
structure Input where
  /-- The names with the dimensions. -/
  quantities : Array (TSyntax `ident × TSyntax `term) := #[]
  /-- The quantities that may be any real number. -/
  reals : Array (TSyntax `ident) := #[]

/-- The data of a command, with names in place of syntax. -/
structure System where
  /-- The base dimensions. -/
  bases : Array Name
  /-- The quantities. -/
  names : Array Name
  /-- Their dimensions. -/
  dimensions : Array (Verified.Expr (Fin bases.size))
  /-- Which of them may be any real number. -/
  free : Array Bool

/-- The exponents of a dimension. -/
def exponentsOf {m : ℕ} (dimension : Verified.Expr (Fin m)) : Option (Array ℚ) :=
  (exponents? allPositive dimension).map Array.ofFn

/-- Read a dimension over the base dimensions. -/
private def readDimension (bases : Array Name) (stx : TSyntax `term) :
    CommandElabM (Verified.Expr (Fin bases.size)) := do
  let reified ← parseWithLeading stx []
  let expression := reified.expr.mapVars fun i ↦
    match bases.finIdxOf? (reified.names.get i) with
    | some b => .var b
    | none => .nat 0
  if (exponents? allPositive expression).isNone then
    throwErrorAt stx "dimensionless: the dimension {surfaceText stx} is not a product of powers of \
      base dimensions"
  return expression

/-- Read the quantities and the dimension of the dependent quantity. -/
def Input.system (input : Input) (target? : Option (TSyntax `ident × TSyntax `term)) :
    CommandElabM System := do
  let mut names := #[]
  for (x, _) in input.quantities ++ target?.toArray do
    let name := x.getId.eraseMacroScopes
    checkVariable x "dimensionless" name
    if names.contains name then
      throwErrorAt x "dimensionless: {renderName name} has two dimensions"
    names := names.push name
  let mut bases := #[]
  for (_, dimension) in input.quantities ++ target?.toArray do
    for name in (← parseWithLeading dimension []).names do
      unless bases.contains name do bases := bases.push name
  if bases.isEmpty then
    throwError "dimensionless: all quantities have the dimension 1, so there is nothing to find"
  let dimensions ← input.quantities.mapM fun (_, dimension) ↦ readDimension bases dimension
  let mut free := dimensions.map fun d ↦ (exponentsOf d).any (·.all (· == 0))
  for x in input.reals do
    let some i := names.idxOf? x.getId.eraseMacroScopes
      | throwErrorAt x "dimensionless: {renderName x.getId} has no dimension"
    free := free.setIfInBounds i true
  return { bases, names := names.extract 0 input.quantities.size, dimensions, free }

/-- The names of a statement. A factor of a base dimension with the name of a quantity gets a
prime. -/
def System.statementNames (system : System) (function : Name) (count : Nat) : Names :=
  let taken := system.names.push function
  let bases := system.bases.map fun name ↦
    if taken.contains name then name.appendAfter "'" else name
  let candidates := if count == 0 then #[`c, `C, `k, `K] else #[`g, `h, `G, `H, `φ]
  let result := (candidates.find? fun x ↦ !(taken ++ bases).contains x).getD `result
  { bases, quantities := system.names, function, result }

/-- The quantities with their ranges. -/
def System.domain (system : System) : String :=
  let part (free : Bool) (text : String) : List String :=
    let names := (system.names.zip system.free).filter (·.2 == free) |>.map (·.1)
    if names.isEmpty then [] else [renderNames names.toList ++ text]
  ", ".intercalate (part false " > 0" ++ part true " ∈ ℝ")

/-- Run `#cas [dimensionless …] (F : d)`, or without the dependent quantity. -/
def logDimensionless (ref : Syntax) (input : Input)
    (target? : Option (TSyntax `ident × TSyntax `term)) : CommandElabM Unit := do
  let system ← input.system target?
  let n := system.names.size
  let m := system.bases.size
  let free (i : Fin n) : Bool := system.free[i.val]?.getD false
  let dimensions (i : Fin n) : Verified.Expr (Fin m) := system.dimensions[i.val]?.getD (.nat 1)
  let D : QMatrix := system.dimensions.map fun d ↦ (exponentsOf d).getD #[]
  let dependent? ← target?.mapM fun (x, stx) ↦
    return (x.getId.eraseMacroScopes, ← readDimension system.bases stx)
  let texts := input.quantities.map fun (x, d) ↦ s!"{renderName x.getId} : {surfaceText d}"
  let summary : ReportSummary := {
    domain := system.domain
    input := match target? with
      | some (x, d) =>
          s!"{renderName x.getId} : {surfaceText d}, from {", ".intercalate texts.toList}"
      | none => ", ".intercalate texts.toList
    inputType := "quantities with their dimensions", output := "", outputType := "" }
  let function := (dependent?.map (·.1)).getD
    ((#[`R, `P, `Q].find? (!system.names.contains ·)).getD `relation)
  let step (label : String) (theoremName : Name) (pair : Expr × Expr) :
      MetaM UncheckedExplanationStep := do
    let proof ← inOrdinaryNotation pair.1 pair.2
    return { label, proposition := ← inferType proof, proof, theoremName? := some theoremName }
  let (summary, steps) ← liftTermElabM <| PolySystems.withProofBudget do
    -- A dimension that is not a product of the others.
    if let some (name, d) := dependent? then
      let e := (exponentsOf d).getD #[]
      if (combination? D e).isNone then
        let some w := QMatrix.solve? (D.push e) ((Array.replicate n 0).push 1) m
          | throwError "dimensionless: internal error"
        let statement ← vanishing free dimensions d w (system.statementNames function 1)
        return ({ summary with
          output := s!"{renderName name} = 0"
          outputType := "its dimension is not a product of powers of those of the quantities" },
          #[← step "The quantity is zero" ``Quantities.eq_zero_of_excludes statement])
    let found ← match search D system.free m with
      | .ok found => pure found
      | .error i => do
          let (x, d) := input.quantities[i]!
          throwErrorAt x "dimensionless: {renderName x.getId} may be negative, and its dimension \
            {surfaceText d} is not a product of powers of those of the positive quantities; \
            without {renderName x.getId} ∈ ℝ it is positive"
    let k := found.groups.size
    let names := system.statementNames function k
    let groups (l : Fin k) : Verified.Expr (Fin n) :=
      let e := found.groups[l.val]!.2
      monomialExpr fun i ↦ e[i.val]!
    let normal (i : Fin n) : Verified.Expr (Fin k) :=
      match (List.finRange k).find? fun l ↦ found.groups[l.val]!.1 == i.val with
      | some l => .var l
      | none => .nat 1
    -- The monomial `u⁻ᵈ` at the factors of the units.
    let factor (d : Verified.Expr (Fin m)) : Verified.Expr (Fin n) :=
      let e := (exponentsOf d).getD #[]
      monomialExpr fun i ↦ (Array.range m).foldl (init := 0) fun sum b ↦
        sum - e[b]! * (found.scales[b]!)[i.val]!
    let A : Analysis n m k := { free, dimensions, groups, scales := found.scales, normal
                                dependent? := dependent?.map fun (_, d) ↦ (d, factor d, .nat 1) }
    let checked ← A.check
    let text (expr : Verified.Expr (Fin n)) : String :=
      expr.renderWith fun i ↦ renderName (system.names[i.val]?.getD .anonymous)
    let groupTexts := (List.ofFn groups).map text
    match dependent? with
    | some (name, d) =>
        let factor := factor d
        let isOne := factor == .nat 1
        let result := renderName names.result
        let value := if k == 0 then if isOne then result else s!"{result}*{text factor}" else
          (if isOne then "" else s!"{text factor}*") ++ s!"{result}({", ".intercalate groupTexts})"
        let mut steps := #[← step "Every law of this kind" ``Law.equivariant_iff
          (← A.equivalence checked names)]
        if k > 0 then
          steps := steps.push (← step "The function in terms of the quantity itself"
            ``Law.eq_of_equivariant (← A.similarity checked names))
        return ({ summary with
          output := s!"{renderName name} = {value}"
          outputType := if k == 0 then "up to a constant" else "in dimensionless products" }, steps)
    | none =>
        let mut steps := #[← step "Every relation that holds in all units"
          ``Groups.invariant_iff (← A.equivalence checked names)]
        if k > 0 then
          steps := steps.push (← step "The products are independent"
            ``Groups.values_representative (← A.independence names))
        return ({ summary with
          output := if k == 0 then "none" else ", ".intercalate groupTexts
          outputType := "independent dimensionless products" }, steps)
  let report ← liftTermElabM <| evidenceReportMessage steps
  logReport ref summary #[report]
  offerExample (steps[0]?.map (·.proposition))

end CAS.Command.Dimensionless

namespace CAS.Command

open Lean Elab Command

/-- A part of the brackets of `#cas [dimensionless …]`. -/
declare_syntax_cat casQuantityPart

/-- Quantities with the same dimension. -/
syntax (name := casQuantityDimension) atomic(ident+ " : ") term : casQuantityPart

/-- Quantities that may be any real number. -/
syntax (name := casQuantityReal) atomic(ident+ " ∈ ") term : casQuantityPart

/-- `#cas [dimensionless ρ : M/L^3, v : L/T, …] (F : M*L/T^2)` finds the most general law for a
quantity `F` that depends on quantities with the given dimensions and holds in all units: a monomial
times a function of dimensionless products (Buckingham's theorem). Without `F` it gives the
products, which describe every relation between the quantities that holds in all units.

## Theorem
The report states and proves, for every `F : ℝ → … → ℝ`, that
`∀ M L T > 0, ∀ ρ v … > 0, F (M/L^3 * ρ) (L/T * v) … = M*L/T^2 * F ρ v …` holds if and only if
`∃ g, ∀ ρ v … > 0, F ρ v … = A * g p …`, with the printed monomial `A` and products `p …`
(`CAS.Analysis.Dimension.Law.equivariant_iff`), and that `F ρ v … = A * F q …` for the values `q …`
of the quantities in units where some of them are `1`.
Without products `g` is a constant `c`. When the dimension of `F` is not a product of powers of
those of the quantities, it proves that `F` is `0`. Without `F` the theorem is the equivalence for
relations `R : ℝ → … → Prop`, with `↔` in place of the equations, and a second theorem says that the
products take all positive values, so none of them is a function of the others.

## Conditions and limits
A dimension is a product of powers of names with rational exponents, and `1` for a number without
dimension. The names are the base dimensions, and any names can be used. The quantities are
positive, except those of dimension `1` and those that are listed as `x ∈ ℝ`. The dimension of such
a quantity has to be a product of powers of those of the positive ones. The law says how `F` depends
on the quantities that are given, so a quantity that is left out is assumed to have no influence.

## Options
None. The order of the quantities decides which products are printed: the first quantities with
independent dimensions serve as units, and each other quantity gives one product.

## Examples
```lean
#cas [dimensionless ρ : M/L^3, v : L/T, d : L, μ : M/(L*T)] (F : M*L/T^2)
```
```output
Output (in dimensionless products): F = ρ*v^2*d^2*g(μ/(ρ*v*d))
```
```lean
#cas [dimensionless ℓ : L, g : L/T^2, m : M] (t : T)
```
```output
Output (up to a constant): t = c*sqrt(ℓ/g)
```
```lean
#cas [dimensionless ρ : M/L^3, v : L/T, d : L, μ : M/(L*T)]
```
```output
Output (independent dimensionless products): μ/(ρ*v*d)
```

## In a proof
```lean
theorem pendulum (t : ℝ → ℝ → ℝ)
    (h : ∀ L T : ℝ, 0 < L → 0 < T → ∀ ℓ g : ℝ, 0 < ℓ → 0 < g →
      t (L * ℓ) (L / T ^ 2 * g) = T * t ℓ g) :
    ∃ c : ℝ, ∀ ℓ g : ℝ, 0 < ℓ → 0 < g → t ℓ g = 2 * Real.pi * c * √(ℓ / g) := by
  cas
```

## See also
Mathematica `DimensionalCombinations` and `NondimensionalizationTransform`, SymPy
`sympy.physics.units`. The mode `eliminate`, for relations between given functions.

## Possible issues
```lean
#cas [dimensionless v : L/T, d : L] (F : M*L/T^2)
```
```output
Output (its dimension is not a product of powers of those of the quantities): F = 0
```
A force needs a quantity that contains a mass. With a density or a mass in the list there is a
law. -/
syntax (name := casDimensionlessCommand)
  "#cas" "[" &"dimensionless" casQuantityPart,+ "]" (ppSpace colGt term)? : command

elab_rules : command
  | `(#cas [dimensionless $parts:casQuantityPart,*] $[$body?:term]?) => do
      let mut input : Dimensionless.Input := {}
      for part in parts.getElems do
        match part with
        | `(casQuantityPart| $xs:ident* : $dimension:term) =>
            input := { input with quantities := input.quantities ++ xs.map (·, dimension) }
        | `(casQuantityPart| $xs:ident* ∈ $set:term) =>
            unless surfaceText set == "ℝ" do
              throwErrorAt set "dimensionless: expected ℝ, for quantities that may be negative"
            input := { input with reals := input.reals ++ xs }
        | _ => throwUnsupportedSyntax
      let target? ← body?.mapM fun body ↦ do
        match (⟨LinearAlgebra.unparen body⟩ : TSyntax `term) with
        | `(($x:ident : $dimension:term)) => return (x, dimension)
        | _ => throwErrorAt body "dimensionless: expected a quantity with its dimension, such as \
            (F : M*L/T^2)"
      Dimensionless.logDimensionless (← getRef) input target?

end CAS.Command
