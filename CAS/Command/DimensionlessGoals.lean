/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Dimensionless
public import CAS.Command.ExpectationReader
public import CAS.Tactic.Syntax
public meta import CAS.Command.Dimensionless
public meta import CAS.Command.ExpectationReader
public meta import CAS.Tactic.RouteRegistry

/-!
# Dimensional analysis in a proof

Bare `cas` uses a hypothesis that a function changes with the units as its dimension says,
`∀ M L T, 0 < M → … → ∀ ρ v …, 0 < ρ → … → F (M / L ^ 3 * ρ) … = M * L / T ^ 2 * F ρ v …`, or that a
relation holds in all units, with `↔` in place of `=`. It proves

* `∃ g, ∀ ρ v …, 0 < ρ → … → F ρ v … = A * g p …` for a constant times a monomial `A` and
  dimensionless products `p …` that the goal gives, and `∃ c, …` when there is no such product;
* `F a … = 0` when the dimension of `F` is not a product of powers of those of the quantities;
* equations between values of `F`, such as
  `F ρ v d μ = ρ * v ^ 2 * d ^ 2 * F 1 1 1 (μ / (ρ * v * d))` or the scaling law between a model and
  the original;
* the equivalences of `#cas [dimensionless …]`, where the hypothesis is one side.

## Implementation notes

The dimensions come from the hypothesis and the products from the goal, so the products need not be
those of the command: rational linear algebra finds the certificate of
`CAS.Analysis.Dimension.Groups` for them, or says which product is missing. For an equation each
value of `F` is written with the same function of the products of the command. The products of all
values have to be equal, also by hypotheses such as equal Reynolds numbers, and the equation between
the monomials that is left is proved by `field_simp` or by `cas`.
-/

public meta section

namespace CAS.Command.DimensionlessGoals

open Lean Elab Tactic Meta
open CAS.Analysis.Dimension (exponents? allPositive)
open CAS.Command.Dimensionless
open CAS.Command.LinearAlgebra (QMatrix)
open CAS.Command.Expectation (prove?)
open CAS.Command (renderName)

/-! ## Reading statements -/

/-- Constant factors of an expression replaced by `1`. -/
private def withoutConstants {n : ℕ} (expr : Verified.Expr (Fin n)) : Verified.Expr (Fin n) :=
  if !hasVars expr then .nat 1 else match expr with
  | .mul a b => .mul (withoutConstants a) (withoutConstants b)
  | .div a b => .div (withoutConstants a) (withoutConstants b)
  | .neg a => withoutConstants a
  | .pow a n => .pow (withoutConstants a) n
  | .sqrt a => .sqrt (withoutConstants a)
  | .rpow a b => if hasVars b then expr else .rpow (withoutConstants a) b
  | _ => expr
where
  /-- Whether an expression has a variable. -/
  hasVars (expr : Verified.Expr (Fin n)) : Bool := (List.finRange n).any expr.containsVar

/-- The exponents of terms as monomials in `atoms`, up to constant factors when `constants` is
true, and `none` for a term that is not one. -/
def exponentsOver (atoms terms : Array Expr) (constants : Bool := false) :
    MetaM (Array (Option (Array ℚ))) := do
  let (quoted, table) ← Tactic.RealExpression.reifyOverAtoms "cas dimensionless" atoms terms
  return quoted.map fun term ↦ do
    let read ← Tactic.KernelReadBack.explicitExpression? term
    let size := table.size
    if h : 0 < size then
      let expr : Verified.Expr (Fin size) :=
        read.mapVars fun i ↦ .var ⟨i % size, Nat.mod_lt i h⟩
      let exponents ← exponents? allPositive (if constants then withoutConstants expr else expr)
      let all := Array.ofFn exponents
      guard ((all.extract atoms.size all.size).all (· == 0))
      return all.extract 0 atoms.size
    else none

/-- The application of `function` to `count` of the variables `xs`, all different. -/
private def ownApplication? (function : Expr) (count : Nat) (xs : Array Expr) (e : Expr) :
    Option Expr :=
  e.find? fun e ↦ e.getAppFn == function && e.getAppNumArgs == count &&
    e.getAppArgs.all xs.contains && e.getAppArgs.toList.eraseDups.length == count

/-- A statement that a function changes with the units as its dimension says. -/
structure Covariance where
  /-- The function. -/
  function : Expr
  /-- The number of base dimensions. -/
  bases : Nat
  /-- The exponents of the dimensions of the quantities. -/
  dimensions : QMatrix
  /-- The exponents of the dimension of the function, `none` for a relation. -/
  dependent? : Option (Array ℚ)
  /-- The names of the quantities. -/
  names : Array Name
  /-- For each bound variable that is a number, its position among the base dimensions and then the
  quantities. -/
  roles : Array (Option Nat)

/-- The sides of an equation of real numbers or of an equivalence, and whether it is the latter. -/
private def sides? (body : Expr) : Option (Expr × Expr × Bool) :=
  match body.eq?, body.iff? with
  | some (type, a, b), _ => if type.isConstOf ``Real then some (a, b, false) else none
  | _, some (a, b) => some (a, b, true)
  | _, _ => none

/-- Read a statement as a covariance. -/
def readCovariance? (statement : Expr) : MetaM (Option Covariance) := do
  unless statement.isForall do return none
  forallTelescope statement fun xs body ↦ do
    let some (left, right, relation) := sides? body.consumeMData | return none
    let function := left.getAppFn
    unless function.isFVar && !xs.contains function && left.getAppNumArgs > 0 do return none
    let some own := ownApplication? function left.getAppNumArgs xs right | return none
    if relation && own != right then return none
    let quantities := own.getAppArgs
    let bases ← xs.filterM fun x ↦
      return !quantities.contains x && (← inferType x).isConstOf ``Real
    if bases.isEmpty then return none
    -- The values of a relation are no numbers.
    let atoms := quantities ++ if relation then #[] else #[own]
    let terms := left.getAppArgs ++ if relation then #[] else #[right]
    let read ← try exponentsOver (bases ++ atoms) terms catch _ => return none
    let mut dimensions := #[]
    for i in [:atoms.size] do
      let some exponents := read[i]! | return none
      -- The quantity, or the value of the function, occurs once.
      for j in [:atoms.size] do
        unless exponents[bases.size + j]! == (if i == j then 1 else 0) do return none
      dimensions := dimensions.push (exponents.extract 0 bases.size)
    return some {
      function, bases := bases.size, dimensions := dimensions.extract 0 quantities.size
      dependent? := if relation then none else dimensions.back?
      names := ← quantities.mapM fun q ↦ return (← q.fvarId!.getUserName).eraseMacroScopes
      roles := xs.map fun x ↦ (bases ++ quantities).idxOf? x }

/-- A proof of `body` for the values of its bound variables, where the hypotheses are proved from
the context. -/
private partial def specialize (proof : Expr) (roles : List (Option Nat)) (values : Array Expr) :
    MetaM Expr := do
  match roles with
  | [] => return proof
  | some i :: rest => specialize (mkApp proof values[i]!) rest values
  | none :: rest => do
      let .forallE _ type _ _ ← whnfR (← inferType proof)
        | throwError "internal error: a hypothesis"
      let some fact ← prove? type (← `(tactic| first | assumption | positivity))
        | throwError "the hypothesis needs {← renderProp type}"
      specialize (mkApp proof fact) rest values

/-! ## Equations between monomials -/

/-- A term with evaluated expressions in ordinary notation, with the proof that it is equal. -/
private def ordinary (e : Expr) : MetaM (Expr × Expr) := do
  let context ← Simp.mkContext {}
    (simpTheorems := #[← Digits.cleanSimpTheorems [``one_mul, ``mul_one, ``div_one]])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp e context #[← Simp.getSimprocs]
  return (result.expr, ← result.getProof)

/-- The tactic for equations between monomials. -/
private def monomialTactic : MetaM (TSyntax `tactic) :=
  `(tactic| first
    | rfl
    | ring1
    | (field_simp; done)
    | (field_simp; ring1)
    | (norm_num; done)
    | cas)

/-- A proof of `a = b` for monomials, which may be written with evaluated expressions. -/
private def monomialEquation (a b : Expr) : MetaM Expr := do
  let (a', ha) ← ordinary a
  let (b', hb) ← ordinary b
  let goal ← mkEq a' b'
  let some h ← prove? goal (← monomialTactic)
    | throwError "{← renderProp goal} was not proved"
  mkEqTrans ha (← mkEqTrans h (← mkEqSymm hb))

/-- `a * b`, as a function of `b`. -/
private def timesLeft (a : Expr) : MetaM Expr :=
  withLocalDeclD `y (mkConst ``Real) fun y ↦ do
    mkLambdaFVars #[y] (← mkAppM ``HMul.hMul #[a, y])

/-- From a proof of `b = c` one of `a * b = a * c`. -/
private def mulLeft (a h : Expr) : MetaM Expr := do
  let proof ← mkCongrArg (← timesLeft a) h
  mkExpectedTypeHint proof (← inferType proof).headBeta

/-- A proof of `f a … = f b …` for monomials. -/
private def congruence (f : Expr) (as bs : Array Expr) : MetaM Expr := do
  let mut proof ← mkEqRefl f
  for a in as, b in bs do
    proof ← mkCongr proof (← monomialEquation a b)
  return proof

/-! ## The certificate for given products -/

variable {n m k : ℕ}

/-- The error for an argument that may be negative and has a dimension of its own. -/
private def throwNegative {α : Type} (law : Covariance) (i : ℕ) : MetaM α :=
  throwError "{renderName law.names[i]!} may be negative, and its dimension is not a \
    product of powers of those of the positive arguments"

/-- The certificate for products and a monomial with these exponents. -/
def analysisFor (law : Covariance) (free : Array Bool) (products : QMatrix)
    (factor : Array ℚ) (n m k : ℕ) : MetaM (Dimensionless.Analysis n m k) := do
  let D := law.dimensions
  let name (i : ℕ) : String := renderName law.names[i]!
  let text (e : Array ℚ) : String :=
    (monomialExpr fun i : Fin n ↦ e[i.val]!).renderWith (name ·.val)
  for product in products do
    unless (D.transpose.mulVec product).all (· == 0) do
      throwError "{text product} is not dimensionless"
  let found ← match search D free m with
    | .ok found => pure found
    | .error i => throwNegative law i
  if let some d := law.dependent? then
    unless D.transpose.mulVec factor == d do
      throwError "the monomial {text factor} does not have the dimension of the function"
  -- A row of exponents without dimension as a combination of the products.
  let coefficients (row : Array ℚ) : MetaM (Array ℚ) := do
    let some c := combination? products row
      | throwError "the function can also depend on {text row}, which is dimensionless and not a \
          product of powers of the products in the goal"
    return c
  let scaled (d : Array ℚ) : Array ℚ := (Array.range n).map fun i ↦
    (Array.range m).foldl (init := 0) fun sum b ↦ sum + d[b]! * (found.scales[b]!)[i]!
  let normal ← (Array.range n).mapM fun j ↦ do
    let own := (Array.range n).map fun i ↦ if i == j then (1 : ℚ) else 0
    coefficients (own.zipWith (· + ·) (scaled D[j]!))
  let correction ← match law.dependent? with
    | some d => coefficients ((scaled d).zipWith (fun a b ↦ -a - b) factor)
    | none => pure (Array.replicate k 0)
  let row (e : Array ℚ) (size : ℕ) (i : Fin size) : ℚ := e[i.val]!
  let A : Dimensionless.Analysis n m k := {
    free := fun i ↦ free[i.val]!
    dimensions := fun i ↦ monomialExpr (row D[i.val]! m)
    groups := fun l ↦ monomialExpr (row products[l.val]! n)
    scales := found.scales
    normal := fun i ↦ monomialExpr (row normal[i.val]! k)
    dependent? := law.dependent?.map fun d ↦
      (monomialExpr (row d m), monomialExpr (row factor n), monomialExpr (row correction k)) }
  unless A.isCorrect do
    let names := (Array.range n).filter (free[·]!) |>.map name
    throwError "the goal does not say that {", ".intercalate names.toList} > 0, and this form of \
      the function is only proved for positive numbers"
  return A

/-- Names for the bound variables. -/
private def someNames (n m : ℕ) : Names where
  bases := (Array.range m).map fun i ↦ (`u).appendIndexAfter (i + 1)
  quantities := (Array.range n).map fun i ↦ (`q).appendIndexAfter (i + 1)
  function := `f
  result := `g

/-- The two sides of a covariance or dependence, as they are after `forallTelescope`. -/
private def sidesOf (statement : Expr) : MetaM (Expr × Expr) := do
  let some (a, b, _) := sides? statement | throwError "internal error: an equation"
  return (a, b)

/-- Turn an equation of propositions into an equivalence. -/
private def asStatement (relation : Bool) (equation : Expr) : MetaM Expr :=
  if relation then mkAppM ``Iff.of_eq #[equation] else pure equation

/-- Turn an equivalence into an equation of propositions. -/
private def asEquation (relation : Bool) (proof : Expr) : MetaM Expr :=
  if relation then mkAppM ``propext #[proof] else pure proof

/-- A proof of `A.covariance` from the hypothesis `h`, which is written differently. -/
def canonicalCovariance (law : Covariance) (A : Dimensionless.Analysis n m k) (h : Expr) :
    MetaM Expr := do
  let statement ← A.covariance (someNames n m) law.function
  forallTelescope statement fun xs body ↦ do
    let numbers ← xs.filterM fun x ↦ return (← inferType x).isConstOf ``Real
    let proof ← specialize h law.roles.toList numbers
    let (left, right) ← sidesOf body
    let (left', right') ← sidesOf (← instantiateMVars (← inferType proof)).headBeta
    let relation := law.dependent?.isNone
    let equation ← mkEqTrans (← congruence law.function left.getAppArgs left'.getAppArgs)
      (← asEquation relation proof)
    let equation ← if relation then pure equation else
      mkEqTrans equation (← monomialEquation right' right)
    mkLambdaFVars xs (← asStatement relation equation)

/-! ## The goals -/

/-- The certificate with the products that the search finds. -/
private def ownAnalysis (law : Covariance) (free : Array Bool) (n m : ℕ) :
    MetaM ((k : ℕ) × Dimensionless.Analysis n m k) := do
  let found ← match search law.dimensions free m with
    | .ok found => pure found
    | .error i => throwNegative law i
  let factor := match law.dependent? with
    | some d => (Array.range n).map fun i ↦
        (Array.range m).foldl (init := 0) fun sum b ↦ sum - d[b]! * (found.scales[b]!)[i]!
    | none => Array.replicate n 0
  let products := found.groups.map (·.2)
  return ⟨products.size, ← analysisFor law free products factor n m products.size⟩

/-- The dependence that the body `∀ q …, F q … = A * g p …` of `∃ g, …` states. -/
private structure Dependence where
  /-- The quantities that need not be positive. -/
  free : Array Bool
  /-- The exponents of the products. -/
  products : QMatrix
  /-- The exponents of the monomial. -/
  factor : Array ℚ
  /-- The constant factor of the right side, `none` when it is `1`. -/
  constant? : Option Expr
  /-- The position of each bound number among the quantities. -/
  roles : Array (Option Nat)

/-- The constant factor of a constant times a monomial in `atoms`: its value where they are `1`. -/
private def constantOf (atoms : Array Expr) (term : Expr) : MetaM (Option Expr) := do
  let one ← Elaboration.RealExpression.realNumeral 1
  let (constant, _) ← ordinary (term.replace fun e ↦ if atoms.contains e then some one else none)
  return if constant == one then none else some constant

/-- Read the body of `∃ g, …`. -/
private def readDependence (law : Covariance) (g body : Expr) : MetaM Dependence :=
  forallTelescope body fun xs equation ↦ do
    let some (left, right, _) := sides? equation.consumeMData
      | throwError "expected an equation for the function"
    let quantities := left.getAppArgs
    unless left.getAppFn == law.function && quantities.all xs.contains &&
        quantities.toList.eraseDups.length == quantities.size do
      throwError "expected {← renderTerm law.function} of variables on the left side"
    let arity := (← inferType g).getForallArity
    let some value := right.find? fun e ↦ e.getAppFn == g && !e.hasLooseBVars &&
        e.getAppNumArgs == arity
      | throwError "the right side does not contain the function of the products"
    let n := quantities.size
    let relation := law.dependent?.isNone
    let form := if relation then "a relation between" else
      "a constant times a monomial times a function of"
    let fail {α : Type} : MetaM α :=
      throwError "the right side is not {form} products of powers of the arguments"
    let products ← (← exponentsOver quantities value.getAppArgs).mapM fun exponents? ↦ do
      let some exponents := exponents? | fail
      return exponents
    let (factor, constant?) ← if relation then
        unless right == value do fail
        pure (Array.replicate n 0, none)
      else do
        let #[some exponents] ← exponentsOver (quantities.push value) #[right] (constants := true)
          | fail
        unless exponents[n]! == 1 do fail
        pure (exponents.extract 0 n, ← constantOf (quantities.push value) right)
    let zero ← Elaboration.RealExpression.realNumeral 0
    let free ← quantities.mapM fun q ↦ do
      return (← prove? (← mkAppM ``LT.lt #[zero, q]) (← `(tactic| assumption))).isNone
    return {
      free, products, factor, constant?
      roles := xs.map quantities.idxOf? }

/-- The proof that `A * (c * y) = R[y]` for the value `y` of a function that occurs in the right
side `right` of a dependence with the constant `c`. -/
private def replaceValue (factor : Expr) (constant? : Option Expr) (right value : Expr) :
    MetaM Expr := do
  let equation ← withLocalDeclD `y (mkConst ``Real) fun y ↦ do
    let left ← mkAppM ``HMul.hMul #[factor,
      ← constant?.elim (pure y) fun c ↦ mkAppM ``HMul.hMul #[c, y]]
    mkLambdaFVars #[y] (← monomialEquation left (right.replace fun e ↦
      if e == value then some y else none))
  return equation.beta #[value]

/-- The roles of the binders of `Analysis.covariance` and `Analysis.dependence`. -/
private def canonicalRoles (A : Dimensionless.Analysis n m k) (units : Bool) :
    List (Option Nat) :=
  let quantities (first : Nat) := (List.range n).map (some <| first + ·) ++
    ((List.ofFn A.free).filter (!·)).map fun _ ↦ none
  if units then (List.range m).map some ++ List.replicate m none ++ quantities m else quantities 0

/-- A proof of `∃ g, ∀ q …, F q … = A * g p …` from the hypothesis `h` about `F`. -/
def existsProof (law : Covariance) (h target : Expr) : MetaM Expr := do
  let (``Exists, #[type, predicate]) := target.getAppFnArgs | throwError "expected ∃ g, …"
  let (n, m, k) := (law.dimensions.size, law.bases, type.getForallArity)
  let relation := law.dependent?.isNone
  withLocalDeclD `g type fun g ↦ do
    let body := predicate.beta #[g]
    let given ← readDependence law g body
    let A ← analysisFor law given.free given.products given.factor n m k
    let checked ← A.check
    let own ← A.dependenceProof checked (someNames n m) law.function
      (← canonicalCovariance law A h)
    let witness ← withLocalDeclsDND ((Array.range k).map fun i ↦
        ((`x).appendIndexAfter (i + 1), mkConst ``Real)) fun xs ↦ do
      let value ← A.ownFunction law.function xs
      mkLambdaFVars xs (← given.constant?.elim (pure value) (mkAppM ``HDiv.hDiv #[value, ·]))
    let proof ← forallTelescope body fun xs equation ↦ do
      let (left, right) ← sidesOf equation.consumeMData
      let quantities := left.getAppArgs
      let some value := right.find? fun e ↦ e.getAppFn == g && e.getAppNumArgs == k
        | throwError "internal error: the function of the products"
      let mut first ← asEquation relation (← specialize own (canonicalRoles A false) quantities)
      let products ← (Array.ofFn A.groups).mapM (Dimensionless.valueAt · quantities)
      let second ← congruence witness products value.getAppArgs
      let equation ← if relation then mkEqTrans first second else do
        let some (_, factor, _) := A.dependent? | throwError "internal error: a relation"
        let factor ← Dimensionless.valueAt factor quantities
        let third ← replaceValue factor given.constant? right value
        let mut second := second
        if let some c := given.constant? then
          -- `v = c * (v / c)` for the value `v` of the function.
          let value ← A.ownFunction law.function products
          let some h ← prove? (← mkAppM ``Ne #[c, ← Elaboration.RealExpression.realNumeral 0])
              (← `(tactic| first | positivity | (norm_num; done) | cas))
            | throwError "the constant {← renderTerm c} was not proved to be different from 0"
          first ← mkEqTrans first (← mulLeft factor
            (← mkEqSymm (← mkAppM ``mul_div_cancel₀ #[value, h])))
          second ← mulLeft c second
        mkEqTrans first (← mkEqTrans (← mulLeft factor second) (third.replaceFVar g witness))
      mkLambdaFVars xs (← asStatement relation equation)
    let proof ← mkExpectedTypeHint proof (mkApp predicate witness).headBeta
    return mkAppN (mkConst ``Exists.intro [← getLevel type]) #[type, predicate, witness, proof]

/-- A proof of the covariance `statement` from `h : ∃ g, …`. -/
def covarianceFrom (law : Covariance) (statement h : Expr) : MetaM Expr := do
  let (``Exists, #[type, predicate]) := (← inferType h).getAppFnArgs | throwError "expected ∃ g, …"
  let (n, m, k) := (law.dimensions.size, law.bases, type.getForallArity)
  let relation := law.dependent?.isNone
  let names := someNames n m
  let step ← withLocalDeclD `g type fun g ↦ do
    let body := predicate.beta #[g]
    withLocalDeclD `hg body fun hg ↦ do
      let given ← readDependence law g body
      let A ← analysisFor law given.free given.products given.factor n m k
      let checked ← A.check
      -- The dependence with the terms of the certificate.
      let scaled ← withLocalDeclsDND ((Array.range k).map fun i ↦
          ((`x).appendIndexAfter (i + 1), mkConst ``Real)) fun xs ↦ do
        let value := mkAppN g xs
        mkLambdaFVars xs (← given.constant?.elim (pure value) (mkAppM ``HMul.hMul #[·, value]))
      let canonical ← A.dependence names law.function fun xs ↦ return scaled.beta xs
      let roles := given.roles
      let canonicalProof ← forallTelescope canonical fun xs equation ↦ do
        let quantities := (← sidesOf equation).1.getAppArgs
        let instanceOf ← specialize hg roles.toList quantities
        let (_, right) ← sidesOf (← instantiateMVars (← inferType instanceOf)).headBeta
        let some value := right.find? fun e ↦ e.getAppFn == g && e.getAppNumArgs == k
          | throwError "internal error: the function of the products"
        let products ← (Array.ofFn A.groups).mapM (Dimensionless.valueAt · quantities)
        let second ← congruence g value.getAppArgs products
        let first ← asEquation relation instanceOf
        let equation ← if relation then mkEqTrans first second else do
          let some (_, factor, _) := A.dependent? | throwError "internal error: a relation"
          let factor ← Dimensionless.valueAt factor quantities
          let second ← given.constant?.elim (pure second) (mulLeft · second)
          mkEqTrans first (← mkEqTrans
            (← mkEqSymm (← replaceValue factor given.constant? right value))
            (← mulLeft factor second))
        mkLambdaFVars xs (← asStatement relation equation)
      let own ← A.covarianceProof checked names law.function scaled
        canonicalProof
      let own ← mkExpectedTypeHint own (← A.covariance names law.function)
      let proof ← forallTelescope statement fun xs body ↦ do
        let numbers := Array.ofFn fun i : Fin (m + n) ↦
          (xs.zip law.roles |>.find? (·.2 == some i.val)).elim body (·.1)
        let proof ← specialize own (canonicalRoles A true) numbers
        let (left, right) ← sidesOf body.consumeMData
        let (left', right') ← sidesOf (← instantiateMVars (← inferType proof)).headBeta
        let equation ← mkEqTrans (← congruence law.function left.getAppArgs left'.getAppArgs)
          (← asEquation relation proof)
        let equation ← if relation then pure equation else
          mkEqTrans equation (← monomialEquation right' right)
        mkLambdaFVars xs (← asStatement relation equation)
      mkLambdaFVars #[g, hg] proof
  mkAppM ``Exists.elim #[h, step]

/-- The values of `function` in a statement. -/
private partial def valuesOf (function : Expr) (count : Nat) (e : Expr) : Array Expr := Id.run do
  let mut found := #[]
  let mut rest := e
  repeat
    let some value := rest.find? fun e ↦ e.getAppFn == function && e.getAppNumArgs == count &&
        !e.hasLooseBVars
      | break
    found := found.push value
    rest := rest.replace fun e ↦ if e == value then some (mkConst ``Unit) else none
  return found

/-- A proof of a statement about values of the function from the hypothesis `h` about it. -/
def valuesProof (law : Covariance) (h target : Expr) : MetaM Expr := do
  let (n, m) := (law.dimensions.size, law.bases)
  let relation := law.dependent?.isNone
  let values := valuesOf law.function n target
  if values.isEmpty then throwError "the goal has no value of {← renderTerm law.function}"
  let zero ← Elaboration.RealExpression.realNumeral 0
  let free ← (Array.range n).mapM fun i ↦ values.anyM fun value ↦ do
    return (← prove? (← mkAppM ``LT.lt #[zero, value.getAppArgs[i]!])
      (← `(tactic| first | assumption | positivity))).isNone
  if let some d := law.dependent? then
    if (combination? law.dimensions d).isNone then
      let some w := QMatrix.solve? (law.dimensions.push d) ((Array.replicate n 0).push 1) m
        | throwError "internal error: a dimension"
      let row (e : Array ℚ) (i : Fin m) : ℚ := e[i.val]!
      let dimensions (i : Fin n) := monomialExpr (row law.dimensions[i.val]!)
      let d := monomialExpr (row d)
      let A := Dimensionless.vanishingAnalysis (fun i : Fin n ↦ free[i.val]!) dimensions d
      let (_, proof) ← Dimensionless.vanishing A.free dimensions d w (someNames n m)
      let proof := proof.beta #[law.function, ← canonicalCovariance law A h]
      let facts ← values.mapM fun value ↦ do
        specialize proof (canonicalRoles A false) value.getAppArgs
      let types ← values.mapM fun value ↦ mkEq value zero
      let goal ← types.foldrM (init := target) fun type goal ↦ mkArrow type goal
      let some final ← prove? goal (← `(tactic| (intros; simp only [*]; try norm_num)))
        | throwError "the function is 0, and the goal does not follow from this"
      return mkAppN final facts
  let ⟨k, A⟩ ← ownAnalysis law free n m
  let checked ← A.check
  let own ← A.dependenceProof checked (someNames n m) law.function (← canonicalCovariance law A h)
  let function ← withLocalDeclsDND ((Array.range k).map fun i ↦
      ((`x).appendIndexAfter (i + 1), mkConst ``Real)) fun xs ↦ do
    mkLambdaFVars xs (← A.ownFunction law.function xs)
  let products (value : Expr) : MetaM (Array Expr) :=
    (Array.ofFn A.groups).mapM (Dimensionless.valueAt · value.getAppArgs)
  let common ← products values[0]!
  -- Every value is a monomial times the same number.
  let mut facts := #[]
  let mut factors := #[]
  for value in values do
    let first ← asEquation relation
      (← specialize own (canonicalRoles A false) value.getAppArgs)
    let second ← try congruence function (← products value) common catch error =>
      throwError "the values of the function have different dimensionless products: \
        {error.toMessageData}"
    match A.dependent? with
    | none => facts := facts.push (← mkEqTrans first second)
    | some (_, factor, _) =>
        let factor ← Dimensionless.valueAt factor value.getAppArgs
        let (short, same) ← ordinary factor
        factors := factors.push short
        let equation ← mkEqTrans first (← mulLeft factor second)
        let number := mkAppN function common
        let product ← withLocalDeclD `a (mkConst ``Real) fun a ↦ do
          mkLambdaFVars #[a] (← mkAppM ``HMul.hMul #[a, number])
        let last ← mkCongrArg product same
        facts := facts.push (← mkEqTrans equation
          (← mkExpectedTypeHint last (← inferType last).headBeta))
  let type := if relation then mkSort .zero else mkConst ``Real
  let goal ← withLocalDeclD `y type fun y ↦ do
    let equations ← values.mapIdxM fun i value ↦ do
      if relation then mkEq value y else
        mkEq value (← mkAppM ``HMul.hMul #[factors[i]!, y])
    mkForallFVars #[y] (← equations.foldrM (init := target) fun type goal ↦ mkArrow type goal)
  let names := (Array.range values.size).map fun i ↦
    mkIdent ((`hvalue).appendIndexAfter (i + 1))
  let rules ← names.mapM fun name ↦ `(Lean.Parser.Tactic.simpLemma| $name:ident)
  let some final ← prove? goal (← `(tactic| (
      intro _ $names:ident*
      first
        | (simp only [$rules,*]; done)
        | (simp only [$rules,*]; ring1)
        | (simp only [$rules,*]; field_simp; done)
        | (simp only [$rules,*]; field_simp; ring1)
        | (simp only [$rules,*]; norm_num; done)
        | (simp only [$rules,*]; tauto)
        | (simp (discharger := positivity) only [$rules,*, Real.mul_rpow, Real.div_rpow]
           norm_num
           try ring1
           done)
        | (simp only [$rules,*]; cas))))
    | let texts ← factors.mapM fun e ↦ return s!"{← renderTerm e}*y"
      throwError if relation then "the goal does not follow from the values of the relation" else
        s!"the values of the function are {", ".intercalate texts.toList}, and the goal was not \
          proved from this"
  return mkAppN final (#[mkAppN function common] ++ facts)

/-- Whether a statement has the form of a covariance of a function. -/
private def covarianceFunction? (statement : Expr) : MetaM (Option Expr) := do
  let statement := statement.consumeMData
  unless statement.isForall do return none
  forallTelescope statement fun xs body ↦ do
    let some (left, right, _) := sides? body.consumeMData | return none
    let function := left.getAppFn
    let count := left.getAppNumArgs
    unless function.isFVar && !xs.contains function && count > 0 do return none
    let some own := ownApplication? function count xs right | return none
    if own == left then return none
    let numbers ← xs.filterM fun x ↦ return (← inferType x).isConstOf ``Real
    return if numbers.size > count && numbers.size < xs.size then some function else none

/-- The hypotheses about functions in the goal that have the form of a covariance. -/
private def hypotheses (target : Expr) : MetaM (Array Expr) := do
  let mut found := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if let some function ← covarianceFunction? type then
      if function.occurs target then found := found.push decl.toExpr
  return found

/-- The goal predicate of `route`. -/
def isDimensionlessGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  forallTelescope target.consumeMData fun _ body ↦ do
    if let some (left, right) := body.iff? then
      if right.isAppOfArity ``Exists 2 then
        if (← covarianceFunction? left).isSome then return true
    return !(← hypotheses body).isEmpty

/-- The proof of a goal without universal quantifiers. -/
private def prove (target : Expr) : MetaM Expr := do
  if let some (left, right) := target.iff? then
    if let some law ← readCovariance? left then
      let forward ← withLocalDeclD `h left fun h ↦ do
        mkLambdaFVars #[h] (← existsProof law h right)
      let backward ← withLocalDeclD `h right fun h ↦ do
        mkLambdaFVars #[h] (← covarianceFrom law left h)
      return mkAppN (mkConst ``Iff.intro) #[left, right, forward, backward]
  for h in ← hypotheses target do
    if let some law ← readCovariance? (← instantiateMVars (← inferType h)) then
      return ← if target.isAppOfArity ``Exists 2 then existsProof law h target
        else valuesProof law h target
  throwError "no hypothesis says how the function changes with the units, with one monomial in the \
    units for each argument"

/-- The route of bare `cas` for dimensional analysis, registered under `dimensionless`. -/
@[cas_route dimensionless (priority := 1550) (goal := isDimensionlessGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.introNP (← instantiateMVars (← goal.getType)).getNumHeadForalls
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let proof ← try prove target
      catch error => throwError "cas dimensionless route: {error.toMessageData}"
    goal.assign (← mkExpectedTypeHint proof target)
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Analysis.Dimension.Law.equivariant_iff }

end CAS.Command.DimensionlessGoals
