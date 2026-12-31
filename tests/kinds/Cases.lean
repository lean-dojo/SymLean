/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/
import CAS
import CAS.Elaboration.DefEq

/-!
# The frontends inside and outside the module system

`run.sh` elaborates this file twice: as it is written, a file outside the module system, and as
a `module` (with `module` in front and the imports turned into `public import CAS` and
`meta import CAS.Elaboration.DefEq`). Every `#guard_msgs` must hold in both.

A file outside the module system loads the body of every imported definition, among them the
operations of `ℝ`, which Mathlib declares private, and the definitions that Mathlib exports
without their body (`MeasureTheory.integral`, `Complex.exp`, `fderiv`, `nhds`). The goals and
commands below are the ones that ran out of heartbeats or of recursion depth in such a file on
Mathlib v4.36.0 before the frontends compared terms in stages (`CAS.Elaboration.DefEq`), together
with goals that must still be refused, with the same message. `CAS.Irreducible` is not imported.
-/

open Lean Meta CAS.Elaboration

/-! ## What a module can unfold -/

/--
info: sealed: [nhds, MeasureTheory.integral, Complex.exp, fderiv, Real.instMul]
unfolded: [Real.exp, Set.Icc, intervalIntegral, CAS.Verified.Expr.eval]
-/
#guard_msgs in
run_meta do
  let env ← getEnv
  let names := [``nhds, ``MeasureTheory.integral, ``Complex.exp, ``fderiv, ``Real.instMul,
    ``Real.exp, ``Set.Icc, ``intervalIntegral, ``CAS.Verified.Expr.eval]
  logInfo m!"sealed: {names.filter (DefEq.sealed env)}\n\
    unfolded: {names.filter (!DefEq.sealed env ·)}"

/--
info: x * x in the view of a module: Real.instMul.1 x x
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    let product ← mkAppM ``HMul.hMul #[x, x]
    logInfo m!"x * x in the view of a module: {← DefEq.withModuleView <| whnfD product}"

/-! ## Comparisons that fail must fail early -/

/--
info: a product of 201 factors against a variable: false
x * y against y * x: false
exp x against exp (x + 1): false
two integrals with different integrands: false
two local definitions with those integrals as values: false
two sums of 24 terms that differ in the first: false
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
run_meta do
  withLocalDeclD `x (mkConst ``Real) fun x ↦ withLocalDeclD `y (mkConst ``Real) fun y ↦ do
    let mut product := x
    for _ in [1:201] do
      product ← mkAppM ``HMul.hMul #[product, x]
    let xy ← mkAppM ``HMul.hMul #[x, y]
    let yx ← mkAppM ``HMul.hMul #[y, x]
    let exp ← mkAppM ``Real.exp #[x]
    let shifted ← mkAppM ``Real.exp #[← mkAppM ``HAdd.hAdd #[x, ← mkNumeral (mkConst ``Real) 1]]
    let zero ← mkNumeral (mkConst ``Real) 0
    let volume ← mkAppOptM ``MeasureTheory.MeasureSpace.volume #[some (mkConst ``Real), none]
    let integral (body : Expr) : MetaM Expr := do
      mkAppOptM ``intervalIntegral #[none, none, none,
        some (← mkLambdaFVars #[x] body), some zero, some y, some volume]
    let integralXY ← integral xy
    let integralYX ← integral yx
    -- The comparison looks through local definitions, so their values count as well.
    let locals ← withLetDecl `u (mkConst ``Real) integralXY fun u ↦
      withLetDecl `v (mkConst ``Real) integralYX fun v ↦ DefEq.agree u v
    -- With instances unfolded Lean compares each addition twice: 2 ^ 23 comparisons here.
    let mut sumX := x
    let mut sumY := y
    for _ in [1:24] do
      sumX ← mkAppM ``HAdd.hAdd #[sumX, x]
      sumY ← mkAppM ``HAdd.hAdd #[sumY, x]
    logInfo m!"a product of 201 factors against a variable: {← DefEq.agree product x}\n\
      x * y against y * x: {← DefEq.agree xy yx}\n\
      exp x against exp (x + 1): {← DefEq.agree exp shifted}\n\
      two integrals with different integrands: {← DefEq.agree integralXY integralYX}\n\
      two local definitions with those integrals as values: {locals}\n\
      two sums of 24 terms that differ in the first: {← DefEq.agree sumX sumY}"

/-! ## Comparisons that hold by unfolding must still hold -/

/-- A definition of this file, which the comparisons unfold. -/
noncomputable def shiftOne (x : ℝ) : ℝ := x + 1

/--
info: a definition of this file against its body: true
Real.cosh against its body: true
Nat.fib 20 against 6765: true
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    let one ← mkNumeral (mkConst ``Real) 1
    let body ← mkAppM ``HAdd.hAdd #[x, one]
    let cosh ← mkAppM ``Real.cosh #[x]
    let complex ← mkAppM ``Complex.re #[← mkAppM ``Complex.cosh #[← mkAppM ``Complex.ofReal #[x]]]
    let fib ← mkAppM ``Nat.fib #[mkNatLit 20]
    logInfo m!"a definition of this file against its body: \
      {← DefEq.agree (← mkAppM ``shiftOne #[x]) body}\n\
      Real.cosh against its body: {← DefEq.agree cosh complex}\n\
      Nat.fib 20 against 6765: {← DefEq.agree fib (mkNatLit 6765)}"

/-! ## The search for sealed definitions ends on a definition that names itself -/

/-- A definition whose compiled form names itself. -/
partial def spin (n : ℕ) : ℕ := spin (n + 1)

/--
info: the compiled form of spin reaches a sealed definition: false
-/
#guard_msgs in
run_meta do
  logInfo m!"the compiled form of spin reaches a sealed definition: \
    {← DefEq.reachesSealedFrom ((``spin).str "_unsafe_rec")}"

/-! ## The goals that ran out of heartbeats -/

/-- The integral of the README. -/
theorem integral_x_exp : ∫ x in (0 : ℝ)..1, x * Real.exp x = 1 := by
  cas

-- In a module the theorem is private and printed with its private name, hence the substring.
/--
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (info, substring := true) in
#print axioms integral_x_exp

example (a b : ℝ) :
    ∫ (x : ℝ) in a..b, x * Real.exp x = Real.exp b * (b - 1) - Real.exp a * (a - 1) := by
  cas

example (a b : ℝ) (h : ∀ t ∈ Set.uIcc a b, t ≠ 0) :
    (∫ t in a..b, Real.log t / t) = Real.log b ^ 2 / 2 - Real.log a ^ 2 / 2 := by
  cas using h

example (a b : ℝ) (hpositive : ∀ t ∈ Set.uIcc a b, 0 < t) :
    (∫ t in a..b, 1 / t) = Real.log b - Real.log a := by
  cas using hpositive

example (a b : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.exp (a * x) * Real.sin (b * x) =
      (Real.exp a * (a * Real.sin b - b * Real.cos b) + b) / (a ^ 2 + b ^ 2) := by
  cas using h

example : ∫ x in (0 : ℝ)..1, x * Real.cos (Real.pi * x) = -(2 / Real.pi ^ 2) := by
  cas

example : 1 / Real.pi * ∫ x in -Real.pi..Real.pi, x * Real.sin x = 2 := by
  cas

example : ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) * Real.sin x = 4 := by
  cas

example (s : ℝ) (hs : 0 < s) : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * 1 = 1 / s := by
  cas

example (h : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (1 - x) * Real.exp (-x)) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - x) * Real.exp (-x) = 0 := by
  cas using h

example : (∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 2)) = Real.pi / 4 := by
  cas

example (x y : ℝ) : Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  cas

example (x : ℝ) : deriv (fun t : ℝ ↦ Real.sinh (2 * t)) x = 2 * Real.cosh (2 * x) := by
  cas

example (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  cas

example (x : ℝ) (h : Real.cos x ≠ 0) : HasDerivAt (fun x ↦ Real.tan x) (1 / Real.cos x ^ 2) x := by
  cas

example (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 / 101 : ℝ) * t ^ 101) (x ^ 100) x := by
  cas

example : (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)) ≤ 3 / 4 := by
  cega

example : Real.exp 1 ≤ 2.72 := by
  cega

example : 1 / 2 < ∫ x in (-1 : ℝ)..1, |x| := by
  cega

/-! ## Goals that hold by unfolding a definition -/

example (x : ℝ) : shiftOne x - (x + 1) = 0 := by
  cas

example (x : ℝ) : Real.cosh x = (Complex.cosh x).re := by
  cas

example (f : ℝ → ℝ) (x : ℝ) : deriv f x = fderiv ℝ f x 1 := by
  cas

example (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, f x = (∫ x in Set.Ioc a b, f x) - ∫ x in Set.Ioc b a, f x := by
  cas

example : Nat.fib 20 = 6765 := by
  cas

example (x : ℝ) : True := by
  let u : ℝ := shiftOne x
  have : u = x + 1 := by cas_rfl
  trivial

/-- Lebesgue measure under another name. -/
noncomputable def lebesgue : MeasureTheory.Measure ℝ := MeasureTheory.volume

example : ∫ x in (0 : ℝ)..1, x ∂lebesgue = 1 / 2 := by
  cas

/-- A normal form is compared with its source by the elaborator. The kernel, outside the module
system, computes `0 ^ 2 = 0` in `ℝ` and would report no change here. -/
theorem sq_sqrt_of_nonpos (P : ℝ → Prop) (x : ℝ) (hx : x ≤ 0) (h : P (√x ^ 2)) : P 0 := by
  cas_nf using hx at h
  exact h

/-! ## Long sums

A comparison of two sums that fails must not cost more with their length than it did. With
instances unfolded Lean v4.36.0 compares each addition twice, in a module as well, so a
reflexivity check on two sums of 24 terms that differ in the first took all the heartbeats. -/

example (x : ℝ) :
    x ^ 1 + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11 +
    x ^ 12 + x ^ 13 + x ^ 14 + x ^ 15 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19 + x ^ 20 + x ^ 21 +
    x ^ 22 + x ^ 23 + x ^ 24 =
      x ^ 24 + x ^ 23 + x ^ 22 + x ^ 21 + x ^ 20 + x ^ 19 + x ^ 18 + x ^ 17 + x ^ 16 + x ^ 15 +
      x ^ 14 + x ^ 13 + x ^ 12 + x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 +
      x ^ 3 + x ^ 2 + x ^ 1 := by
  cas

/--
error: cas could not prove this arithmetic relation.
-/
#guard_msgs (error, substring := true) in
example (x : ℝ) :
    x ^ 1 + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11 +
    x ^ 12 + x ^ 13 + x ^ 14 + x ^ 15 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19 + x ^ 20 + x ^ 21 +
    x ^ 22 + x ^ 23 + x ^ 24 =
      x ^ 24 + x ^ 23 + x ^ 22 + x ^ 21 + x ^ 20 + x ^ 19 + x ^ 18 + x ^ 17 + x ^ 16 + x ^ 15 +
      x ^ 14 + x ^ 13 + x ^ 12 + x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 +
      x ^ 3 + x ^ 2 + x ^ 1 + 1 := by
  cas

example (x : ℝ) (P : ℝ → Prop)
    (h : P (x ^ 1 + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 +
    x ^ 11 + x ^ 12 + x ^ 13 + x ^ 14 + x ^ 15 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19 + x ^ 20 +
    x ^ 21 + x ^ 22 + x ^ 23 + x ^ 24 + x ^ 25 + x ^ 26 + x ^ 27 + x ^ 28 + x ^ 29 + x ^ 30 +
    x ^ 31 + x ^ 32 + x ^ 33 + x ^ 34 + x ^ 35 + x ^ 36 + x ^ 37 + x ^ 38 + x ^ 39 + x ^ 40)) :
    P (x ^ 40 + x ^ 39 + x ^ 38 + x ^ 37 + x ^ 36 + x ^ 35 + x ^ 34 + x ^ 33 + x ^ 32 + x ^ 31 +
    x ^ 30 + x ^ 29 + x ^ 28 + x ^ 27 + x ^ 26 + x ^ 25 + x ^ 24 + x ^ 23 + x ^ 22 + x ^ 21 +
    x ^ 20 + x ^ 19 + x ^ 18 + x ^ 17 + x ^ 16 + x ^ 15 + x ^ 14 + x ^ 13 + x ^ 12 + x ^ 11 +
    x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x ^ 1) := by
  cas_nf at h ⊢
  exact h

/-! ## Goals that must be refused, with their message -/

/--
error: cas could not prove this arithmetic relation.
-/
#guard_msgs (error, substring := true) in
example (x y : ℝ) : x * y = y * x + 1 := by
  cas

/--
error: cas could not prove this arithmetic relation.
-/
#guard_msgs (error, substring := true) in
example (x : ℝ) : Real.exp x = Real.exp (x + 1) := by
  cas

/--
error: cas found a checked antiderivative, but it does not match the stated primitive or integral
-/
#guard_msgs (error, substring := true) in
example : ∫ x in (0 : ℝ)..1, x * Real.exp x = 2 := by
  cas

/--
error: cas proves interval integrals with Mathlib's default Lebesgue measure on ℝ only
-/
#guard_msgs (error, substring := true) in
example : ∫ x in (0 : ℝ)..1, x ∂(MeasureTheory.Measure.dirac 0) = 0 := by
  cas

/-! ## Recurrences

The route that reads a recurrence and its initial values from the hypotheses prints them and
elaborates the theorem of `rsolve` again, which must work in both kinds of file. -/

example (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    (n : ℕ) : a n = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 := by
  cas

example (u : ℕ → ℝ) (h : ∀ k, u (k + 1) = u k + k) (h₀ : u 0 = 1) :
    ∀ m, u m = m ^ 2 / 2 - m / 2 + 1 := by
  cas

/-! ## Stability

The route of `stable` searches in compiled code and evaluates its certificate in the kernel, for an
equation and for a matrix. -/

example (K : ℝ) : (∀ s : ℂ, s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0 → s.re < 0) ↔ 0 < K ∧ K < 6 := by
  cas

example (k b : ℝ) (hk : 0 < k) (hb : k < b) :
    ∀ μ ∈ spectrum ℂ (!![0, 1; -k, -b].map ((↑) : ℝ → ℂ)), μ.re < 0 := by
  cas

/-! ## Elimination

The route of `eliminate` searches in compiled code and evaluates its certificate in the kernel. -/

example (t x y : ℝ) (hx : x = 3 * t / (1 + t ^ 2)) (hy : y = 3 * t ^ 2 / (1 + t ^ 2)) :
    x ^ 2 + y ^ 2 = 3 * y := by
  cas

open MvPolynomial in
example (P : MvPolynomial (Fin 2) ℚ) :
    (∀ t : ℝ, aeval ![t ^ 2, t ^ 3] P = 0) ↔ P ∈ Ideal.span {X 0 ^ 3 - X 1 ^ 2} := by
  cas

/-! ## Expectations

The route of `expectation` finds the moments of a law by unification with registered theorems. -/

open MeasureTheory ProbabilityTheory in
example (m : ℝ) (v : NNReal) : Var[id; gaussianReal m v] = v := by
  cas

open MeasureTheory ProbabilityTheory in
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (expMeasure r) P) (h : IndepFun X Y P) :
    ∫ ω, X ω ^ 2 * Y ω ∂P = 1 / r := by
  cas

/-! ## Probabilities and quantiles

The routes of `probability` and `quantile` read the tails of a law from registered theorems. -/

open MeasureTheory ProbabilityTheory in
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : P.real {ω | X ω > 6} < 1 / 10 ^ 9 := by
  cas

open MeasureTheory ProbabilityTheory in
example (r : ℝ) (hr : 0 < r) :
    IsLeast {y | 1 / 2 ≤ (expMeasure r).real (Set.Iic y)} (Real.log 2 / r) := by
  cas

/-! ## Minima of quadratic functions

The routes `extremum` and `quadratic` complete squares and prove identities by `ring1`. -/

example (x y s : ℝ) (h : x + y = s) :
    s ^ 2 / 2 ≤ x ^ 2 + y ^ 2 ∧ (x ^ 2 + y ^ 2 = s ^ 2 / 2 ↔ x = s / 2 ∧ y = s / 2) := by
  cas

example (a b c : ℝ) : a * b + b * c + a * c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by cas

/-! ## Dimensional analysis

The route `dimensionless` evaluates a certificate of rational matrices. -/

example (t : ℝ → ℝ → ℝ)
    (h : ∀ L T : ℝ, 0 < L → 0 < T → ∀ ℓ g : ℝ, 0 < ℓ → 0 < g →
      t (L * ℓ) (L / T ^ 2 * g) = T * t ℓ g) :
    ∃ c : ℝ, ∀ ℓ g : ℝ, 0 < ℓ → 0 < g → t ℓ g = c * √(ℓ / g) := by
  cas

/-! ## Commands -/

/--
Output (scalar ℝ; definite integral): 1
-/
#guard_msgs (info, substring := true) in
#cas [integrate x in [0, 1]] (x * exp x)

/--
Output (scalar ℝ; definite integral): 1/2*pi
-/
#guard_msgs (info, substring := true) in
#cas [integrate x in [0, π]] (sin x ^ 2)

/--
Output (scalar ℝ; definite integral): 1
-/
#guard_msgs (info, substring := true) in
#cas [integrate x in [0, ∞]] (exp (-x))

/--
Output (scalar ℝ; definite integral): 1/4*pi
-/
#guard_msgs (info, substring := true) in
#cas [integrate x in [0, 1]] (1 / (1 + x ^ 2))

/-! ## Linear and nonlinear systems with an error bound -/

/--
Output (certified solution): x = ![0.1229524305, 0.8261190053] ± 10^-10
-/
#guard_msgs (substring := true) in
#cas (digits := 10) [linearSolve] (!![sqrt 2, 1; 1, pi], ![1, exp 1])

/--
Output (certified simple root): x = 0.6948196907, y = 0.7681691567, each ± 10^-10
-/
#guard_msgs (substring := true) in
#cas [findRoot x in [0, 1], y in [0, 1]] (cos x = y ∧ sin y = x)

/-! ## Definite sums

The route of `definiteSum` searches in compiled code and evaluates its certificates in the kernel.
The values are natural numbers, with a sum over an antidiagonal, and real numbers, with a parameter
and a condition on it. -/

example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 = (2 * n).choose n := by
  cas

example (m n r : ℕ) :
    (m + n).choose r = ∑ p ∈ Finset.antidiagonal r, m.choose p.1 * n.choose p.2 := by
  cas

example (n : ℕ) (x : ℝ) (hx : x ≠ 1) :
    ∑ k ∈ Finset.range n, x ^ k = (x ^ n - 1) / (x - 1) := by
  cas

/--
cas definiteSum route: the hypotheses do not give
-/
#guard_msgs (error, substring := true) in
example (n : ℕ) (x : ℝ) : ∑ k ∈ Finset.range n, x ^ k = (x ^ n - 1) / (x - 1) := by
  cas

/-- Output (closed form): choose(2*n, n) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k ^ 2)

/-! ## Digits of series

The route of `series` searches in compiled code and evaluates its certificates in the kernel, also
for the refutation of a false bound. -/

example : |∑' k : ℕ, (1 : ℝ) / (k + 1) ^ 3 - 1.2020569| < 1e-7 := by
  cas

example : HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 / 3 ^ k) (3 / 2) := by
  cas

/--
this goal is false: cas proved
-/
#guard_msgs (error, substring := true) in
example : ∑' k : ℕ, (1 : ℝ) / k.factorial < 2.7 := by
  cas

/-- Output (first 10 significant digits, truncated): 1.202056903 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/k^3)

/-! ## Generating functions

The route of `generatingFunction` finds the function in compiled code and proves it by the
recurrence of the sequence, also for a sequence with a recurrence among the hypotheses. -/

example (r : ℝ) (h : |r| < 1) : ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 2 := by
  cas

example (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₀ : a 0 = 0) (h₁ : a 1 = 1) :
    ∑' n, a n / 2 ^ n = 2 := by
  cas

/-- Output (generating function): 1/sqrt(1 - 4*x) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [generatingFunction x n] (binomial (2*n) n)

/-- Output (sequence): 2 - 2/2^n -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (z/((z-1)*(z-1/2)))

/-! ## Quadratic functions under linear inequalities

The commands keep the signs that they proved for a problem, and the route `extremum` solves the
problem of the goal again. -/

/-- Output (exact minimum): min = 5/9 at x = 2/3, y = 1/3 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y, x + y ≥ 1, x ≥ 2/3] (x^2 + y^2)

/-- Output (exact minimum): min = (2*a - l)*l/2 at x = a - l if l ≤ a; min = a^2/2 at x = 0 if a < l -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x, x ≥ 0] ((x - a)^2/2 + l*x)

example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    x ^ 2 + y ^ 2 ≤ 1 ∧ (x ^ 2 + y ^ 2 = 1 ↔ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) := by
  cas

/--
this goal is false: cas proved
-/
#guard_msgs (error, substring := true) in
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : x * y ≤ 1 / 5 := by
  cas

/-! ## Fourier series

The solver computes the coefficients with a natural number in the context, and the routes
`fourierSeries` and `integral` solve the problem of the goal again. -/

/-- Output (Fourier series): pi^2/3 + ∑ (n ≥ 1) 4*(-1)^n/n^2*cos(n*x) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] x^2

/-- Value at x = -pi, 0, pi: 0 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (if x < 0 then -1 else 1)

/-- fourierCosSeries: the interval needs 0 < -1: the formula needs 0 < -1, which is false here -/
#guard_msgs (error, substring := true) in
#cas [fourierCosSeries x n in [0, -1]] x

example (x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ Real.pi / 2 + ∑ n ∈ Finset.Icc 1 N,
      2 * ((-1 : ℝ) ^ n - 1) / (n ^ 2 * Real.pi) * Real.cos (n * x)) Filter.atTop (nhds x) := by
  cas

example (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, |x - 1| * Real.cos (n * x) =
      ((-1) ^ n + 1 - 2 * Real.cos n) / n ^ 2 := by
  cas

/-! ## Markov chains

The solver proves the signs of the entries and of the denominators, and decides the patterns of the
powers. The route `markovChain` solves the chain of the goal again. -/

/-- Output (stationary distribution): ![b/(a + b), a/(a + b)] -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary] !![1 - a, a; b, 1 - b]

/-- Output (stationary distribution): ![b/(a + b), a/(a + b)] -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary] !![-a, a; b, -b]

/-- Output (expected number of steps, for each first state): ![10, 8, 6, 0] -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [hittingTime {3}] !![1/2, 1/2, 0, 0; 0, 1/2, 1/2, 0; 1/2, 0, 0, 1/2; 0, 0, 0, 1]

/-- hittingProbability: the entry -(1/2) in the row 0 is negative, and it should be a probability -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [hittingProbability {1}] !![3/2, -1/2; 1, 0]

open Matrix in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (q : Fin 2 → ℝ) (h : q ᵥ* !![-a, a; b, -b] = 0)
    (sum : ∑ i, q i = 1) : q = ![b / (a + b), a / (a + b)] := by
  cas

open MeasureTheory CAS.Probability.Markov in
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 3}
    (h : IsMarkovChain !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1) : μ.real {ω | ∃ n, X n ω = 2} = 1 / 2 := by
  cas

open MeasureTheory CAS.Probability.Markov Filter Topology in
/-- The states are the coordinates of a path, and only one of the hypotheses is about the first. -/
example {μ : Measure (ℕ → Fin 3)} [IsProbabilityMeasure μ] {f : Fin 3 → ℝ} (_ : ∀ i, f i = 0)
    (h : IsMarkovChain !![1 / 2, 1 / 6, 1 / 3; 0, 1, 0; 0, 0, 1] (fun n x ↦ x n) μ)
    (h0 : ∀ᵐ x ∂μ, x 0 = 0) : Tendsto (fun n ↦ μ.real {x | x n = 1}) atTop (𝓝 (1 / 3)) ∧
      μ.real {x | ∃ n, x n = 1} = 1 / 3 := by
  constructor <;> cas

/-! ## Equilibria and fixed points

The search splits products and quadratic equations with parameters, and the Routh table of the
characteristic polynomial decides the stability of each point. The route `equilibria` proves the
statements about one point, and `parameterSystem` the solutions of the system. -/

/--
Output (equilibria): -sqrt(m) if 0 ≤ m; sqrt(m) if 0 ≤ m
Stability of -sqrt(m) for 0 < m: unstable
Stability of sqrt(m) for 0 < m: stable
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x] (x' = m - x^2)

/--
Output (equilibrium): (a, b/a)
Stability of (a, b/a): stable when b < a^2 + 1, unstable when a^2 + 1 < b
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x y, 0 < a, 0 < b] (x' = a - (b + 1)*x + x^2*y ∧ y' = b*x - x^2*y)

/-- Stability of 1: stable when 0 < r ∧ r < 2, unstable when 2 < r ∨ r < 0 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fixedPoints x, x = 1] (x' = x*exp (r*(1 - x)))

/-- equilibria: there is no equation for y' -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [equilibria x y] (x' = y)

/-- fixedPoints: the point does not solve the system: 1/2 is not 1 for the given assumptions -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fixedPoints x, x = 1] (x' = x/2)

open CAS.Dynamics in
example (d : ℝ) (hd : 0 < d) :
    StableEquilibrium (fun v : Fin 2 → ℝ ↦ ![v 1, -Real.sin (v 0) - d * v 1]) ![0, 0] ∧
      ¬ StableEquilibrium (fun v : Fin 2 → ℝ ↦ ![v 1, -Real.sin (v 0) - d * v 1])
        ![Real.pi, 0] := by
  constructor <;> cas

example (r x : ℝ) (hr : 0 < r) : r * x * (1 - x) = x ↔ x = 1 - 1 / r ∨ x = 0 := by
  cas

/-! ## A parameter with the name `h`

The assumptions about the parameters are local hypotheses, whose names are different from every name
in the input. -/

/-- Output (equilibrium): h -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x, 0 < h] (x' = h - x)

/-- Output (stationary distribution): ![1/(2*h + 1), 2*h/(2*h + 1)] -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary, 0 < h, h < 1] !![1 - h, h; 1/2, 1/2]

/-- Conditions: 0 < h -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y, x + y = h, 0 < h] h*x^2 + y^2 - x

/-! ## One case for each further mode of the same kinds

The same questions as in the reference of the modes. -/

/-- Output (equivalent to Re s < 0 for every root): 0 < K ∧ K < 6 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (s^3 + 2*s^2 + 3*s + K = 0)

/-- Output (equivalent to |z| < 1 for every root): b < 1 ∧ a < b + 1 ∧ 0 < a + b + 1 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [schurStable z] (z^2 + a*z + b = 0)

/-- Output (Z-transform): z*r/(z - r)^2 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [zTransform n z] (n * r^n)

/-- Output (coefficient): 3*3^n - 2*2^n -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/((1-2*x)*(1-3*x)))

/-- Output (generators of all polynomial relations): x^3 - y^2 = 0 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [eliminate t] (x = t^2 ∧ y = t^3)

/-- Output (polynomial in the given functions): x^2 + y^2 = a^2 - 2*b -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [express a = x + y, b = x*y] (x^2 + y^2)

/-- Output (Gröbner basis of the same ideal (checked)): 2*x + y^3 - 5*y, y^4 - 5*y^2 + 4 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [groebner x, y] [x^2 + y^2 - 5, x*y - 2]

/-- Output (not in the ideal (checked)): the remainder modulo the Gröbner basis x^2, y is x -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [member x, y] x [x^2, y]

/-- Output (expectation): m^4 + 6*v*m^2 + 3*v^2 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v] X^4

/-- Output (variance): n*p*(1 - p) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [variance X ~ Binomial n p] X

/-- Output (covariance): 1/12 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [covariance X ~ Uniform 0 1] (X, X^2)

/-- Digits: 0.02844396682 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [probability N ~ Binomial 100 (1/2)] N ≥ 60

/-- Output (quantile): 1/2 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile X ~ Beta 2 2] 1/2

/-- Output (quantile): 0.3857275681 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile X ~ Beta 2 3] 1/2

/-- Output (least squares): a = 7/6, b = 3/2 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)

/-- Output (least squares): x = ![(p + 2*q - 5*x 1)/5, x 1] -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 1; 2, 2], ![p, q])

/-- Output (exact maximum): max = 34 at x = 6, y = 4 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [maximize x y, x + 2*y ≤ 14, 3*x - y ≥ 0, x - y ≤ 2, x ≥ 0, y ≥ 0] (3*x + 4*y)

/-- Output (sine series): ∑ (n ≥ 2) 2*n*((-1)^n + 1)/((n - 1)*(n + 1)*pi)*sin(n*x) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [0, pi]] cos x

/-- Output (up to a constant): t = c*sqrt(ℓ/g) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dimensionless ℓ : L, g : L/T^2, m : M] (t : T)

/-! ## Proofs with a metavariable -/

/-- info: false -/
#guard_msgs in
run_meta do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  logInfo m!"{(← CAS.Command.Stability.prove? (← mkEq n n) (← `(tactic| rfl))).isSome}"
