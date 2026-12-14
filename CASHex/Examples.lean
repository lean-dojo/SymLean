/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CASHex.Algebra
public import CASHex.Factor
public import CASHex.LinearAlgebra
public import CASHex.NumberTheory

/-!
# Examples of the optional Hex routes

Tests of the routes that call Hex: bare `cas` on irreducibility over `ℤ` and `ZMod p`, on
determinants and on primality, with its budget `cas.hexHeartbeats`; `#cas [factor]`, `[apart]`,
`[integrate]`, `[product]` and `[rsolve]` over Hex's factorization over `ℚ`; `#cas [eigenvalues]`
and `[eigenvectors]`, whose theorems state irreducibility for each factor that Hex certifies; the
calls `primeQ n`, `moebiusMu n` and `eulerPhi n` and the commands `#cas [factorInteger]` and
`[det]`, which check Hex's certificates; and `#cas [dsolve]` and `[inverseLaplace]`, whose root
splitter takes Hex's factors.

## References

* The Lean FRO and the Hex contributors, *hex: Verified computational algebra in Lean 4*,
  release v0.14.0, 2026, <https://github.com/leanprover/hex/tree/v0.14.0>.
  The certificates checked here are Hex's; the routes that call it are in `CASHex.Algebra`,
  `CASHex.Factor`, `CASHex.LinearAlgebra` and `CASHex.NumberTheory`.
-/

@[expose] public section

namespace CASHex.Examples

open Polynomial

set_option linter.hashCommand false

/-- Over `ℤ`, by an Eisenstein certificate after the substitution `X ↦ X + 1`. -/
theorem irreducible_X_pow_four_add_one : Irreducible (X ^ 4 + 1 : ℤ[X]) := by
  cas

/-- Over `ZMod 2`, by a Rabin certificate: the AES modulus. -/
theorem irreducible_aes : Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  cas

-- Outside Hex's certificate languages, and `irreducibility!` needs `import all`: refused here.
example : True := by
  fail_if_success
    have : Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : ℤ[X]) := by cas
  trivial

-- `cas?` reaches the Hex route, reports it and suggests bare `cas`.
/--
info: Try this:
  [apply] cas

Lean checked the suggested replacement against the original goal. Selected route: CAS route: hex, Hex irreducibility certificate, checked by the kernel.
-/
#guard_msgs in
example : Irreducible (X ^ 2 + 2 : (ZMod 5)[X]) := by
  cas?

/-- A determinant over `ℤ`, by Hex's fraction-free elimination. -/
theorem det_four : Matrix.det !![(3 : ℤ), 1, -4, 4; 3, 3, 2, -5; -2, 4, -3, 5; -2, 0, -3, 0] =
    650 := by
  cas

-- A proof through Hex depends on the standard three axioms only.
/-- info: 'CASHex.Examples.irreducible_aes' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms irreducible_aes

-- A reducible polynomial is refused, with an ordinary failure.
example : True := by
  fail_if_success
    have : Irreducible (X ^ 4 - 1 : ℤ[X]) := by cas
  trivial

/-- A determinant over `ℚ`, with the equation written the other way round. -/
theorem det_rational : (5 / 4 : ℚ) = Matrix.det !![(1 / 2 : ℚ), 1; -1 / 4, 2] := by
  cas

-- With `cas.hexHeartbeats` at `0` the Hex route is off, and no other route proves this.
example : True := by
  fail_if_success
    have : Irreducible (X ^ 4 + 1 : ℤ[X]) := by
      set_option cas.hexHeartbeats 0 in cas
  trivial

-- When Hex runs out of budget the failure is ordinary, so `first` goes on.
set_option linter.unusedTactic false in
example : Irreducible (X ^ 4 + 1 : ℤ[X]) := by
  first
    | set_option cas.hexHeartbeats 1 in cas
    | cas

-- Hex factors what the core leaves whole, and certifies each factor irreducible over `ℚ`.
/-- Output (scalar ℝ, factors irreducible over ℚ): (x^2 - 2*x + 2)*(x^2 + 2*x + 2) -/
#guard_msgs (info, substring := true) in
#cas [factor] (x ^ 4 + 4)

-- A repeated factor, and a content that is not a unit of `ℤ`.
/-- Output (scalar ℝ, factors irreducible over ℚ): 1/2*((x - 1)^2*x) -/
#guard_msgs (info, substring := true) in
#cas [factor] (x ^ 3 / 2 - x ^ 2 + x / 2)

-- `apart` over Hex's factors; without Hex it splits only the factors written in the input.
/-- Output (partial fractions): -(x - 2)/(8*(x^2 - 2*x + 2)) + (x + 2)/(8*(x^2 + 2*x + 2)) -/
#guard_msgs (info, substring := true) in
#cas [apart] (1/(x^4 + 4))

-- A denominator that is not monic.
/-- Output (partial fractions): 7/(2*x + 1) - 2/(x + 1) -/
#guard_msgs (info, substring := true) in
#cas [apart] ((3*x + 5)/(2*x^2 + 3*x + 1))

-- Rational integration with a denominator of degree 3, which the core refuses.
set_option linter.style.longLine false in
/-- Output (scalar ℝ; antiderivative): -1/6*log(x^2 + x + 1) - atan((2*x + 1)/sqrt(3))/sqrt(3) + 1/3*log(x - 1) -/
#guard_msgs (info, substring := true) in
#cas [integrate x] (1/(x^3 - 1))

-- Rational eigenvalues: the report is the core's factorization, as without Hex.
/-- Output (eigenvalues with multiplicity): [1, 100000007, 100000009] -/
#guard_msgs (info, substring := true) in
#cas [eigenvalues] !![100000007, 0, 0; 0, 100000009, 0; 0, 0, 1]

-- An irreducible cubic: the theorem adds Hex's irreducibility certificate.
/-- Irreducible (X ^ 3 - 2) ∧ -/
#guard_msgs (info, substring := true) in
#cas [eigenvalues] !![0, 0, 2; 1, 0, 0; 0, 1, 0]

-- Eigenvectors over an irreducible quadratic with real roots, pinned whole.
set_option linter.style.longLine false in
/--
info: #cas [eigenvectors]
Domain: ℚ^(2×2)
Input (matrix): !![1, 1; 1, 0]
Output (eigenvalue ↦ basis of its eigenspace): [α ↦ [![α, 1]]] for each α ∈ ℝ with α^2 - α - 1 = 0

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Characteristic polynomial factored over ℚ, eigenspaces
        Proposition: ((map (algebraMap ℚ ℝ) (X ^ 2 - X - 1)).Splits ∧
            ∀ (α : ℝ),
              (aeval α) (X ^ 2 - X - 1) = 0 →
                (∀ (i : Fin 1), (!![1, 1; 1, 0] - α • 1).mulVec (![![α, 1]] i) = 0) ∧
                  LinearIndependent ℝ ![![α, 1]] ∧
                    ∀ (x : Fin 2 → ℝ), (!![1, 1; 1, 0] - α • 1).mulVec x = 0 → ∃ c, x = ∑ i, c i • ![![α, 1]] i) ∧
          Irreducible (X ^ 2 - X - 1) ∧ !![1, 1; 1, 0].charpoly = X ^ 2 - X - 1
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
      [CAS.explanation.plannerStep] backend of eigenvectors: selected
-/
#guard_msgs (whitespace := lax) in
#cas [eigenvectors] !![1, 1; 1, 0]

-- Hex certifies the primitive integer scaling of a polynomial with rational coefficients.
/-- Irreducible (2 * X ^ 2 - X - 2) ∧ -/
#guard_msgs (info, substring := true) in
#cas [eigenvectors] !![1/2, 1; 1, 0]

-- A factor outside Hex's certificate languages: no `Irreducible` conjunct, and the report lists it.
set_option linter.style.longLine false in
/--
info: #cas [eigenvectors]
Domain: ℚ^(4×4)
Input (matrix): !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0]
Output (eigenvalue ↦ basis of its eigenspace): [α ↦ [![α^3 - 10*α, α^2 - 10, α, 1]]] for each α ∈ ℝ with α^4 - 10*α^2 + 1 = 0
Factors without an irreducibility proof: X^4 - 10*X^2 + 1

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Characteristic polynomial factored over ℚ, eigenspaces
        Proposition: ((map (algebraMap ℚ ℝ) (X ^ 4 - 10 * X ^ 2 + 1)).Splits ∧
            ∀ (α : ℝ),
              (aeval α) (X ^ 4 - 10 * X ^ 2 + 1) = 0 →
                (∀ (i : Fin 1),
                    (!![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0] - α • 1).mulVec
                        (![![α ^ 3 - 10 * α, α ^ 2 - 10, α, 1]] i) =
                      0) ∧
                  LinearIndependent ℝ ![![α ^ 3 - 10 * α, α ^ 2 - 10, α, 1]] ∧
                    ∀ (x : Fin 4 → ℝ),
                      (!![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0] - α • 1).mulVec x = 0 →
                        ∃ c, x = ∑ i, c i • ![![α ^ 3 - 10 * α, α ^ 2 - 10, α, 1]] i) ∧
          !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0].charpoly = X ^ 4 - 10 * X ^ 2 + 1
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
      [CAS.explanation.plannerStep] backend of eigenvectors: selected
-/
#guard_msgs (whitespace := lax) in
#cas [eigenvectors] !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0]

-- The eigenvalues report lists it the same way.
set_option linter.style.longLine false in
/--
info: #cas [eigenvalues]
Domain: ℚ^(4×4)
Input (matrix): !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0]
Output (eigenvalues with multiplicity): [r₁, r₂, r₃, r₄]; r₁ ∈ (-3.14626438, -3.14626436), r₂ ∈ (-0.31783726, -0.31783724), r₃ ∈ (0.31783724, 0.31783726), r₄ ∈ (3.14626436, 3.14626438)
Factors without an irreducibility proof: X^4 - 10*X^2 + 1

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] The spectrum with algebraic multiplicities
        Proposition: let r₁ := CAS.AlgRoot.real [1, 0, -10, 0, 1] (-3.14626438) (-3.14626436);
        let r₂ := CAS.AlgRoot.real [1, 0, -10, 0, 1] (-0.31783726) (-0.31783724);
        let r₃ := CAS.AlgRoot.real [1, 0, -10, 0, 1] 0.31783724 0.31783726;
        let r₄ := CAS.AlgRoot.real [1, 0, -10, 0, 1] 3.14626436 3.14626438;
        (r₁ ∈ Set.Ioo (-3.14626438) (-3.14626436) ∧ r₁ ^ 4 - 10 * r₁ ^ 2 + 1 = 0) ∧
          (r₂ ∈ Set.Ioo (-0.31783726) (-0.31783724) ∧ r₂ ^ 4 - 10 * r₂ ^ 2 + 1 = 0) ∧
            (r₃ ∈ Set.Ioo 0.31783724 0.31783726 ∧ r₃ ^ 4 - 10 * r₃ ^ 2 + 1 = 0) ∧
              (r₄ ∈ Set.Ioo 3.14626436 3.14626438 ∧ r₄ ^ 4 - 10 * r₄ ^ 2 + 1 = 0) ∧
                spectrum ℝ !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0] = {r₁, r₂, r₃, r₄} ∧
                  !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0].charpoly.roots = {r₁, r₂, r₃, r₄}
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
      [CAS.explanation.plannerStep] backend of eigenvalues: selected
-/
#guard_msgs (whitespace := lax) in
#cas [eigenvalues] !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 10; 0, 0, 1, 0]

-- Complex roots: the eigenvectors are stated over `ℂ`.
set_option linter.style.longLine false in
/-- Output (eigenvalue ↦ basis of its eigenspace): [α ↦ [![α, 1]]] for each α ∈ ℂ with α^2 + 1 = 0 -/
#guard_msgs (info, substring := true) in
#cas [eigenvectors] !![0, -1; 1, 0]

-- A rational eigenvalue and the two roots of the irreducible quadratic `X ^ 2 - X - 1`.
set_option linter.style.longLine false in
/-- Output (eigenvalue ↦ basis of its eigenspace): [2 ↦ [![1, 0, 0]], α ↦ [![0, α, 1]]] for each α ∈ ℝ with α^2 - α - 1 = 0 -/
#guard_msgs (info, substring := true) in
#cas [eigenvectors] !![2, 0, 0; 0, 1, 1; 0, 1, 0]

-- `product` over Hex's factors of `1 - 1/k^2`.
/-- Output (closed form): (n + 1)/(2*n) for n ≥ 1 -/
#guard_msgs (info, substring := true) in
#cas [product k 2 n] (1 - 1/k^2)

-- A factor that needs Gamma functions is refused.
set_option linter.style.longLine false in
/--
error: product: the factor is not a constant times powers of linear factors k + s with integer s; its product needs Gamma functions or Pochhammer symbols
-/
#guard_msgs (error, drop info) in
#cas [product k 1 n] (k^2 + 1)

-- `rsolve` over Hex's factors `r ^ 2 - 3` and `r ^ 2 - 2`, so the roots are exact.
set_option linter.style.longLine false in
/-- Output (general solution): a n = c₁*sqrt(3)^n + c₂*(-sqrt(3))^n + c₃*sqrt(2)^n + c₄*(-sqrt(2))^n -/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 4) = 5 * a (n + 2) - 6 * a n)

/-- Primality in bare `cas`, by Hex's Pocklington certificate replayed in the kernel. -/
theorem mersenne_61_prime : Nat.Prime (2 ^ 61 - 1) := by
  cas

/-! ## Commands that call Hex -/

-- `primeQ` of a prime, pinned whole.
/--
info: #cas (primeQ 2305843009213693951)
Domain: ℕ
Input (natural numbers): 2305843009213693951
Output (primality (Hex primality certificate)): True

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] primality (Hex primality certificate)
        Proposition: Nat.Prime 2305843009213693951
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas (primeQ 2305843009213693951)

-- A composite, with its factors as the evidence.
/--
info: #cas (primeQ 1000001)
Domain: ℕ
Input (natural numbers): 1000001
Output (primality (1000001 = 101*9901)): False

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas (primeQ 1000001)

-- A factorization, pinned whole: each factor is proved prime.
/--
info: #cas [factorInteger]
Domain: ℕ
Input (natural numbers): 600851475143
Output (prime factorization): 71*839*1471*6857  [(71, 1), (839, 1), (1471, 1), (6857, 1)]

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] prime factorization
        Proposition: Nat.primeFactorsList 600851475143 = [71, 839, 1471, 6857]
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [factorInteger] 600851475143

-- Two ten-digit primes, past the table of trial divisors: the budgeted splitting finds them.
/--
info: #cas [factorInteger]
Domain: ℕ
Input (natural numbers): 1000000016000000063
Output (prime factorization): 1000000007*1000000009  [(1000000007, 1), (1000000009, 1)]

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [factorInteger] 1000000016000000063

-- `μ` of a product of three distinct primes.
/--
info: #cas (moebiusMu 30)
Domain: ℕ
Input (natural numbers): 30
Output (Möbius function): -1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas (moebiusMu 30)

-- `μ` is `0` when a square divides the number.
/--
info: #cas (moebiusMu 360)
Domain: ℕ
Input (natural numbers): 360
Output (Möbius function): 0

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas (moebiusMu 360)

-- `φ` of a prime, pinned whole.
/--
info: #cas (eulerPhi 1000003)
Domain: ℕ
Input (natural numbers): 1000003
Output (eulerPhi): 1000002

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] eulerPhi
        Proposition: Nat.totient 1000003 = 1000002
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas (eulerPhi 1000003)

-- `φ` of a composite, from its factorization.
/--
info: #cas (eulerPhi 600851475143)
Domain: ℕ
Input (natural numbers): 600851475143
Output (eulerPhi): 591194251200

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas (eulerPhi 600851475143)

-- `factorInteger` needs a number at least `2`.
/--
error: factorInteger: expected a natural number at least 2
-/
#guard_msgs (error, drop info) in
#cas [factorInteger] 1

-- `[det]` by Hex's Bareiss certificate, pinned whole.
/--
info: #cas [det]
Domain: ℚ^(3×3)
Input (matrix): !![1, 2, 3; 4, 5, 6; 7, 8, 10]
Output (determinant (Hex's Bareiss certificate)): -3

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Determinant
        Proposition: !![1, 2, 3; 4, 5, 6; 7, 8, 10].det = -3
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [det] !![1, 2, 3; 4, 5, 6; 7, 8, 10]

-- Rational entries.
/--
info: #cas [det]
Domain: ℚ^(2×2)
Input (matrix): !![1/2, 1; 3, 4]
Output (determinant (Hex's Bareiss certificate)): -1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [det] !![1/2, 1; 3, 4]

/-! `#cas [dsolve y x]` with Hex's factor provider. The root splitter asks it for the square-free
part `r ^ 4 + 5 r ^ 2 + 6` of degree four, and the factors `r ^ 2 + 2` and `r ^ 2 + 3` it returns
give the exact roots `±√2 i` and `±√3 i`, which the core names by enclosures (see
`CAS/Examples/DSolveRoot.lean`). The characteristic polynomial of the second equation splits into
the rational root `1` and a quadratic without the provider, so its answer is the one of
`CAS/Examples/DSolveOrder.lean`. -/

/--
info: #cas [dsolve y x]
Domain: x ∈ ℝ
Input (linear equation of order 4 with constant coefficients): (y'''' + 5*y'' + 6*y = 0)
Output (order 4, characteristic roots: ±√
-/
#guard_msgs (info, substring := true) in
#cas [dsolve y x] (y'''' + 5*y'' + 6*y = 0)

/--
info: #cas [dsolve y x]
Domain: x ∈ ℝ
Input (linear equation of order 3 with constant coefficients): (y''' - (1234566/1234567) * y'' +
(1234566/1234567) * y' - y = 0)
Output (order 3, characteristic roots: 1, -1/2469134 ± 1/2469134√6096622709955 i)
-/
#guard_msgs (info, substring := true) in
#cas [dsolve y x] (y''' - (1234566/1234567) * y'' + (1234566/1234567) * y' - y = 0)

/-! `#cas [inverseLaplace s t]` with Hex's factorization over `ℚ`: Hex splits `s ^ 4 + 4` into
`(s ^ 2 - 2 s + 2) (s ^ 2 + 2 s + 2)`, so the answer is exact, where without Hex the factor keeps
enclosures of its roots (see `CAS/Examples/InverseLaplace.lean`). -/

/--
Domain: s > 1
Input (proper rational function of s): (1 / (s ^ 4 + 4))
-/
#guard_msgs (info, substring := true) in
#cas [inverseLaplace s t] (1 / (s ^ 4 + 4))

end CASHex.Examples
