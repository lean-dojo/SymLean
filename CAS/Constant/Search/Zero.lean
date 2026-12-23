/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Certificate
public meta import CAS.Constant.Certificate
public meta import CAS.Constant.Search.Cost
public meta import CAS.Constant.Search.Ladder
public meta import CAS.ClosedForm.Pipeline.Configured
public meta import CAS.Command.Groebner
public meta import CAS.Command.Syntax
public meta import CAS.Tactic.RouteRegistry

/-!
# The zero search for closed real expressions

`Search.zero` looks for a zero certificate (`CAS.Constant.ZeroCert`) of a closed expression `e`
whose sign the sign search left undecided. The atom table holds the atoms of the skeleton of `e`
and, recursively, of the arguments of the atoms, the heaviest first, so that an atom comes before
the atoms inside it, whatever the order in which `e` has them (`atomTable`). Each atom `√a` and each
real power `a ^ b` with a rational `b` whose base `a` has a positive sign certificate gives a root
step, `sqrtSq` or `rpowRoot`, when the conditions of its relation have sign certificates too
(`rootSteps`). Two atoms with the same head whose arguments the facts so far prove equal give a
`congr` step (`congrSteps`), as `log (-(-2))` and `log 2`, after the `cancel` steps that the proofs
of the arguments need, as `√6 = √2 √3` for `exp (√(5 + 2√6))` and `exp (√2 + √3)`. The search then
reduces the compiled numerator `h` of `e` by a Gröbner basis of the facts of these steps, in the
lexicographic order with the first atom the largest.

A zero remainder ends the search: the membership of `h` has the multiplier `1` and the cofactors of
the division, written over the facts, so the certificate is a normal form. Otherwise the search
multiplies the remainder `r` by conjugates (`chain`). A root atom `u` with a root relation of degree
`q` can be canceled when exactly two of its degrees `l < h` occur in `r` (`split?`): `r = P + C` for
the terms `P` of degree `h` and `C` of degree `l`, and for the least `k` with `q ∣ (h - l) k` the
conjugate `M = ∑_{i<k} P ^ i (-C) ^ (k - 1 - i)` makes `r M = P ^ k - (-C) ^ k`, in which the root
relation leaves one degree of `u` (`conjugate`, `cancellations`). For `r = A u + C` this removes
`u`. For `8 ^ (1/9) - 4 ^ (1/6)`, the root `8 ^ (1/9)` leaves `8 - 4 u ^ 3` with `u = 4 ^ (1/6)`,
where `h - l = 3` and `q = 6` give `k = 2`. A conjugate needs a sign and at most `maxTerms` terms,
counted before it is built (`conjugateTerms`). The search repeats on the normal form of `r M` until
it is `0`, and it goes back on its choice of `u` when that choice does not end in `0`, within its
budget `maxWork`. It sees `e` only through the table and the compiled numerator and conditions, so
the order of the terms of `e` does not matter: `4 ^ (1/6) - 2 ^ (1/3)` and `2 ^ (1/3) - 4 ^ (1/6)`
get the same certificate. The chain `r₀, r₁, …, r_N = 0` becomes the certificate, a chain of
conjugate multipliers: a `cancel` step adds `r_k` for `k = N - 1, …, 1` with the membership
`r_k M_{k+1} = r_{k+1} + ∑ qₗ gₗ`, and the target is `h M₁ = r₁ + ∑ qₗ gₗ`. Each multiplier `M_k`
needs a `PolySign`, found at the first round of the precision ladder whose evaluation excludes `0`
(`proveFrom`).

Large exponents need two more steps, since a division by `u ^ q - a` takes `e / q` steps on a power
`u ^ e`, and a conjugate has `k` terms or more. From `e / q` above `minPower` the step `power` first
gives the relation of `u ^ (q t)` (`powerSteps`), so `√2 ^ 1000 = 2 ^ 500` has one cofactor term.
For `k` above `maxConjugate` the step `root` gives `r = p - s = 0` for positive `p` and `s` from
`p ^ k = s ^ k`, which the same search proves (`chain`), as for `4 ^ (1/300) = 2 ^ (1/150)`.

When neither closes with a certificate of at most `maxTerms` terms, the search looks for
multiplicative relations `∏ uᵢ ^ kᵢ = ∏ uⱼ ^ (-kⱼ)` between the root atoms, proposed by the
providers registered under `relation` (`relations`) from the enclosures of the `log uᵢ` at the last
round of the ladder within `cas.constant.maxBits`. The built-in one, `enumerateRelations`,
enumerates the primitive integer vectors `k` in order of height, up to `maxHeight` with at most
`maxSupport` entries, and keeps those whose enclosure of `∑ kᵢ log uᵢ` contains `0`. The search
proves each proposed binomial `0` with the same normal form and chain, as a `cancel` step; a false
proposal fails there and costs only time, and the ones that fail are tried again while another one
adds a fact. The search then retries `h` over the root facts and the relations. This gives
Ramanujan's `∛(∛2 - 1) = ∛(1/9) - ∛(2/9) + ∛(4/9)` from `∛(2/9) = ∛2 ∛(1/9)` and
`∛(4/9) = ∛2 ^ 2 ∛(1/9)`.

The retry also has the functional equations of `exp` and `log`. Each atom `exp u`, `e`, `log a` and
`a ^ b`, with a certified positive `a` and an exponent `b` of no rational value, has a pair `(x, y)`
with `exp x = y` (`expPair`), and the table holds `log a` for each such `a ^ b` (`powerLogs`). The
providers under `relation` propose relations `∑ kᵢ xᵢ = 0` between the `x` of these atoms, and the
search proves one side of each over the facts so far with the same normal form and chain, the
product side when the first atom of the relation in the table is a logarithm and the linear side
otherwise; the step `expLog` then adds the other side (`expSteps`). Failed proposals are tried again
while another one adds a fact, so `log (exp π) = π` comes first and gives `exp (π e) = exp π ^ e`.
When that fails too, the search checks the memberships of `h` over the same facts of the providers
registered under `annihilator`, highest priority first, and keeps the first that checks
(`annihilate`); `zeroWithProvider` returns the name of its declaration with the certificate, and
each refusal of a provider names it. The library registers none, and `CASHex.Annihilator`
registers one with Hex.

The search runs outside the kernel and is untrusted: a certificate it returns is used only through
its check, which `zeroWithProvider` evaluates once before the kernel does (`zeroProof`). It finds no
certificate for a zero that needs other facts: a radicand or a base whose sign is undecided, a
relation between the roots or between the `x` of the pairs beyond the budgets of the relation
search, a relation between the logarithms of the roots and the `x` of the pairs, which the two
searches do not combine, a side of a relation that the facts do not prove, or a remainder where
three degrees of each root atom occur, as for Cardano's `∛(√5 + 2) - ∛(√5 - 2) = 1` after one cube
root is canceled, unless an annihilator provider proposes a membership. A real power of a negative
base with an integer exponent, as `(-2) ^ (3 : ℝ)`, and the square root of a negative radicand,
which is `0` in Mathlib, are atoms without facts. An expression with an exponent above `maxDegree`
(`exponent`), a sum to a power above `maxSumDegree` (`sumExponent`), or whose compiled form has an
intermediate polynomial of more than `maxExpansion` terms by the count of `expansion`, which the
kernel's check computes again, or a certificate of more than `maxTerms` terms (`size`), is not given
to the kernel. When the search fails on a table with a real power of a certified negative base and
an exponent that is not an integer, the refusal names `Real.rpow_def_of_neg`, which gives its value
(`negativeBase`).

## References

* Daniel Richardson, "How to Recognize Zero", *Journal of Symbolic Computation* 24(6) (1997),
  pp. 627-645, <https://doi.org/10.1006/jsco.1997.0157>. A zero test for elementary constants
  given as expressions: when it stops, it says correctly whether the constant is `0`, and
  Richardson proves that it stops if Schanuel's conjecture holds. That is his theorem, not a
  theorem of SymLean, and this search has budgets and refuses a zero it does not find. The sign
  search and this search follow the test in spirit: numerical evaluation proves a value nonzero,
  and relations between the atoms prove it `0`.
* OpenAI, *openai/math*, revision 0a7d702,
  <https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15>.
  The repository states a Lean proof of Schanuel's conjecture
  (`OAI.NumberTheory.Transcendence.schanuel`). SymLean does not import it, and we have not
  checked it.
* Daniel Richardson, "Zero Tests for Constants in Simple Scientific Computation", *Mathematics in
  Computer Science* 1(1) (2007), pp. 21-37, <https://doi.org/10.1007/s11786-007-0002-x>. An
  algorithm based on Schanuel's conjecture that decides equality among the closed-form numbers
  given as expressions, the complex numbers built up from the rationals by field operations,
  radicals, exponentials and logarithms.
* Timothy Y. Chow, "What Is a Closed-Form Number?", *The American Mathematical Monthly* 106(5)
  (1999), pp. 440-448, <https://doi.org/10.1080/00029890.1999.12005066>, arXiv math/9805045.
  The field of EL numbers, the smallest subfield of `ℂ` closed under `exp` and `log`: the values
  of the closed expressions here are real EL numbers.
* Fredrik Johansson, "Calcium: Computing in Exact Real and Complex Fields", ISSAC 2021,
  pp. 225-232, <https://doi.org/10.1145/3452143.3465513>, arXiv 2011.01728. A C library that
  represents such numbers as elements of fields `ℚ(a₁, …, aₙ)` of algebraic or transcendental
  generators and discovers and certifies the algebraic relations between the generators; the atom
  table and the facts here play the part of its generators and their relations.
-/

public meta section

namespace CAS.Constant.Search

open Lean Meta
open CAS.Continuum CAS.Verified.Expr.Alg CAS.Verified.Expr.Alg.Canonical CAS.Polynomial.Sparse
open CAS.Command

/-- The atoms of the skeleton of an expression and, recursively, of the arguments of its atoms,
the outer atoms first. -/
def deepAtoms : Verified.Expr (Fin 0) → List (Verified.Expr (Fin 0))
  | .nat _ | .int _ | .rat _ _ => []
  | .add a b | .mul a b | .sub a b | .div a b => deepAtoms a ++ deepAtoms b
  | .neg a | .pow a _ => deepAtoms a
  | .rpow a b => .rpow a b :: (deepAtoms a ++ deepAtoms b)
  | .sin a => .sin a :: deepAtoms a
  | .cos a => .cos a :: deepAtoms a
  | .atan a => .atan a :: deepAtoms a
  | .asin a => .asin a :: deepAtoms a
  | .acos a => .acos a :: deepAtoms a
  | .exp a => .exp a :: deepAtoms a
  | .log a => .log a :: deepAtoms a
  | .sqrt a => .sqrt a :: deepAtoms a
  | atom => [atom]

/-- The logarithms `log a` of the real powers `a ^ b` among `atoms` whose exponent `b` has no
rational value (`evalRat?`): the pair of `Step.expLog` of `a ^ b` is `(log a * b, a ^ b)`. -/
def powerLogs (atoms : List (Verified.Expr (Fin 0))) : List (Verified.Expr (Fin 0)) :=
  atoms.filterMap fun
    | .rpow a b => if (Verified.Expr.evalRat? Fin.elim0 b).isNone then some (.log a) else none
    | _ => none

/-- The atom table of `expr`: the atoms of its skeleton and, recursively, of the arguments of its
atoms, with the logarithms of `powerLogs`, without repetitions and the heaviest first, by the number
of nodes (`Verified.Expr.nodeCount`). Among atoms of the same number of nodes, those of the skeleton
come first, and then the greatest in the structural order `Canonical.compareExpr`, so the table does
not depend on the order in which `expr` has its atoms. The greatest first puts `√6` before `√3` and
`√2`, so that the relation `√6 = √2 √3` rewrites `√6` and not a product: on
`(√2 + √3 + √5 + √7) ^ 2 = 17 + 2 (√6 + …)` the cofactors have 28 terms, and 290 with the least
first. -/
def atomTable (expr : Verified.Expr (Fin 0)) : List (Verified.Expr (Fin 0)) :=
  let deep := deepAtoms expr
  let sorted (atoms : List (Verified.Expr (Fin 0))) := (sortExprs atoms).reverse
  (sorted (skeletonAtoms expr) ++ sorted (deep ++ powerLogs deep)).eraseDups.mergeSort
    fun x y ↦ y.nodeCount ≤ x.nodeCount

/-- A sign certificate of each expression, from the sign search, or `none` when one has none. -/
def signs? (exprs : List (Verified.Expr (Fin 0))) (maxBits : ℕ) :
    CoreM (Option (List SignCert)) := do
  let mut certs : Array SignCert := #[]
  for d in exprs do
    match ← sign d maxBits with
    | .decided _ c => certs := certs.push c
    | _ => return none
  return some certs.toList

/-- A sign certificate of `a` that proves it positive, from the sign search, or `none`. -/
def positive? (a : Verified.Expr (Fin 0)) (maxBits : ℕ) : CoreM (Option SignCert) := do
  let .decided _ c ← sign a maxBits | return none
  return if 0 < c.lo then some c else none

/-- A root step of the table, with the certificates of its conditions, its fact, its atom and the
degree of its atom in the fact. -/
structure Root where
  /-- The step. -/
  step : Step
  /-- The certificates of the conditions of its relation. -/
  sides : List SignCert
  /-- The compiled numerator of its relation. -/
  fact : Groebner.Poly
  /-- The index of its atom. -/
  atom : ℕ
  /-- The degree of the root: `2` for `√a`, and the denominator of `b` for `a ^ b`. -/
  degree : ℕ

/-- The polynomial of the computation of a sparse polynomial over a table of `n` atoms, with
variable `i` the atom `i`. -/
def poly (n : ℕ) (p : MvPoly n) : Groebner.Poly :=
  Groebner.ofMvPoly n (Array.range n) p

/-- The terms of a polynomial in `n` variables as quoted in a certificate. -/
def terms (n : ℕ) (p : Groebner.Poly) : Terms :=
  p.map fun (m, c) ↦ (c, (List.range n).map (m.getD · 0))

/-- The largest `expansion` of an expression given to the kernel. On
`(√2 + √3 + √5 + √7) ^ k - (√2 + √3 + √5 + √7) ^ k`, whose certificate has one term, the kernel's
check takes 3 s at `k = 6` (expansion 168), 13 s at 4.3 GB at `k = 10` (expansion 572) and 42 s at
7.5 GB at `k = 14` (expansion 1360). -/
def maxExpansion : ℕ := 600

/-- The root steps of the table: `sqrtSq` for an atom `√a` and `rpowRoot` for an atom `a ^ b`
with `b` rational, when `a` has a positive sign certificate and the conditions of the relation
have sign certificates. -/
def rootSteps (table : List (Verified.Expr (Fin 0))) (maxBits : ℕ) : CoreM (Array Root) := do
  let mut roots : Array Root := #[]
  for (atom, j) in table.zipIdx do
    let candidate : Option (Verified.Expr (Fin 0) × Verified.Expr (Fin 0) × ℕ × Bool) :=
      match atom with
      | .sqrt a => some (a, .sub (.pow (.sqrt a) 2) a, 2, true)
      | .rpow a b => (Verified.Expr.evalRat? Fin.elim0 b).map fun r ↦
          (a, rootRelation a b r, r.den, false)
      | _ => none
    let some (a, G, degree, isSqrt) := candidate | continue
    unless (expansion maxExpansion G).2.2 ≤ maxExpansion do continue
    let some c ← positive? a maxBits | continue
    let f := compile table G
    let some sides ← signs? (f.nonzero ++ f.divisors) maxBits | continue
    roots := roots.push {
      step := if isSqrt then .sqrtSq j c else .rpowRoot j c
      sides, fact := poly table.length f.num, atom := j, degree }
  return roots

/-- The degrees `l < h` of `u` in `p` with the terms of `p` of degree `h` in `u` and those of degree
`l`, when exactly two degrees of `u` occur in `p`. -/
def split? (u : ℕ) (p : Groebner.Poly) : Option (ℕ × ℕ × Groebner.Poly × Groebner.Poly) :=
  match (p.map fun (m, _) ↦ m.getD u 0).eraseDups with
  | [a, b] =>
    let (top, rest) := p.partition fun (m, _) ↦ m.getD u 0 = max a b
    some (min a b, max a b, top, rest)
  | _ => none

/-- The conjugate `∑_{i<q} P ^ i (-C) ^ (q - 1 - i)` of `P + C`, whose product with `P + C` is
`P ^ q - (-C) ^ q`, by `q` rounds of `M ↦ P M + (-C) ^ i`. -/
def conjugate (n q : ℕ) (P C : Groebner.Poly) : Groebner.Poly :=
  ((List.range q).foldl (fun (M, power) _ ↦
    (Groebner.add (Groebner.mul P M) power, Groebner.mul (Groebner.scale (-1) C) power))
    ([], Groebner.constant n 1)).1

/-- An upper bound of the number of terms of `conjugate n q P C` for `P` of `a` terms and `C` of
`c` terms, `∑_{i<q} C(a + i - 1, i) C(c + q - 2 - i, q - 1 - i)`, saturating at `cap + 1`. -/
def conjugateTerms (cap a c q : ℕ) : ℕ :=
  min (cap + 1) ((List.range q).foldl (fun total i ↦
    total + powTerms cap a i * powTerms cap c (q - 1 - i)) 0)

/-- The precisions of the rounds of the ladder within `maxBits`, each with the enclosures of the
atoms of a table after `expLog`, `none` for an atom without one or with a real power whose base is
not certified positive. An enclosure is computed when it is first needed and then kept, since the
search takes the signs of many polynomials over the same atoms. -/
abbrev Boxes := List (DigitsEval.Precision × Array (Thunk (Option RationalInterval)))

/-- The `Boxes` of a table. -/
def Boxes.of (table : List (Verified.Expr (Fin 0))) (maxBits : ℕ) : Boxes :=
  (List.range (rounds maxBits)).map fun r ↦
    let p := ladder r
    (p, table.toArray.map fun atom ↦ Thunk.mk fun _ ↦
      if basesPositive p atom then DigitsEval.eval p DigitsEval.closedEnv (expLog atom) else none)

/-- The sign of `R` over a table of `n` atoms that the evaluation of `PolySign.check` gives at the
precision `p`, from the enclosures `atoms`. -/
def polySignAt? (n : ℕ) (R : Terms) (p : DigitsEval.Precision)
    (atoms : Array (Thunk (Option RationalInterval))) : Option PolySign := do
  let expr : Verified.Expr (Fin n) := mvPolyExpr (ofTerms R)
  let enclosure (i : Fin n) : Option RationalInterval := atoms[i.val]?.bind Thunk.get
  guard (expr.occurrences.all fun i ↦ (enclosure i).isSome)
  let I ← DigitsEval.eval p (fun i ↦ (enclosure i).getD (.const 0)) expr
  if 0 < I.lo then return ⟨p, true⟩
  guard (I.hi < 0)
  return ⟨p, false⟩

/-- A sign of `R` over a table of `n` atoms at the first round that gives one (`polySignAt?`). -/
def polySign? (n : ℕ) (boxes : Boxes) (R : Terms) : Option PolySign :=
  boxes.findSome? fun (p, atoms) ↦ polySignAt? n R p atoms

/-- The memberships of a certificate: those of the steps in their order, then the target's. -/
def memberships (c : ZeroCert) : List Membership :=
  c.steps.flatMap (fun
    | (.congr _ _ args, _) => args
    | (.cancel _ proof, _) | (.expLog _ _ proof, _) | (.root _ _ _ _ proof, _) => [proof]
    | _ => []) ++ [c.target]

/-- The number of terms of the cofactors of a certificate, over all its memberships. -/
def cofactorTerms (c : ZeroCert) : ℕ :=
  ((memberships c).map fun proof ↦ (proof.cofactors.map List.length).sum).sum

/-- The number of terms of the polynomials of a certificate: the multipliers, the cofactors and
the polynomials of the `cancel` and `root` steps. -/
def size (c : ZeroCert) : ℕ :=
  ((memberships c).map (·.multiplier.length)).sum + cofactorTerms c +
    (c.steps.map fun
      | (.cancel P _, _) => P.length
      | (.root p s _ _ _, _) => p.length + s.length
      | _ => 0).sum

/-- The largest `size` of a certificate given to the kernel. The certificate of
`(√2 + √3 + √5) ^ 2 = 10 + 2 (√6 + √10 + √15)` has 120 terms and checks in about 4 s; the one of
`(√2 + √3 + √5 + √7) ^ 2 = 17 + 2 (√6 + …)` over the root facts alone, with 3521 terms, exceeds the
default `maxRecDepth` when it is quoted, and with 20000 the check ran out of 16 GB. -/
def maxTerms : ℕ := 400

/-- The largest `exponent` of an expression given to the zero search. The kernel is not what bounds
it: it checks the certificates of `√2 ^ 10001 = 2 ^ 5000 √2` in 0.1 s and of
`4 ^ (1/6000) = 8 ^ (1/9000)` in 0.5 s. The sign search before this one encloses a power `x ^ n` by
the exact powers of the ends of the enclosure of `x`, in a time that grows with `n`: on
`(2 ^ (1/n)) ^ n - 2` its last round alone takes 0.1 s at `n = 1000`, 1.6 s at `n = 10000` and 23 s
at `n = 100000`. -/
def maxDegree : ℕ := 10000

/-- The largest `sumExponent` of an expression given to the zero search. The kernel checks the
certificate of `(1 + √2) ^ 120 = (3 + 2 √2) ^ 60` in 20 s at 4.9 GB. On the difference of two copies
of `(1 + √2) ^ 200`, it takes 101 s at 11 GB, and with the exponent `300` more than 16 GB. -/
def maxSumDegree : ℕ := 120

/-- A link `r M = next + ∑ c_k g_k` of a chain, with the sign of `M` and the combination over the
nodes of the Gröbner computation. -/
structure Link where
  /-- The polynomial `r`. -/
  poly : Groebner.Poly
  /-- The conjugate `M`. -/
  multiplier : Groebner.Poly
  /-- The sign of `M`. -/
  sign : PolySign
  /-- The combination `∑ c_k g_k`. -/
  combo : Groebner.Combo

/-- The largest `k` for which a conjugate writes out the sum `∑_{i<k} P ^ i (-C) ^ (k - 1 - i)`. A
larger `k` takes the step `root` instead, whose certificate has no such sum. The certificate
of `4 ^ (1/120) = 2 ^ (1/60)`, with a conjugate of 120 terms, takes the kernel 8 s, and that of
`4 ^ (1/300) = 2 ^ (1/150)` with one of 300 terms took 24 s and 5.9 GB. -/
def maxConjugate : ℕ := 120

/-- The root atoms that a conjugate of `r` cancels, in the order of the table with those of degrees
`0` and `1` in `r` first: for an atom `u` of degree `q` with exactly two degrees `l < h` in `r`
(`split?`), the least `k` with `q ∣ (h - l) k`, when `2 ≤ k`, and the two parts `P` and `C` of `r`.
The conjugate has at most `maxTerms` terms by `conjugateTerms`, before it is built, or, for `k`
above `maxConjugate`, `P ^ k` and `C ^ k` have.
The product of `r = P + C` with its conjugate is `P ^ k - (-C) ^ k`, in which the degrees of `u` are
`h k` and `l k`, which the relation of `u` reduces to the same remainder modulo `q`. -/
def cancellations (roots : Array Root) (r : Groebner.Poly) :
    List (ℕ × Groebner.Poly × Groebner.Poly) :=
  let all := roots.toList.filterMap fun root ↦ do
    let (low, high, P, C) ← split? root.atom r
    let k := root.degree / Nat.gcd root.degree (high - low)
    guard (2 ≤ k)
    guard ((if k ≤ maxConjugate then conjugateTerms maxTerms P.length C.length k
      else powTerms maxTerms P.length k + powTerms maxTerms C.length k) ≤ maxTerms)
    return (high, k, P, C)
  let (linear, others) := all.partition (·.1 = 1)
  (linear ++ others).map (·.2)

/-- The largest work of one search for a chain: the sum, over the conjugates `M` that it builds, of
the number of terms of the remainder times that of `M`. The chain of
`(√2 + √3 + √5 + √7) ^ 2 - 17 - 2 (√6 + …)` over the root facts alone has work 20849, takes 6 s and
gives a certificate of 3521 terms, far above `maxTerms`. -/
def maxWork : ℕ := 5000

/-- The two positive polynomials whose difference is `P + C`: `P` and `-C`, or `C` and `-P`, with
the first round that proves both positive. -/
def positiveParts? (n : ℕ) (boxes : Boxes) (P C : Groebner.Poly) :
    Option (Groebner.Poly × Groebner.Poly × DigitsEval.Precision) :=
  boxes.findSome? fun (p, atoms) ↦
    let positive (R : Groebner.Poly) : Bool :=
      (polySignAt? n (terms n R) p atoms).any (·.positive)
    [(P, Groebner.scale (-1) C), (C, Groebner.scale (-1) P)].findSome? fun (a, b) ↦
      if positive a && positive b then some (a, b, p) else none

/-- A chain from `r`: links `r_k M_{k+1} = r_{k+1} + ∑ c_k g_k` with normal forms `r_{k+1}` until
`r_N`, at most `fuel` links, each with the conjugate of a root atom (`cancellations`) that has a
sign (`polySign?`), and the steps that prove `r_N = 0`, none when `r_N` is `0`. For a root that
needs a power `k` above `maxConjugate`, `r = p - s` for positive `p` and `s` (`positiveParts?`) ends
the chain with the step `root`, when `nested` proves `p ^ k - s ^ k = 0`. The search is depth first
over all these root atoms, so a first choice that leads nowhere does not end it. The state holds the
remainders, scaled to the leading coefficient `1`, that lead to no chain, and the work so far. A
remainder that comes back is not searched again: the conjugates of two roots taken in either order
mostly give the same product, so the search visits subsets of the roots and not their orders. -/
def chain (n : ℕ) (roots : Array Root) (boxes : Boxes) (result : Groebner.Result)
    (nested : Groebner.Poly → Option (List (Step × Groebner.Poly) × Membership)) :
    ℕ → Groebner.Poly →
      StateM (List Groebner.Poly × ℕ) (Option (List Link × List (Step × Groebner.Poly)))
  | 0, _ => return none
  | fuel + 1, r => do
    let monic := Groebner.scale (Groebner.lead r).2⁻¹ r
    if (← get).1.contains monic then return none
    for (k, P, C) in cancellations roots r do
      if maxConjugate < k then
        let some (p, s, precision) := positiveParts? n boxes P C | continue
        let some (steps, proof) := nested (Groebner.sub (Groebner.pow n p k) (Groebner.pow n s k))
          | continue
        return some ([], steps ++ [(.root (terms n p) (terms n s) k precision proof, r)])
      let M := conjugate n k P C
      let work := (← get).2 + r.length * M.length
      if maxWork < work then return none
      modify fun (failed, _) ↦ (failed, work)
      let some sign := polySign? n boxes (terms n M) | continue
      let some (next, combo) := Groebner.reduce result.nodes result.basis (Groebner.mul r M)
        | continue
      let link : Link := { poly := r, multiplier := M, sign, combo }
      if next.isEmpty then return some ([link], [])
      if let some (links, last) ← chain n roots boxes result nested fuel next then
        return some (link :: links, last)
    modify fun (failed, work) ↦ (monic :: failed, work)
    return none

/-- The membership of `h` with the multiplier `M` (with its sign, or `none` for `1`) over the `m`
root facts and `extra` facts after them: the cofactors of the combination `combo` over the nodes,
and `1` for the last fact when `extra` is positive. -/
def membership (n m extra : ℕ) (result : Groebner.Result) (combo : Groebner.Combo)
    (M : Groebner.Poly) (s : Option PolySign) : Except String Membership := do
  let some rows := result.flatRow? m n combo 2000
    | throw "a cofactor has more than 2000 terms"
  let tail := if extra = 0 then [] else List.replicate (extra - 1) [] ++ [Groebner.constant n 1]
  return {
    power := 1, multiplier := terms n M, multiplierSign := s
    cofactors := (rows.toList ++ tail).map (terms n) }

/-- The division by the relation of a root of degree `q` takes `t = e / q` steps on a power `e` of
the root and gives cofactors of `t` terms. From `t` above this bound the search divides by the
relation of the `t`-th powers instead (`powerSteps`). The certificate of `√2 ^ 120 = 2 ^ 60`, with
60 cofactor terms, checks in 0.4 s. -/
def minPower : ℕ := 60

/-- The steps `power` for the large powers of roots in `h`, with their facts, the largest first. For
a fact `u ^ q - c` with one term `c` and a power `u ^ e` in `h` with `t = e / q` above `minPower`
and at most `maxDegree`, the step gives the fact `u ^ (q t) - c ^ t` (`powerFact`). -/
def powerSteps (n : ℕ) (facts : List Groebner.Poly) (h : Groebner.Poly) :
    List (Step × Groebner.Poly) :=
  let steps := facts.zipIdx.flatMap fun (g, l) ↦
    let (lead, _) := Groebner.lead g
    match g.length, (List.range n).filter (0 < lead.getD · 0) with
    | 2, [u] =>
      let q := lead.getD u 0
      let powers := (h.map fun (m, _) ↦ m.getD u 0 / q).eraseDups.filter fun t ↦
        minPower < t && t ≤ maxDegree
      powers.map fun t ↦ (t, Step.power l t, poly n (powerFact (ofTerms (terms n g)) t))
    | _, _ => []
  (steps.mergeSort fun a b ↦ b.1 ≤ a.1).map (·.2)

/-- The result of a Gröbner computation on `m` inputs with the elements `powers` of its ideal as
inputs after these and as the first divisors. The basis with them is a Gröbner basis of the same
ideal, so a division has the same remainder and takes fewer steps. -/
def withPowers (result : Groebner.Result) (m : ℕ) (powers : List Groebner.Poly) :
    Groebner.Result :=
  let shift (k : ℕ) := if k < m then k else k + powers.length
  let nodes := result.nodes.map fun node ↦
    { node with combo := node.combo.map fun (k, q) ↦ (shift k, q) }
  let inputs := powers.toArray.map fun p ↦ { poly := p, combo := [], input := true }
  { nodes := nodes.extract 0 m ++ inputs ++ nodes.extract m nodes.size
    basis := (List.range powers.length).map (m + ·) ++ result.basis.map shift }

/-- The largest depth of the steps `root` inside each other (`proveFrom`). -/
def maxNested : ℕ := 4

/-- The steps, with their facts, and the membership that prove `h = 0`, given the Gröbner
computation `result` with `m` inputs, the first of them `facts`: the steps `power` for the large
powers of roots in `h` (`powerSteps`), and the normal form of `h`, then, when it is not `0`, its
chain (`chain`), whose links after the first become `cancel` steps, the last one first, after the
steps that prove its last remainder. The premise of a step `root` is proved by the same search, at
most `depth` deep. -/
def proveFrom (n : ℕ) (roots : Array Root) (boxes : Boxes) (facts : List Groebner.Poly) :
    (depth : ℕ) → Groebner.Result → (m : ℕ) → Groebner.Poly →
      Except String (List (Step × Groebner.Poly) × Membership) := fun depth result m h ↦ do
  let powers := powerSteps n facts h
  let result := withPowers result m (powers.map (·.2))
  let m := m + powers.length
  let nested (h : Groebner.Poly) : Option (List (Step × Groebner.Poly) × Membership) :=
    match depth with
    | 0 => none
    | depth + 1 => (proveFrom n roots boxes facts depth result m h).toOption
  let some (r₀, _) := Groebner.reduce result.nodes result.basis h
    | throw "the division by the Gröbner basis of the facts ran out of steps"
  let (links, last) ← if r₀.isEmpty then pure ([], []) else
    match (chain n roots boxes result nested (2 * n + 2) r₀).run' ([], 0) with
    | some found => pure found
    | none => throw "the numerator does not reduce to 0 over the relations of the radicals, \
        rational powers, exponentials and logarithms"
  let mut steps := last.toArray
  for link in (links.drop 1).reverse do
    let proof ← membership n m steps.size result link.combo link.multiplier (some link.sign)
    steps := steps.push (.cancel (terms n link.poly) proof, link.poly)
  let (M, s) := match links.head? with
    | some link => (link.multiplier, some link.sign)
    | none => (Groebner.constant n 1, none)
  let some (_, combo) := Groebner.reduce result.nodes result.basis (Groebner.mul h M)
    | throw "the division by the Gröbner basis of the facts ran out of steps"
  return (powers ++ steps.toList, ← membership n m steps.size result combo M s)

/-- The steps, with their facts, and the membership that prove `h = 0` over `facts` (`proveFrom`),
by a Gröbner basis of the facts. -/
def prove (n : ℕ) (roots : Array Root) (boxes : Boxes) (facts : List Groebner.Poly)
    (h : Groebner.Poly) : Except String (List (Step × Groebner.Poly) × Membership) := do
  proveFrom n roots boxes facts maxNested (← Groebner.groebner facts) facts.length h

/-- The steps of `prove` in the form of the steps of a certificate: they have no conditions. -/
def withoutSides (steps : List (Step × Groebner.Poly)) :
    List (Step × List SignCert × Groebner.Poly) :=
  steps.map fun (step, fact) ↦ (step, [], fact)

/-- The congruence steps of the table, with their facts: `congr i j` for atoms `i < j` with the
same head (`congrArgs`) when, for each pair of arguments, the enclosure of the difference at the
first round of the ladder contains `0`, `prove` gives a membership of the difference over the facts
so far, and the conditions of the differences have sign certificates. The cancel steps of these
memberships come before the `congr` step, and each step's fact joins the facts of the next pairs.
This identifies `log (-(-2))` with `log 2`, `sin (√2 √2)` with `sin 2`, and
`exp (√(5 + 2√6))` with `exp (√2 + √3)`, whose arguments need the cancel step `√6 = √2 √3`. -/
def congrSteps (table : List (Verified.Expr (Fin 0))) (roots : Array Root) (boxes : Boxes)
    (maxBits : ℕ) : CoreM (List (Step × List SignCert × Groebner.Poly)) := do
  let n := table.length
  let mut facts := roots.toList.map (·.fact)
  let mut steps : Array (Step × List SignCert × Groebner.Poly) := #[]
  for (x, i) in table.zipIdx do
    for (y, j) in table.zipIdx do
      unless i < j do continue
      let some pairs := congrArgs x y | continue
      let args := pairs.foldlM (m := Option)
          (init := (([] : List (Step × Groebner.Poly)), ([] : List Membership)))
          fun (before, proofs) (a, b) ↦ do
        let d : Verified.Expr (Fin 0) := .sub a b
        if let some I := DigitsEval.eval (ladder 0) DigitsEval.closedEnv (expLog d) then
          guard (certificate? (ladder 0) I).isNone
        let (new, proof) ← (prove n roots boxes (facts ++ before.map (·.2))
          (poly n (compile table d).num)).toOption
        return (before ++ new, proofs ++ [proof])
      let some (before, args) := args | continue
      let some sides ← signs? (argsSides table pairs) maxBits | continue
      let congruence := poly n (compile table (.sub x y)).num
      steps := steps ++ withoutSides before
      steps := steps.push (.congr i j args, sides, congruence)
      facts := facts ++ before.map (·.2) ++ [congruence]
  return steps.toList

/-- The primitive integer vectors of height `height` on at most `support` of the indices `atoms`,
with a positive first entry: one of `k` and `-k` for each relation. -/
def vectors (atoms : List ℕ) (height support : ℕ) : List (List (ℕ × ℤ)) :=
  let values := ((List.range (2 * height + 1)).map fun i ↦ (i : ℤ) - height).filter (· ≠ 0)
  (List.range support).flatMap fun size ↦ (List.sublistsLen (size + 1) atoms).flatMap fun s ↦
    let entries := s.foldl (fun acc _ ↦ acc.flatMap fun v ↦ values.map (v ++ [·])) [[]]
    (entries.filter fun v ↦ 0 < v.headD 0 && v.any (·.natAbs = height) &&
        v.foldl (fun g k ↦ Nat.gcd g k.natAbs) 0 = 1).map (s.zip ·)

/-- The budgets of the built-in relation search: the largest height, the largest support and the
number of candidates proposed. -/
def maxHeight : ℕ := 4

@[inherit_doc maxHeight]
def maxSupport : ℕ := 3

@[inherit_doc maxHeight]
def maxCandidates : ℕ := 16

/-- Whether the enclosure of `∑ kᵢ xᵢ` contains `0`, for the entries `(i, kᵢ)` of `k` and the
enclosures `[loᵢ, hiᵢ]` of the `xᵢ` (`[0, 0]` past the end). -/
def straddles (enclosures : Array (ℚ × ℚ)) (k : List (ℕ × ℤ)) : Bool :=
  let bound (upper : Bool) : ℚ := k.foldl (fun total (i, c) ↦
    let (lo, hi) := enclosures.getD i (0, 0)
    total + c * if (0 < c) == upper then hi else lo) 0
  bound false ≤ 0 && 0 ≤ bound true

/-- The built-in proposer of relations between logarithms, the fair enumeration of
small integer vectors: the vectors `k` of `vectors`, in order of height up to `maxHeight` with at
most `maxSupport` entries, whose enclosure of `∑ kᵢ log uᵢ` contains `0`, at most
`maxCandidates`. -/
@[cas_route relation (priority := low)]
def enumerateRelations : Tactic.RouteRegistry.RelationProvider := fun logs ↦
  (List.range maxHeight).flatMap (fun height ↦
    (vectors (List.range logs.size) (height + 1) maxSupport).filter (straddles logs))
    |>.take maxCandidates |>.map fun v ↦
    (Array.range logs.size).map fun i ↦ (v.lookup i).getD 0

/-- The relations `∑ kᵢ xᵢ = 0` proposed by the providers registered under `relation`
(`Tactic.RouteRegistry.relationProviders`) between the values `xᵢ` of `values`, each given with its
atom, from their enclosures at `p`: the logarithms `log u` of the root atoms `u`, or the first
components of the pairs of `Step.expLog`. They are vectors on the atoms, without repetitions, each
entry at most `maxDegree` in absolute value, since a larger one would give a power above
`maxDegree`, in order of height, at most `maxCandidates`. A proposal of another length than the
number of values, the zero vector, and a vector whose enclosure of `∑ kᵢ xᵢ` excludes `0`
(`straddles`) are dropped before the cap, so that the false proposals of a provider do not crowd
out the true ones. -/
def relations (values : List (ℕ × Verified.Expr (Fin 0))) (p : DigitsEval.Precision) :
    CoreM (List (List (ℕ × ℤ))) := do
  let logs := values.filterMap fun (j, x) ↦
    (DigitsEval.eval p DigitsEval.closedEnv (expLog x)).map (j, ·)
  let enclosures := (logs.map fun (_, I) ↦ (I.lo, I.hi)).toArray
  let proposals := (← Tactic.RouteRegistry.relationProviders).flatMap fun provider ↦
    ((provider enclosures).filter fun k ↦ k.size = logs.length &&
        straddles enclosures (k.toList.zipIdx.map fun (c, i) ↦ (i, c))).map fun k ↦
      (logs.zip k.toList).filterMap fun ((i, _), k) ↦ if k = 0 then none else some (i, k)
  let height (v : List (ℕ × ℤ)) := v.foldl (fun m (_, k) ↦ max m k.natAbs) 0
  return (proposals.filter fun v ↦ !v.isEmpty && v.all (·.2.natAbs ≤ maxDegree)).eraseDups
    |>.mergeSort (height · ≤ height ·) |>.take maxCandidates

/-- The atoms of the table that `Step.expLog` reads, each with the certificate of its entry and the
first component `x` of its pair (`expPair`): `exp u`, `e`, and `log a` and `a ^ b`, for an exponent
`b` of no rational value, when `a` has a positive sign certificate. -/
def expAtoms (table : List (Verified.Expr (Fin 0))) (maxBits : ℕ) :
    CoreM (List (ℕ × Option SignCert × Verified.Expr (Fin 0))) :=
  table.zipIdx.filterMapM fun (atom, j) ↦ do
    let cert ← match atom with
      | .log a => positive? a maxBits
      | .rpow a b =>
        if (Verified.Expr.evalRat? Fin.elim0 b).isNone then positive? a maxBits else pure none
      | _ => pure none
    return (expPair atom cert).map fun (x, _) ↦ (j, cert, x)

/-- The `expLog` steps of the relations between the atoms of `expAtoms` that the providers under
`relation` propose from the enclosures at `p` (`relations`), each after the cancel steps of its
proof, with their facts, over the facts `facts` of the steps before them. A relation whose first
atom in the table, the outermost, is a logarithm is proved on its product side and gives its linear
side, and otherwise the other way round: `log (1 + √2) + log (√2 - 1) = 0` from
`(1 + √2) (√2 - 1) = 1`, and `exp √3 ^ 2 = exp √12` from `2 √3 = √12`. `prove` proves the side over
the facts so far, so a false proposal costs only time, and the proposals that fail are tried again
while another one adds a fact: `log (exp π) = π` gives `exp (π e) = exp π ^ e`. -/
def expSteps (table : List (Verified.Expr (Fin 0))) (roots : Array Root) (boxes : Boxes)
    (maxBits : ℕ) (facts : List Groebner.Poly) (p : DigitsEval.Precision) :
    CoreM (List (Step × List SignCert × Groebner.Poly)) := do
  let n := table.length
  let atoms ← expAtoms table maxBits
  if atoms.isEmpty then return []
  let mut pending ← relations (atoms.map fun (j, _, x) ↦ (j, x)) p
  let mut facts := facts
  let mut steps : Array (Step × List SignCert × Groebner.Poly) := #[]
  let mut progress := true
  while progress do
    progress := false
    let mut failed := []
    for v in pending do
      let entries := v.filterMap fun (j, k) ↦
        (atoms.find? (·.1 = j)).map fun (_, c, _) ↦ (j, k, c)
      let some ps := expPairs table entries | continue
      let toProduct := match table[(v.map (·.1)).min?.getD 0]? with
        | some (.log _) => false
        | _ => true
      let (premise, conclusion) :=
        if toProduct then (linearSide ps, productSide ps) else (productSide ps, linearSide ps)
      let (fp, fc) := (compile table premise, compile table conclusion)
      match prove n roots boxes facts (poly n fp.num) with
      | .error _ => failed := failed ++ [v]
      | .ok (before, proof) =>
        let some sides ← signs? (fp.nonzero ++ fc.nonzero ++ fc.divisors) maxBits | continue
        steps := steps ++ withoutSides before
        steps := steps.push (.expLog entries toProduct proof, sides, poly n fc.num)
        facts := facts ++ before.map (·.2) ++ [poly n fc.num]
        progress := true
    pending := failed
  return steps.toList

/-- The membership `h M = ∑ qₗ gₗ` over `facts`, for a table of `n` atoms, that the provider
`annihilator`, the declaration `name`, proposes, with a sign of `M` (`polySign?`) when `M` is not a
constant. The provider gets the test whether the enclosures of the last round prove a polynomial
nonzero (`polySignAt?`). A refusal names the declaration. -/
def annihilate (n : ℕ) (boxes : Boxes) (name : Name)
    (annihilator : Tactic.RouteRegistry.AnnihilatorProvider)
    (facts : List Groebner.Poly) (h : Groebner.Poly) : Except String Membership := do
  let nonzero (R : Terms) : Bool :=
    (boxes.getLast?.bind fun (p, atoms) ↦ polySignAt? n R p atoms).isSome
  let (M, cofactors) ← match annihilator n nonzero (facts.map (terms n)) (terms n h) with
    | .ok membership => pure membership
    | .error reason => throw s!"the annihilator provider `{name}` proposes no membership: {reason}"
  let multiplierSign ← if (constantValue? (ofTerms M : MvPoly n)).isSome then pure none else
    match polySign? n boxes M with
    | some s => pure (some s)
    | none => throw s!"the multiplier of the annihilator provider `{name}` has no certified sign"
  return { power := 1, multiplier := M, multiplierSign, cofactors }

/-- The zero certificate of `expr` over `table`, its root steps and its congruence steps: `prove`
over the facts of these steps, or, when it fails, over these facts, the facts of the `expLog` steps
`exps` (`expSteps`) and the proposed relations between the roots (`relations`) that `prove`
verifies, each a `cancel` step after the cancel steps of its own chain, and, when that fails too,
the first membership over the same facts of the annihilator providers, highest priority first, given
the enclosures `boxes`, that passes the check and has at most `maxTerms` terms (`annihilate`), each
given with the name of its declaration. A relation that the facts already give, with the multiplier
`1`, is not added, and the relations that fail are tried again while another one adds a fact. The
certificate is returned only when its check passes, with the name of the annihilator provider whose
membership it uses, `none` without one, and a refusal gives the reason of the last attempt before
the providers and the reason of each annihilator provider, by its name. -/
def certificate (expr : Verified.Expr (Fin 0)) (table : List (Verified.Expr (Fin 0)))
    (roots : Array Root) (congruences exps : List (Step × List SignCert × Groebner.Poly))
    (sides : List SignCert) (boxes : Boxes) (proposals : List (List (ℕ × ℤ)))
    (annihilators : List (Name × Tactic.RouteRegistry.AnnihilatorProvider)) :
    Except String (ZeroCert × Option Name) := do
  let n := table.length
  let h := poly n (compile table expr).num
  let pairs (steps : List (Step × List SignCert × Groebner.Poly)) :=
    steps.map fun (step, sides, _) ↦ (step, sides)
  let attempt (steps : List (Step × List SignCert)) (facts : List Groebner.Poly) := do
    let (before, target) ← prove n roots boxes facts h
    let c : ZeroCert := { table, steps := steps ++ pairs (withoutSides before), sides, target }
    if maxTerms < size c then
      throw s!"the certificate found has {size c} terms, more than the {maxTerms} \
        (Search.maxTerms) that the search gives the kernel"
    return c
  let steps := roots.toList.map (fun root ↦ (root.step, root.sides)) ++ pairs congruences
  let facts := roots.toList.map (·.fact) ++ congruences.map (·.2.2)
  match attempt steps facts with
  | .ok c => return (c, none)
  | .error message =>
    let base := (steps ++ pairs exps, facts ++ exps.map (·.2.2))
    let mut (steps', facts') := base
    let mut pending := proposals
    let mut progress := true
    while progress do
      progress := false
      let mut failed := []
      for v in pending do
        let P := poly n (compile table (productSide (v.map fun (i, k) ↦
          let u := table.getD i (.nat 1)
          ((.log u, u), k)))).num
        match prove n roots boxes facts' P with
        | .ok (before, proof) =>
          unless proof.multiplierSign.isNone && before.isEmpty do
            let new := before ++ [(.cancel (terms n P) proof, P)]
            steps' := steps' ++ pairs (withoutSides new)
            facts' := facts' ++ new.map (·.2)
            progress := true
        | .error _ => failed := failed ++ [v]
      pending := failed
    let mut failure := message
    if facts'.length ≠ facts.length then
      match attempt steps' facts' with
      | .ok c => return (c, none)
      | .error message => failure := message
    let mut reasons := [failure]
    for (name, annihilator) in annihilators do
      match annihilate n boxes name annihilator facts' h with
      | .error reason => reasons := reasons ++ [reason]
      | .ok target =>
        let c : ZeroCert := { table, steps := steps', sides, target }
        if maxTerms < size c then
          reasons := reasons ++ [s!"the certificate with the membership of the annihilator \
            provider `{name}` has {size c} terms, more than the {maxTerms} (Search.maxTerms) that \
            the search gives the kernel"]
        else if c.check expr then return (c, some name)
        else reasons := reasons ++
          [s!"the membership of the annihilator provider `{name}` fails its check"]
    throw ("; ".intercalate reasons)

/-- Whether the table has a real power `a ^ b` with a certified negative base `a` and an exponent
`b` that is not an integer literal value (`evalRat?`). -/
def negativeBase (table : List (Verified.Expr (Fin 0))) (maxBits : ℕ) : CoreM Bool :=
  table.anyM fun
    | .rpow a b => do
      if ((Verified.Expr.evalRat? Fin.elim0 b).map (·.den)) == some 1 then return false
      let .decided _ c ← sign a maxBits | return false
      return c.hi < 0
    | _ => return false

/-- The zero search on the closed expression `expr`: a zero certificate whose check evaluates to
`true`, with at most `maxTerms` terms, and the name of the annihilator provider whose membership it
uses, `none` without one; or the reason why none was found. An expression with an `exponent` above
`maxDegree` or a `sumExponent` above `maxSumDegree`, or whose `expansion` exceeds `maxExpansion`, is
refused before the search. A refusal with `cas.constant.maxBits` below the first round of the ladder
says so, and a refusal on a table with a real power of a certified negative base and an exponent
that is not an integer names `Real.rpow_def_of_neg`, which gives its value (`negativeBase`). -/
def zeroWithProvider (expr : Verified.Expr (Fin 0)) (maxBits : ℕ) :
    CoreM (Except String (ZeroCert × Option Name)) := do
  let table := atomTable expr
  let search : ExceptT String CoreM (ZeroCert × Option Name) := do
    if maxDegree < exponent expr then
      throwThe String s!"the expression has an exponent of {exponent expr} (Search.exponent), \
        more than the {maxDegree} (Search.maxDegree) that the search takes"
    if maxSumDegree < sumExponent expr then
      throwThe String s!"the expression has a sum to the power {sumExponent expr} \
        (Search.sumExponent), more than the {maxSumDegree} (Search.maxSumDegree) that the search \
        gives the kernel"
    let largest := (expansion maxExpansion expr).2.2
    if maxExpansion < largest then
      throwThe String s!"compiling the expression builds a polynomial of more than \
        {maxExpansion} terms (Search.expansion, Search.maxExpansion), which the search does not \
        give the kernel"
    let some sides ← signs? (compile table expr).nonzero maxBits
      | throwThe String "a condition of the expression has no certified sign"
    let roots ← rootSteps table maxBits
    let boxes := Boxes.of table maxBits
    let congruences ← congrSteps table roots boxes maxBits
    let p := ladder (rounds maxBits - 1)
    let proposals ← relations
      (roots.toList.map fun root ↦ (root.atom, .log (table.getD root.atom (.nat 1)))) p
    let exps ← expSteps table roots boxes maxBits
      (roots.toList.map (·.fact) ++ congruences.map (·.2.2)) p
    let (c, provider) ← ExceptT.mk (pure (certificate expr table roots congruences exps sides
      boxes proposals (← Tactic.RouteRegistry.annihilatorProviders)))
    unless c.check expr do throwThe String "internal error: the certificate fails"
    return (c, provider)
  match ← search.run with
  | .ok result => return .ok result
  | .error message =>
    if rounds maxBits = 0 then
      return .error s!"{message}; cas.constant.maxBits = {maxBits} is below the first round of \
        the ladder ({(ladder 0).bits} bits), so nothing has a certified sign"
    if ← negativeBase table maxBits then
      return .error "Real.rpow of a negative base is exp (log |x| * y) * cos (π * y) \
        (Real.rpow_def_of_neg), which the search does not use; write -(8 ^ (1/3)) for the real \
        cube root of -8"
    return .error message

/-- The zero search on `expr` without the name of the provider (`zeroWithProvider`). -/
def zero (expr : Verified.Expr (Fin 0)) (maxBits : ℕ) : CoreM (Except String ZeroCert) :=
  return (← zeroWithProvider expr maxBits).map (·.1)

/-- The size of a certificate as the reports give it: the atoms, the facts, the number of terms of
the multiplier of each membership (`memberships`, the steps' first and the target's last), and
the number of terms of all the cofactors (`cofactorTerms`), as in
`4 atoms, 5 facts, multipliers of 2 and 3 terms, 7 cofactor terms`. It counts this certificate
only, not the certificates of the conditions of the rewrites that the answer search applies first
(`Search.rewrites`). -/
def summary (c : ZeroCert) : String :=
  let sizes := (memberships c).map (·.multiplier.length)
  let plural (k : ℕ) (word : String) := s!"{k} {word}{if k = 1 then "" else "s"}"
  let multipliers := match sizes.reverse with
    | [k] => s!"a multiplier of {plural k "term"}"
    | last :: rest => s!"multipliers of {", ".intercalate (rest.reverse.map toString)} and \
        {plural last "term"}"
    | [] => ""
  s!"{plural c.table.length "atom"}, {plural c.steps.length "fact"}, {multipliers}, \
    {plural (cofactorTerms c) "cofactor term"}"

/-- The precisions of the sign certificates and the polynomial signs of a certificate. -/
def precisions (c : ZeroCert) : List DigitsEval.Precision :=
  (c.sides ++ c.steps.flatMap (·.2)).map (·.precision) ++
    (memberships c).flatMap (·.multiplierSign.toList.map (·.precision)) ++
    c.steps.flatMap fun
      | (.sqrtSq _ radicand, _) => [radicand.precision]
      | (.rpowRoot _ base, _) => [base.precision]
      | (.root _ _ _ precision _, _) => [precision]
      | (.expLog entries _ _, _) => entries.filterMap (·.2.2) |>.map (·.precision)
      | _ => []

deriving instance ToExpr for PolySign
deriving instance ToExpr for Membership
deriving instance ToExpr for Step

/-- The kernel term of a zero certificate. -/
def quoteZeroCert (c : ZeroCert) : MetaM Lean.Expr := do
  let exprType := mkApp (mkConst ``Verified.Expr [Level.zero]) (mkApp (mkConst ``Fin) (mkNatLit 0))
  let table ← mkListLit exprType (← c.table.mapM quoteVerifiedExpr)
  return mkApp4 (mkConst ``ZeroCert.mk) table (toExpr c.steps) (toExpr c.sides) (toExpr c.target)

/-- The proof of `expr.eval Fin.elim0 = 0` for the quoted closed expression `expr`, from the
certificate `c`: `ZeroCert.eval_eq_zero` applied to the kernel's decision of `c.check expr = true`,
with the recursion depth of `Command.Digits.withSeriesRecDepth` at the largest precision of `c`. A
decision that the kernel does not finish fails with the report of `decideClosedCertificate`, which
names the recursion limit when it is the cause. -/
def zeroProof (expr : Lean.Expr) (c : ZeroCert) : MetaM Lean.Expr := do
  let cert ← quoteZeroCert c
  let check ← mkEq (mkApp2 (mkConst ``ZeroCert.check) cert expr) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``ZeroCert.eval_eq_zero) cert expr (← decideAt (precisions c) check)

end CAS.Constant.Search
