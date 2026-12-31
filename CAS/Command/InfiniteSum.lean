/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Algebra.Basic
public import CAS.Command.NSum
public import CAS.Command.Sum

/-!
# Infinite sums: `#cas [sum k a ∞]`

`#cas [sum k a ∞] f` sums `f k` for `k = a, a + 1, …`, as Mathematica's
`Sum[f, {k, a, Infinity}]` does, for summands that are sums of terms `c kʲ rᵏ` with rational
`c`, `r` and `|r| < 1` (geometric series, and their products with polynomials). It proves

`HasSum (fun k : ℕ ↦ f (k + a)) S`

with the exact rational `S`: the series converges, unconditionally, and its sum is `S`. The
closed form of the partial sums is that of `#cas [sum k a n]`, and `S` is its constant term, since
all others tend to `0`. The kernel checks this by one evaluation in rational arithmetic, with
`Verified.Expr.hasSum_of_sumCheck`. A term with `|r| ≥ 1` makes the series diverge, and the
command refuses it before any proof. A summand `c / k ^ (2m)` is summed by the zeta values of
`CAS.Command.Zeta`, whose handler of this command leaves every other summand to the one here. Any
other summand goes to `CAS.Command.NSum`, which finds rational sums such as `∑ 1 / (k (k + 1)) = 1`.
-/

public meta section

namespace CAS.Command.InfiniteSum

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.SpecialFunctions

/-- Unfold `Verified.Expr.eval` and turn real powers with natural-number casts as exponents into
natural powers, before any cast is pushed inside: `r ^ ((n + 2 : ℕ) : ℝ)` becomes `r ^ (n + 2)`.
`Digits.cleanProof` then finishes the restatement. -/
def naturalPowers (proof : Lean.Expr) : MetaM Lean.Expr := do
  let mut theorems : SimpTheorems := {}
  theorems ← theorems.addDeclToUnfold ``Verified.Expr.eval
  for name in [``Matrix.cons_val_zero, ``Matrix.cons_val_fin_one, ``Real.rpow_natCast] do
    theorems ← theorems.addConst name
  let context ← Simp.mkContext {} (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp (← inferType proof) context
  match result.proof? with
  | none => mkExpectedTypeHint proof result.expr
  | some equality => mkEqMP equality proof

/-- Run `#cas [sum k a ∞] f`. -/
def logInfiniteSum (ref : Syntax) (k : TSyntax `ident) (aStx : Syntax) (input : Syntax) :
    CommandElabM Unit := do
  let a ← parseRational "sum" aStx
  unless a.den = 1 && 0 ≤ a do throwErrorAt aStx "sum: the lower bound must be a natural number"
  let aNat := a.num.toNat
  let reified? ← try some <$> Sum.parseSummand input k.getId catch _ => pure none
  let some (reified, f, geo) := reified?.bind fun reified ↦ match reified with
      | ⟨[_], expression, _⟩ => expression.geoPoly?.map fun geo ↦ (reified, expression, geo)
      | _ => none
    | NSum.logSeries ref none k aStx ⟨input⟩
  for (r, _) in geo do
    unless |r| < 1 do
      throwErrorAt input "sum: the term with ratio {r} has |{r}| ≥ 1, so the series diverges \
        (Mathlib's tsum of a non-summable series is 0)"
  -- Every other term of the closed form of the partial sums tends to `0`.
  let partialSum := Sum.antidifference geo a
  let value : ℚ := ((partialSum.find? (·.1 = 1)).map (·.2.headD 0)).getD 0
  let lemmas := Series.seriesCleanLemmas ++ [``Real.rpow_natCast, ``Nat.cast_ofNat,
    ``Matrix.cons_val_zero, ``Int.cast_ofNat, ``Int.cast_neg, ``Nat.cast_id]
  let proof ← liftTermElabM do
    let fT ← exprToSyntax (← quoteVerifiedExpr f)
    let FT ← exprToSyntax (← quoteVerifiedExpr (Sum.closedExpr partialSum))
    let aLit : TSyntax `term := ⟨Syntax.mkNumLit (toString aNat)⟩
    -- The summation variable keeps the user's name.
    let n := mkIdent k.getId
    let point ← if aNat = 0 then `(($n : ℝ)) else `((($n + $aLit : ℕ) : ℝ))
    let vT ← ratSyntax value
    let statement ← `(HasSum (fun $n:ident : ℕ ↦ Verified.Expr.eval ![$point] $fT) (($vT : ℚ) : ℝ))
    let sumProof ← `(Verified.Expr.hasSum_of_sumCheck
      (show (Verified.Expr.sumCheck $fT $FT $aLit && Verified.Expr.tailCheck $fT $FT $vT) = true by
        decide +kernel))
    let proof ← elabCheckedProof "sum" statement
      (← if aNat = 0 then `(by simpa only [Nat.add_zero] using $sumProof) else pure sumProof)
    let cleaned ← Digits.cleanProof (← naturalPowers proof) lemmas
      [``Verified.Expr.univariateEval] (simprocs := true)
    let named := Digits.restoreNames (← inferType proof) (← inferType cleaned)
    let cleaned ← mkExpectedTypeHint cleaned named
    CAS.Tactic.Explanation.kernelCheckedProof "sum" named cleaned
  let report ← liftTermElabM do
    evidenceReportMessage
      #[← CAS.Tactic.Explanation.UncheckedExplanationStep.ofProof "Sum of the series" proof]
  logReport ref {
    domain := s!"{k.getId} ∈ ℕ, {k.getId} ≥ {aNat}"
    input := reified.render
    inputType := "summand"
    output := toString value
    outputType := "sum of the series"
  } #[report]

end CAS.Command.InfiniteSum

namespace CAS.Command

open Lean Elab Command

/-- `#cas [sum k a ∞] e` sums the series of `e` from the natural number `a`, for sums of terms
`c * k ^ j * r ^ k` with rational `c`, `r` and `|r| < 1`, for `c / k ^ (2 * m)` by the
values of `zeta`, and for the summands of `#cas [nsum k a ∞]` when the sum is a rational number that
its search finds; see `#cas [sum k a b]`. It proves `HasSum (fun k : ℕ ↦ e (k + a)) S` with the
exact `S`, which states convergence as well as the value, and refuses a term with `|r| ≥ 1`,
whose series diverges. The tactic `cas` proves these statements when `S` is rational.
-/
syntax (name := casInfiniteSumCommand) "#cas" "[" &"sum" ident term:max "∞" "]" term : command

elab_rules : command
  | `(#cas [sum $k:ident $a:term ∞] $f:term) => InfiniteSum.logInfiniteSum f k a f

end CAS.Command
