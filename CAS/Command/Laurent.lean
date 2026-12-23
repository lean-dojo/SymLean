/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.Laurent
public import CAS.Command.Series
public meta import CAS.Calculus.Laurent
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Laurent series: `#cas [series x a n]` at a pole

`#cas [series x a n] (g / h)`, where the denominator vanishes at `a` to order `m`, prints the
Laurent series of the quotient through `(x - a) ^ n`, with the pole terms
`c₋ₘ (x - a) ^ (-m) + ⋯`, as Mathematica's `Series[g/h, {x, a, n}]` does, and proves

`(fun x ↦ g x / h x - ∑ k, c_k (x - a) ^ k) =o[𝓝[≠] a] fun x ↦ (x - a) ^ n`

with integer powers `k ≥ -m`. A removable singularity, such as `sin x / x` at `0`, gives the
Taylor series of the quotient. Other expressions stay with the Taylor command of
`CAS/Command/Series.lean`, to which the rule here falls back. An order `n > 12` is left to that
command too, which refuses it, and the denominator vanishes to order at most 12.

## Implementation notes

The Taylor coefficients `cN` of `g` through order `n + m` and `cD` of `h` through order `n + 2m`
are exact rationals, computed as for `#cas [series x a n]` itself. We divide the two series in meta
code (`Jet.div`), which solves the triangular system `cN_j = ∑ i ≤ j, cs_i cD_(m + j - i)` for the
Laurent coefficients `cs`. The kernel evaluates both Taylor expansions again (`series_of_jet`) and
decides `laurentCheck` for the division, and `laurent_of_isLittleO` of `CAS/Calculus/Laurent.lean`
turns them into the expansion of the quotient.
-/

public meta section

namespace CAS.Command.Laurent

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Command.SpecialFunctions
open CAS.Command.Series
open CAS.Verified.Expr

/-- `∑ cs_i (x - a) ^ (i - m)` in increasing powers, then the remainder. -/
def render (name : String) (a : ℚ) (cs : List ℚ) (m n : Nat) : String :=
  let shifted := if a < 0 then s!"{name} + {-a}" else s!"{name} - {a}"
  let base := if a = 0 then name else s!"({shifted})"
  let powerOf (k : Nat) : String := if k = 1 then base else s!"{base}^{k}"
  let terms := cs.zipIdx.filterMap fun (c, i) ↦
    if c = 0 then none else
    let negative := decide (c < 0)
    let magnitude := if negative then -c else c
    let text :=
      if i < m then
        let k := m - i
        if magnitude.den = 1 then s!"{magnitude.num}/{powerOf k}"
        else s!"{magnitude.num}/({magnitude.den}*{powerOf k})"
      else if i = m then toString magnitude
      else
        let k := i - m
        if magnitude = 1 then powerOf k else s!"{magnitude}*{powerOf k}"
    some (negative, text)
  let body := match terms with
    | [] => "0"
    | (negative, first) :: rest =>
        rest.foldl (fun total (term : Bool × String) ↦
          total ++ (if term.1 then " - " else " + ") ++ term.2)
          ((if negative then "-" else "") ++ first)
  let remainder := if a = 0 then s!"o({name}^{n})" else s!"o({base}^{n})"
  s!"{body} + {remainder}"

/-- Run `#cas [series x a n] (g / h)` at a zero of `h`. -/
def logLaurent (ref : Syntax) (coordinate : TSyntax `ident) (centre : Syntax) (n : Nat)
    (input : Syntax) : CommandElabM Unit := do
  if n > 12 then throwUnsupportedSyntax
  let a ← parseCentre centre
  let (reified, expr) ← parseUnivariate coordinate input
  let .div num den := expr | throwUnsupportedSyntax
  unless vanishesAt den a do throwUnsupportedSyntax
  let names := reified.names
  let (m, cN, cD) ← withRef input <| liftTermElabM do
    let m ← vanishingOrder "series" names den a
    let cN ← expansion "series" names num a (n + m)
    return (m, cN, ← expansion "series" names den a (n + 2 * m))
  let cs := Jet.div (n + m + 1) cN (cD.drop m)
  let proof ← liftTermElabM do
    let hN ← seriesProof "series" (← quoteVerifiedExpr num) (n + m) a cN
    let hD ← seriesProof "series" (← quoteVerifiedExpr den) (n + 2 * m) a cD
    let partialProof ← mkAppOptM ``laurent_of_isLittleO
      #[none, none, none, some (toExpr m), some (toExpr n), none, none, some (← quoteRats cs),
        some hN, some hD]
    Digits.cleanProof (← withCheck "series" partialProof) (seriesCleanLemmas ++ [``Nat.cast_ofNat,
        ``Nat.cast_zero, ``Nat.cast_one, ``zpow_neg, ``zpow_ofNat, ``zpow_one, ``zpow_zero])
      [``Verified.Expr.univariateEval] (simprocs := true)
  let report ← liftTermElabM do
    evidenceReportMessage #[← CAS.Tactic.Explanation.UncheckedExplanationStep.ofProof
      "Laurent expansion with a little-o remainder" proof]
  let name := renderName coordinate.getId
  let pole := (List.range m).find? (fun i ↦ cs.getD i 0 != 0) |>.map (m - ·)
  logReport ref {
    domain := s!"{name} → {a}, {name} ≠ {a}"
    input := reified.render
    inputType := "scalar ℝ"
    output := render name a cs m n
    outputType := match pole with
      | some k => s!"Laurent series with a pole of order {k}"
      | none => "Taylor series of a removable singularity"
  } #[
    computationNode "Series division" #[
      m!"the denominator vanishes to order {m}; numerator coefficients {cN}, denominator \
        coefficients {cD}"],
    report]

end CAS.Command.Laurent

namespace CAS.Command

open Lean Elab Command

elab_rules : command
  | `(#cas [series $x:ident $a:casSeriesCentre $n:num] $expr:term) =>
      Laurent.logLaurent expr x a n.getNat expr

end CAS.Command
