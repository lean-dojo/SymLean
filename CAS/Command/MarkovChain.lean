/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Expectation
public import CAS.Command.MarkovSolver
public meta import CAS.Command.Expectation
public meta import CAS.Command.MarkovSolver

/-!
# Finite Markov chains: `#cas [stationary]`, `[hittingProbability A]` and `[hittingTime A]`

The commands read a transition matrix, in which the entry in the row `i` and the column `j` is the
probability to go from the state `i` to the state `j`. For `stationary` it can also be a matrix of
rates. The states are the numbers `0, …, n - 1`, and the entries can contain parameters. The answers
and their proofs come from `CAS.Command.MarkovSolver`.

## Main definitions

* `logStationary`: the stationary distributions with the limit of the powers.
* `logHitting`: the probability to reach a set of states, or the expected time until then.
-/

public meta section

namespace CAS.Command.MarkovChain

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Command.Expectation (Unmet withConditions realTermOver namesOf readAssumption)
open CAS.Command.LinearAlgebra (matrixRows)

/-- The output of a command for a chain: the summary without the domain, the input and the
conditions, and the theorems. -/
structure Output where
  /-- The summary. -/
  summary : ReportSummary
  /-- The theorems. -/
  results : Array Result
  /-- What the search found and no theorem states. -/
  computed : Array MessageData := #[]
  deriving Inhabited

/-- Read the assumptions and the matrix, run `action` under the conditions that it needs, and print
the report. -/
def logChain (mode : String) (ref : Syntax) (clauses : Array (TSyntax `term))
    (input : TSyntax `term) (action : {N : ℕ} → Chain N → MetaM Output) : CommandElabM Unit := do
  let rows := (← matrixRows input).map (·.map fun entry ↦ (⟨entry⟩ : TSyntax `term))
  let assumptions := (← clauses.mapM (readAssumption mode)).flatten
  let mut parameters : Array Name := #[]
  for entry in rows.flatten ++ assumptions.flatMap fun (_, a, b) ↦ #[a, b] do
    for name in ← namesOf entry do
      unless parameters.contains name do parameters := parameters.push name
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let term := realTermOver #[]
    withLocalDeclsD (parameters.map (·, fun _ ↦ (pure real : TermElabM Lean.Expr)))
      fun parameterVariables ↦ do
    let facts ← assumptions.mapM fun (relation, a, b) ↦ do
      return (← mkFreshUserName `h, ← mkAppM relation #[← term a, ← term b])
    withLocalDeclsDND facts fun facts ↦ do
    let entries ← rows.mapM (·.mapM term)
    let matrix ← matrixLiteral entries (entries[0]?.getD #[]).size
    let run (unmet : Unmet) : MetaM Output := withChain unmet matrix entries action
    let finish (hypotheses : Array Lean.Expr) (output : Output) :
        MetaM (Lean.Expr × ReportSummary × Array MessageData) := do
      let binders := parameterVariables ++ facts ++ hypotheses
      let steps ← output.results.mapM fun result ↦ do
        let proposition ← instantiateMVars (← inferType result.proof)
        let proposition ← mkForallFVars binders (← Core.betaReduce proposition)
        return ({
          label := result.label, proposition
          proof := ← mkExpectedTypeHint (← mkLambdaFVars binders result.proof) proposition
          theoremName? := some result.theoremName } : UncheckedExplanationStep)
      let report ← evidenceReportMessage steps
      let conditions ← (facts ++ hypotheses).mapM fun h ↦ do renderProp (← inferType h)
      let summary := { output.summary with
        domain := if parameters.isEmpty then "ℝ" else s!"{renderNames parameters.toList} ∈ ℝ"
        input := surfaceText input
        inputType := s!"Markov chain with {countText entries.size "state"}"
        conditions? := if conditions.isEmpty then none
          else some (", ".intercalate conditions.toList) }
      let some first := steps[0]? | throwError "internal error: no theorem"
      let computed := if output.computed.isEmpty then #[] else
        #[computationNode "Computed, not proved" output.computed]
      return (first.proposition, summary, computed.push report)
    try withConditions run finish
    catch error => throwErrorAt input "{mode}: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

/-- The text of a vector. -/
private def vectorText (entries : Array Lean.Expr) : MetaM String :=
  return s!"![{", ".intercalate (← entries.mapM renderTerm).toList}]"

/-- The text of a matrix. -/
private def matrixText (rows : Array (Array Lean.Expr)) : MetaM String := do
  let rows ← rows.mapM fun row ↦ return ", ".intercalate (← row.mapM renderTerm).toList
  return s!"!![{"; ".intercalate rows.toList}]"

/-- Run `#cas [stationary, …] P`. -/
def logStationary (ref : Syntax) (clauses : Array (TSyntax `term)) (input : TSyntax `term) :
    CommandElabM Unit :=
  logChain "stationary" ref clauses input fun chain ↦ do
    let answer ← chain.stationary
    let n := chain.size
    let single := answer.classes.size = 1
    let classes := ", ".intercalate (answer.classes.map (setText n ·.mask)).toList
    let periods := if chain.rates then #[] else answer.classes.filter (·.period > 1)
    let mut computed : Array MessageData := #[]
    unless single && answer.transient = 0 do
      computed := computed.push m!"Closed classes: {classes}"
      if answer.transient ≠ 0 then
        computed := computed.push m!"Other states: {setText n answer.transient}"
    unless periods.isEmpty do
      computed := computed.push m!"Period: {", ".intercalate (periods.map fun c ↦
        if single then toString c.period else s!"{c.period} for {setText n c.mask}").toList}"
    let mut further := #[]
    unless single do
      further := further.push ("All stationary distributions", "the convex combinations of these")
      unless chain.rates do
        further := further.push (s!"Probabilities to reach {classes}",
          ← matrixText answer.probabilities)
    let limit ← if single then pure "the matrix with this distribution in every row"
      else if chain.rates then
        pure s!"H * Q, where Q has the distributions as rows and H = {← matrixText
          answer.probabilities}"
      else pure "H * Q, where H is the matrix of these probabilities and Q has the distributions \
        as rows"
    further := further.push ("Long run", if chain.rates then s!"exp (t • G) tends to {limit}"
      else if periods.isEmpty then s!"P ^ n tends to {limit}"
      else s!"P ^ n has no limit, and the average of P ^ 0, …, P ^ (n - 1) tends to {limit}")
    let texts ← answer.distributions.mapM vectorText
    let summary : ReportSummary := {
      domain := "", input := "", inputType := ""
      output := ", ".intercalate texts.toList
      outputType := if single then "stationary distribution" else "stationary distributions"
      furtherResults := further }
    return { summary, results := answer.results, computed }

/-- The states of a set `{i, j, …}`, which can be empty, or of one numeral. -/
private def readStates (mode : String) (n : ℕ) (states : TSyntax `term) : CommandElabM ℕ := do
  let text := (surfaceText states).trimAscii.toString
  let inner := if text.startsWith "{" && text.endsWith "}" then
    ((text.drop 1).dropEnd 1).toString else text
  let mut mask := 0
  if inner.trimAscii.isEmpty || text == "∅" then return mask
  for state in inner.splitOn "," do
    let some i := state.trimAscii.toString.toNat?
      | throwErrorAt states "{mode}: expected states, such as {"{0, 2}"}, and not {text}"
    unless i < n do
      throwErrorAt states "{mode}: there is no state {i}, the states are the numbers from 0 to \
        {n - 1}"
    mask := mask ||| 1 <<< i
  return mask

/-- Run `#cas [hittingProbability A, …] P`, or `#cas [hittingTime A, …] P` when `time` is true. -/
def logHitting (time : Bool) (ref : Syntax) (states : TSyntax `term)
    (clauses : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  let mode := if time then "hittingTime" else "hittingProbability"
  let size := (← matrixRows input).size
  let target ← readStates mode size states
  logChain mode ref clauses input fun chain ↦ do
    let set ← setLiteral size target
    let answer ← if time then chain.hittingTime target set else chain.hittingProbability target set
    let texts ← answer.values.mapM fun value? ↦ match value? with
      | some value => renderTerm value
      | none => pure "∞"
    let summary : ReportSummary := {
      domain := "", input := "", inputType := ""
      output := s!"![{", ".intercalate texts.toList}]"
      outputType := if time then "expected number of steps, for each first state"
        else "probability, for each first state"
      furtherResults := #[] }
    return { summary, results := #[answer.result] }

end CAS.Command.MarkovChain

namespace CAS.Command

open Lean Elab Command

/-- `#cas [stationary] P` gives the stationary distributions of the finite Markov chain with the
transition matrix `P`, and what its powers do in the long run. The entry in the row `i` and the
column `j` is the probability to go from the state `i` to the state `j`, and the states are the
numbers from `0`. The matrix is `!![a, b; c, d]` or `[[a, b], [c, d]]`. Further parts of the
brackets, as in `[stationary, 0 < a]`, are assumptions on parameters in the entries.

When the rows have the sum `0`, the matrix is the rate matrix `G` of a chain in continuous time: the
entry in the row `i` and the column `j` is the rate at which the chain goes from `i` to `j`.

## Theorem
For a chain with one closed class of states the report proves `0 ≤ π i` for all `i`, and
`q ᵥ* P = q ∧ ∑ i, q i = 1 ↔ q = π` for every vector `q`
(`CAS.Probability.Markov.IsLongRun.nonneg_and_iff`). When the class isn't periodic, it also proves
that every row of `P ^ n` tends to `π` (`tendsto_pow_of_stationary`), and that for every random
process with these transition probabilities the distribution of `X n` tends to `π`
(`tendsto_real_of_stationary`). When it is periodic, `P ^ n` has no limit
(`Pattern.not_tendsto_pow`), and the average of `P ^ 0, …, P ^ (n - 1)` tends to the same matrix.

With several closed classes each printed vector is the distribution of one class. The stationary
distributions are their convex combinations, and all vectors with `q ᵥ* P = q` are their
combinations (`IsLongRun.nonneg_and_iff_exists`). The distributions are the rows of a matrix `Q`,
and `P ^ n` or the average tends to `H * Q`, where `H i c` is the probability to reach the class `c`
from the state `i`. The report proves this for the printed columns of `H`, one class at a time
(`hittingProbability_eq`). When no class is periodic, the distribution of `X n` for a process that
starts in `i` tends to the row `i` of `H * Q` (`IsLongRun.tendsto_real`). That the printed sets are
all closed classes, and the periods, are computed and not proved; the details show them under
"Computed, not proved".

For a rate matrix with one closed class the report proves `q ᵥ* G = 0 ∧ ∑ i, q i = 1 ↔ q = π`
(`CAS.Probability.Markov.rates_nonneg_and_iff`), that every row of `exp (t • G)` tends to `π`
(`tendsto_exp_of_stationary`), and that every solution of `p' = p ᵥ* G` with the sum `1` tends to
`π` (`tendsto_of_hasDerivAt_of_stationary`). With several classes it proves the statement about
convex combinations with `q ᵥ* G = 0` (`rates_nonneg_and_iff_exists`) and that `exp (t • G)` tends
to `H * Q` (`IsLongRun.tendsto_exp`).

## Conditions and limits
Every entry has to be zero or positive for all values of the parameters. A condition for this that
the assumptions don't give is printed under `Conditions`. A parameter for which an entry is zero is
another chain, so the conditions are strict, such as `0 < a` and `a < 1`. The entries are rational
functions of the parameters and of real numbers such as `sqrt 2`, and all rows have the sum `1`, or
all have the sum `0`.

## Options
None.

## Examples
```lean
#cas [stationary] !![1 - a, a; b, 1 - b]
```
```output
Output (stationary distribution): ![b/(a + b), a/(a + b)]
Long run: P ^ n tends to the matrix with this distribution in every row
Conditions: a < 1, 0 < a, 0 < b, b < 1
```
```lean
#cas [stationary] !![1/2, 1/4, 1/4; 0, 1, 0; 0, 0, 1]
```
```output
Output (stationary distributions): ![0, 1, 0], ![0, 0, 1]
All stationary distributions: the convex combinations of these
Probabilities to reach {1}, {2}: !![1/2, 1/2; 1, 0; 0, 1]
```
A queue in continuous time, where at most two customers arrive at the rate `l` and leave at the
rate `m`:
```lean
#cas [stationary] !![-l, l, 0; m, -m - l, l; 0, m, -m]
```
```output
Output (stationary distribution): ![m^2/(l^2 + m*l + m^2), l*m/(l^2 + m*l + m^2),
l^2/(l^2 + m*l + m^2)]
Long run: exp (t • G) tends to the matrix with this distribution in every row
Conditions: 0 < l, 0 < m
```

## In a proof
```lean
open Filter Topology in
theorem powers_tendsto : Tendsto (fun n : ℕ ↦ !![(1 / 2 : ℝ), 1 / 2; 1 / 3, 2 / 3] ^ n) atTop
    (𝓝 !![2 / 5, 3 / 5; 2 / 5, 3 / 5]) := by
  cas
```

## See also
Mathematica `StationaryDistribution` and `MarkovProcessProperties`. The modes
`hittingProbability` and `hittingTime` for the way to a set of states, `matrixPower` for a fixed
power, and `eigenvalues`.

## Possible issues
```lean
#cas [stationary] !![1/2, 1; 1/2, 0]
```
```output
stationary: the row 0 has the sum 3/2, and the rows of a transition matrix have the sum 1
The columns have sum 1: here the entry in the row i and the column j is the probability to go
from i to j, so use the transposed matrix
```
-/
syntax (name := casStationaryCommand)
  "#cas" "[" &"stationary" ("," term)* "]" term : command

elab_rules : command
  | `(#cas [stationary $[, $clauses:term]*] $input:term) => do
      MarkovChain.logStationary (← getRef) clauses input

/-- `#cas [hittingProbability A] P` gives the probability that a finite Markov chain with the
transition matrix `P` is ever in one of the states of `A`, for each first state. The set is
`{i, j}`, `{}` or one state `i`, and the states are the numbers from `0`. The matrix and the
assumptions on parameters, as in `[hittingProbability {3}, 0 < p]`, are those of
`#cas [stationary]`.

## Theorem
For every random process `X` that is a Markov chain with this matrix
(`CAS.Probability.Markov.IsMarkovChain P X μ`) and starts in the state `i` with probability `1`,
the report proves `μ.real {ω | ∃ n, X n ω ∈ A} = h i`, where `h` is the printed vector
(`CAS.Probability.Markov.hittingProbability_eq`). The vector is `1` in `A` and `0` in the states
that can't reach `A`, and in every other state `h i = (P *ᵥ h) i`. In `A` this equation can fail.
Such a process exists for every transition matrix and every first state (`exists_isMarkovChain`).

## Conditions and limits
Those of `#cas [stationary]` for a matrix whose rows have the sum `1`. A rate matrix is refused.

## Options
None.

## Examples
A player with 1 or 2 coins plays until there are 0 or 3, and wins a coin with probability `p`:
```lean
#cas [hittingProbability {3}] !![1, 0, 0, 0; 1 - p, 0, p, 0; 0, 1 - p, 0, p; 0, 0, 0, 1]
```
```output
Output (probability, for each first state): ![0, p^2/(p^2 + 1 - p), p/(p^2 + 1 - p), 1]
Conditions: p < 1, 0 < p
```

## In a proof
```lean
open MeasureTheory CAS.Probability.Markov in
theorem ruin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1) : μ.real {ω | ∃ n, X n ω = 2} = 1 / 2 := by
  cas
```

## See also
Mathematica `FirstPassageTimeDistribution`. The modes `hittingTime` for the expected time,
`stationary` for the long run, and `probability` for random variables.

## Possible issues
```lean
#cas [hittingProbability {2}] !![1/2, 1/2; 1/3, 2/3]
```
```output
hittingProbability: there is no state 2, the states are the numbers from 0 to 1
```
-/
syntax (name := casHittingProbabilityCommand)
  "#cas" "[" &"hittingProbability" term ("," term)* "]" term : command

elab_rules : command
  | `(#cas [hittingProbability $states:term $[, $clauses:term]*] $input:term) => do
      MarkovChain.logHitting false (← getRef) states clauses input

/-- `#cas [hittingTime A] P` gives the expected number of steps until a finite Markov chain with the
transition matrix `P` is in one of the states of `A`, for each first state. It is `∞` for a first
state from which the chain misses `A` with positive probability. The set is `{i, j}`, `{}` or one
state `i`, and the states are the numbers from `0`. The matrix and the assumptions on parameters, as
in `[hittingTime {3}, 0 < p]`, are those of `#cas [stationary]`.

## Theorem
For every random process `X` that is a Markov chain with this matrix
(`CAS.Probability.Markov.IsMarkovChain P X μ`) and starts in the state `i` with probability `1`,
the report proves `∫⁻ ω, hittingTime A (X · ω) ∂μ = t i`
(`CAS.Probability.Markov.hittingTime_eq`). The integral has values in `ℝ≥0∞`, so the theorem also
says when the expected time is infinite. `hittingTime A x` is the first `n` with `x n ∈ A`, and `⊤`
when there is none.

## Conditions and limits
Those of `#cas [stationary]` for a matrix whose rows have the sum `1`. A rate matrix is refused.

## Options
None.

## Examples
Tosses of a coin until heads comes twice in a row. The state is the number of heads at the end:
```lean
#cas [hittingTime {2}, 0 < p, p < 1] !![1 - p, p, 0; 1 - p, 0, p; 0, 0, 1]
```
```output
Output (expected number of steps, for each first state): ![(p + 1)/p^2, 1/p^2, 0]
```

## In a proof
```lean
open MeasureTheory CAS.Probability.Markov in
theorem two_heads {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) : ∫⁻ ω, (hittingTime {2} (X · ω) : ENNReal) ∂μ = 6 := by
  cas
```

## See also
Mathematica `FirstPassageTimeDistribution` with `Mean`. The modes `hittingProbability`, `stationary`
and `expectation`.

## Possible issues
A set that the chain can miss gives infinite times:
```lean
#cas [hittingTime {2}] !![1, 0, 0; 1/2, 0, 1/2; 0, 0, 1]
```
```output
Output (expected number of steps, for each first state): ![∞, ∞, 0]
```
-/
syntax (name := casHittingTimeCommand)
  "#cas" "[" &"hittingTime" term ("," term)* "]" term : command

elab_rules : command
  | `(#cas [hittingTime $states:term $[, $clauses:term]*] $input:term) => do
      MarkovChain.logHitting true (← getRef) states clauses input

end CAS.Command
