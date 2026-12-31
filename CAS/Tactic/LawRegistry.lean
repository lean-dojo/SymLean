/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public meta import Lean.Attributes
public meta import Lean.Meta.Basic
public import Lean.Attributes

/-!
# The laws that the commands for random variables know

A theorem with the attribute `@[cas_law]` says something about a law. The commands and the `cas`
routes for expectations and probabilities try the theorems in the order of their registration, so
that a law of another library needs theorems and no code. The conclusion is one of

* `CAS.Probability.HasMoments μ w c M d`, where `w` is a weight: `fun _ ↦ 1`,
  `fun x ↦ exp (t * x)`, `fun x ↦ x ^ s`, `fun x ↦ x ^ s * exp (t * x)`,
  `fun x ↦ x ^ s * (1 - x) ^ u`, or a variable;
* `∀ᵐ x ∂μ, p x`, for the sign conditions that the powers of `x` need;
* `CAS.Probability.HasTail μ x b c`, for the probabilities of the values below `x` and of the
  others;
* `CAS.Probability.HasMass μ {x} v`, for the probability of one value;
* `CAS.Probability.HasQuantile μ p x`, for the quantile at the level `p`;
* `CAS.Probability.IncreasesTo μ x`, for a number `x` that is the quantile at the level `P(X ≤ x)`;
* `MeasureTheory.NullSingletonClass μ`, for a law without atoms.

The other explicit arguments of the theorem are the conditions on its parameters.
-/

public meta section

namespace CAS.Tactic.LawRegistry

open Lean Meta

/-- The registered theorems, in the order of their registration. -/
initialize registry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun states ↦ states.foldl (· ++ ·) #[]
    addEntryFn := Array.push }

/-- The predicates of the registered theorems. -/
def conclusions : Array Name := #[`CAS.Probability.HasMoments, `Filter.Eventually,
  `CAS.Probability.HasTail, `CAS.Probability.HasMass, `CAS.Probability.HasQuantile,
  `CAS.Probability.IncreasesTo, `MeasureTheory.NullSingletonClass]

/-- Register a theorem about a law. -/
syntax (name := casLawAttr) "cas_law" : attr

initialize registerBuiltinAttribute {
  name := `casLawAttr
  descr := "a theorem about a law for `#cas [expectation]` and `#cas [probability]`"
  applicationTime := .afterTypeChecking
  add := fun declaration _ kind ↦ do
    unless kind == .global do throwAttrMustBeGlobal `cas_law kind
    let some head := (← getConstInfo declaration).type.getForallBody.getAppFn.constName?
      | throwError "`cas_law` needs a theorem"
    unless conclusions.contains head do
      throwError "`cas_law` needs a theorem whose conclusion is one of \
        {", ".intercalate (conclusions.map toString).toList}"
    modifyEnv fun env ↦ registry.addEntry env declaration
}

/-- The registered theorems whose conclusion is an application of `head`. -/
def theorems (head : Name) : CoreM (Array Name) := do
  let env ← getEnv
  (registry.getState env).filterM fun name ↦
    return (← getConstInfo name).type.getForallBody.getAppFn.constName? == some head

end CAS.Tactic.LawRegistry
