+++
id = "tactics"
kind = "guide"
title = "Tactics"
summary = "The tactics: `cas` for identities, calculus and limits, `cega` for numerical bounds, `cas_nf` for normal forms, and the options that tune them."
related_guides = ["certificates", "calculus", "numerics"]
tutorials = ["proving", "trust"]
+++

The calculator is only half of SymLean. The same calculations that `#cas` prints also close goals: you state the goal in Mathlib’s terms, and the tactic finds a proof that the kernel checks. If no route works, the goal stays as it was, and the message says what was tried.

::: commands
### Closing goals
- cas
- cas-using
- cega
- cega-using
### Asking for the call to keep
- cas-query
- cega-query
### Rewriting
- cas_nf
### Settings
- options
:::

Here is one of each. `cas` proves a derivative, and `cega` proves a numerical bound:

```lean
example (x : ℝ) : deriv (fun x ↦ x ^ 2 * Real.sin x) x = 2 * x * Real.sin x + x ^ 2 * Real.cos x := by
  cas

example : Real.sqrt 2 ≤ 1.415 := by
  cega
```

`cas` also compares closed constants. An order or an equality between two of them goes through the sign and zero searches of [[sign]], and a rounding `Model.roundReal fmt mode x = Model.ofNatBits w` through the search of [[round]]. Here the two sides differ by less than $10^{-12}$:

```lean
example : Real.exp (Real.pi * Real.sqrt 163) < 640320 ^ 3 + 744 := by
  cas
```

This is also where a failure can say more than a refusal. When the certified sign contradicts the goal and the context holds nothing but local definitions, `cas` says that the goal is false and shows the statement it proved, as the last example of [[sign]] does. A hypothesis might prove the goal, so with one in the context the route only fails and `cas` goes on.
