/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

import all Mathlib.Basic.Real.Basic

/-!
# Compatibility: the operations of `ℝ` stay irreducible

The ten private operations of `Mathlib.Basic.Real.Basic`, marked `@[irreducible]` for the files
that import `CAS.Irreducible`, which explains why. Naming private declarations of Mathlib takes a
module with `import all`. It is a module that a file outside the module system imports through
`CAS.Irreducible`, and no module of SymLean imports it.
-/

set_option allowUnsafeReducibility true in
attribute [irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv' Real.lt Real.le
  Real.sup Real.inf
