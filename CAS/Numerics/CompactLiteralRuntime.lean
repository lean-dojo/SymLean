/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/
module

public import Lean.Environment
import Batteries.Linter.Misc

/-!
# Compiled code of compact literals

The runtime part of [CompactLiteral](CompactLiteral.lean): compiled code reads a compact literal
from its definition in the environment that the literal elaborators and native certificate
checks set while they evaluate (`natCompact`, `withLiteralEnv`), and otherwise from its
decimal digits (`natOfLimbs`), once per process.

## Implementation notes

The compiled implementation of a compact literal calls `natCompact` in whatever module the
literal lives, so `natCompact`, `natOfLimbs` and the two references that `natCompactImpl` reads
are ordinary code here, apart from the `meta` elaborator side in CompactLiteral; `initialize`
gives one of each reference per process. For the kernel, `natCompact key limbs` is
`natOfLimbs limbs`. Compiled code runs `natCompactImpl` instead, which looks `key` up in the
environment of `compactLiteralEnv`, then `key` and `limbs` in `compactLiteralCache`, and only then
reads the digits. Comparing `limbs` with the stored digits compares two pointers when they are the
same string in memory, as for every later read of one literal. Nothing checks that the digits agree
with the definition: `mkCompactNatLiteral` writes both from one value, and the kernel reads only
the definition, so a disagreement could mislead only compiled code that runs outside
`withLiteralEnv`, never the kernel.
-/

public section

namespace CAS.Numerics

/-- The natural number whose digits in base `2 ^ 60` are the fields `lo` to `hi - 1` of `s`, each
field `19` decimal characters, least significant field first. A field is read by
`Substring.Raw.toNat?` without allocating a big number, and the fields are joined by shifts. -/
partial def natOfLimbsRange (s : String) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi = lo + 1 then
    ((Substring.Raw.mk s ⟨19 * lo⟩ ⟨19 * hi⟩).toNat?).getD 0
  else
    let mid := (lo + hi) / 2
    (natOfLimbsRange s mid hi <<< (60 * (mid - lo))) ||| natOfLimbsRange s lo mid

/-- The natural number whose digits in base `2 ^ 60` are the `19`-character decimal fields of
`s`, least significant field first. -/
def natOfLimbs (s : String) : Nat :=
  natOfLimbsRange s 0 (s.utf8ByteSize / 19)

/-- The compact literals read so far in this process, by name, each with the digits it was read
from. A name can stand for several literals of one file, since every `example` and every `#eval`
starts its auxiliary names again, so a value counts only for equal digits. -/
initialize compactLiteralCache : IO.Ref (Std.HashMap Lean.Name (String × Nat)) ← IO.mkRef {}

/-- For each thread, the environment of the literal elaborator or native certificate check that it
runs: compiled code reads a compact literal from its definition there (`natCompact`). -/
initialize compactLiteralEnv : IO.Ref (Std.HashMap UInt64 Lean.Environment) ← IO.mkRef {}

/-- The value of the literal definition `key`: its body in the environment that `compactLiteralEnv`
has for the running thread, if it is there, otherwise `natOfLimbs limbs` (computed once per
process, on a thread of its own so that its allocations do not count against the heartbeats of the
elaboration that asked for it). -/
unsafe def natCompactImpl (key : Lean.Name) (limbs : String) : Nat :=
  unsafeBaseIO do
    if let some env := (← compactLiteralEnv.get).get? (← IO.getTID) then
      if let some (.defnInfo info) := env.find? key then
        if let some v := info.value.nat? <|> info.value.rawNatLit? then
          return v
    if let some (digits, v) := (← compactLiteralCache.get).get? key then
      if digits = limbs then
        return v
    let v := (Task.spawn (prio := .dedicated) fun _ ↦ natOfLimbs limbs).get
    compactLiteralCache.modify (·.insert key (limbs, v))
    return v

/-- The compiled value of the literal definition `key`, `natOfLimbs limbs`; see `natCompactImpl`.
The kernel unfolds this to `natOfLimbs limbs`; only the compiled implementation reads `key`. -/
@[implemented_by natCompactImpl, nolint unusedArguments]
def natCompact (key : Lean.Name) (limbs : String) : Nat :=
  natOfLimbs limbs

end CAS.Numerics
