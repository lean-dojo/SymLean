/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public meta import Lean.Message

/-!
# The children of a report node, a line each in the InfoView

The details of a `#cas` report (`CAS.Command.InfoView.computationNode`) and the proof evidence of a
report or a question-mark tactic (`CAS.Command.Explanation.render`) are trees of trace nodes whose
children mix trace nodes with plain lines such as `Proposition: …` and `Validation: …`. The InfoView
draws each trace node as a block of its own but puts the other children inline, so two plain
children in a row appear on one line. `leafChildren` makes each plain child a trace node without
children, as `Lean.Meta.Diagnostics` builds the lines of its summaries, so that every line is a
block of its own.

## Main definitions

* `CAS.Command.InfoView.leafChildren`: the children of a trace node, each plain one made a trace
  node of class `CAS` without children.

## Implementation notes

Lean's `msgToInteractiveAux` (`Lean.Widget.InteractiveDiagnostic`) leaves the children of a trace
node unseparated and relies on the client to never put trace nodes on the same line.

The class of a line is `CAS`, a prefix of the class of every node it can be under. The InfoView
shows a node's class only after the part it shares with its parent's, so a line shows an empty
`[]` there, while the text shows `[CAS]`, which also tells a line from a node
(`Site/Tools/sitelean.py` reads it so). A trace node inside another message, such as
`m!"x{node}"`, counts as a plain child.
-/

public meta section

namespace CAS.Command.InfoView

open Lean

/--
The children `children` of a trace node, with each child that is not a trace node made a trace
node of class `CAS` without children, so that each is a line of its own in the InfoView as in the
text. Whether a child is a trace node is read through `withContext`, `withNamingContext`, `tagged`
and `ofOriginatingSyntax` (`MessageData.isTrace`).
-/
def leafChildren (children : Array MessageData) : Array MessageData :=
  children.map fun child ↦ if child.isTrace then child else .trace { cls := `CAS } child #[]

end CAS.Command.InfoView
