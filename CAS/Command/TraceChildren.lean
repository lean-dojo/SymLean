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
children mix trace nodes with plain lines such as `Proposition: …` and `Validation: …`. Lean's text
formatter puts every child of a trace node on a line of its own, but the InfoView doesn't: it draws
each trace node as a block and puts the other children inline, so two plain children in a row
appear on one line. `joinPlainChildren` joins each such run into one child with its lines
separated by newlines, which the InfoView keeps. The text is the same, since the text formatter
separates the children with newlines as well.

## Main definitions

* `CAS.Command.InfoView.joinPlainChildren`: the children of a trace node, with each run of plain
  children joined into one.

## Implementation notes

Lean's `msgToInteractiveAux` (`Lean.Widget.InteractiveDiagnostic`) leaves the children of a trace
node unseparated and relies on the client to never put trace nodes on the same line.
`msgToInteractive` formats each child on its own, indenting only the lines after a newline, so the
first line of a joined run starts at the left edge, while its later lines are indented like the
trace nodes beside it. Lining up the first line as well would change the text.

The InfoView shows the children of a node in blocks of `maxTraceChildren`, with the rest under a
node `N more entries...`. A joined run counts as one child there, so its lines are all shown.
-/

public meta section

namespace CAS.Command.InfoView

open Lean

/--
The children `children` of a trace node, with each run of consecutive children that are not trace
nodes joined into one child, its lines separated by newlines, so that each line is on a line of
its own in the InfoView as in the text. Whether a child is a trace node is read through
`withContext`, `withNamingContext`, `tagged` and `ofOriginatingSyntax` (`MessageData.isTrace`); a
trace node inside any other message, such as `m!"x{node}"`, counts as plain. The text formatter
separates the children of a trace node with newlines too, so the node's text doesn't change.
-/
def joinPlainChildren (children : Array MessageData) : Array MessageData :=
  (children.toList.splitBy fun a b ↦ !a.isTrace && !b.isTrace).toArray.map
    (MessageData.joinSep · "\n")

end CAS.Command.InfoView
