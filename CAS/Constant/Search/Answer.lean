/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Answer
public meta import CAS.Constant.Answer
public meta import CAS.Constant.Search.Zero
public meta import CAS.Command.Digits

/-!
# The answer search for closed real expressions

`Search.answer` answers the sign question of a closed expression `e` (`CAS.Constant.Answer`). The
first rounds of the sign search run, then the zero search, then the remaining rounds (`signOrZero`),
and the first certificate is the answer. When both fail, the search looks for the innermost
degenerate node of `e`, the nodes inside it first (`nodes`): a quotient whose divisor is `0`, a
logarithm whose argument is `0` or negative, a square root whose radicand is not positive, a real
power with an integer exponent (`evalRat?`) and a base not certified positive, or a real power whose
exponent is `0`, or whose base is `0` and exponent is not (`rewriteAt`). The signs of the guards are
answers themselves, found by the same search with one rewrite less. The node is replaced by its
value everywhere in `e` (`Verified.Expr.replaceSubterm`) and the search goes on with the rewritten
expression, with one rewrite for each degenerate node and guards at most `maxRewrites` rewrites
deep. A degenerate expression that the first two searches already answer is not rewritten, so their
certificates and reports do not change.

The search runs outside the kernel and is untrusted: `answerProof` has the kernel decide the
check of the answer (`Answer.check`), and `Answer.pos`, `Answer.neg` or `Answer.eval_eq_zero`
gives the theorem. A plain sign or zero certificate keeps its own proof (`signProof`,
`zeroProof`).
-/

public meta section

namespace CAS.Constant.Search

open Lean Meta
open CAS.Continuum

/-- The rewrite of a node, if it is degenerate, with the answers of the guards of its premises, from
`guard`, which gives the answer of an expression or `none`. An unused premise repeats the other
one, and `rpowInt`, which reads none, takes `Answer.unread` and applies when `guard` gives the base
no answer or one that is not positive. -/
def rewriteAt (guard : Verified.Expr (Fin 0) → CoreM (Option Answer)) :
    Verified.Expr (Fin 0) → CoreM (Option (Rewrite × Answer × Answer))
  | .div _ b => return (← guard b).bind fun a ↦
    if a.result = .zero then some (.divZero, a, a) else none
  | .log b => return (← guard b).bind fun a ↦
    match a.result with
    | .zero => some (.logZero, a, a)
    | .neg => some (.logNeg, a, a)
    | .pos => none
  | .sqrt b => return (← guard b).bind fun a ↦
    if a.result = .pos then none else some (.sqrtNonpos, a, a)
  | .rpow b c => do
    if ((Verified.Expr.evalRat? Fin.elim0 c).map (·.den)) == some 1 then
      if (← guard b).any (·.result = .pos) then return none
      return some (.rpowInt, .unread, .unread)
    let some exponent ← guard c | return none
    if exponent.result = .zero then return some (.rpowZeroExp, exponent, exponent)
    return (← guard b).bind fun a ↦
      if a.result = .zero then some (.rpowZeroBase, a, exponent) else none
  | _ => return none

/-- The largest depth of the guards of a search: an answer of a guard has rewrites whose guards
have one rewrite less. -/
def maxRewrites : ℕ := 4

/-- The answer `Answer.point` when the first round of the ladder encloses `expr` in `[0, 0]`. The
interval evaluator does so at every precision for a value such as `sin 0` or `arccos 1`, whose
argument is a point where the function is computed exactly. -/
def point? (expr : Verified.Expr (Fin 0)) : Option Answer :=
  some (.point (ladder 0)) |>.filter (·.check expr)

/-- The answer of the sign question of `expr`, with guards at most `fuel` rewrites deep and a chain
of at most `chain` rewrites: the enclosure `[0, 0]` (`point?`), else the sign certificate of the
sign search, else the zero certificate of the zero search, else the rewrite of the first degenerate
node of `nodes expr` (`rewriteAt`) with the answer of the rewritten expression, or `none`. A rewrite
removes a degenerate node, except `rpowInt` with a negative exponent, which leaves the division
`1 / b ^ n`, degenerate when `b = 0`; the default `chain` is the number of nodes. With `searched`,
the caller has run the sign and the zero search on `expr` without an answer, and the search starts
with the rewrites. -/
def answer (maxBits fuel : ℕ) (expr : Verified.Expr (Fin 0)) (searched : Bool := false)
    (chain : ℕ := (nodes expr).length) : CoreM (Option Answer) := do
  if let some a := point? expr then return some a
  unless searched do
    match ← signOrZero expr maxBits (zero expr maxBits) with
    | (.decided _ c, _) => return some (.sign c)
    | (.oversized .., _) => return none
    | (_, some (.ok c)) => return some (.zero c)
    | _ => pure ()
  match fuel, chain with
  | 0, _ | _, 0 => return none
  | fuel + 1, chain + 1 =>
    for node in nodes expr do
      let some (kind, premise, premise') ← rewriteAt (fun g ↦ answer maxBits fuel g) node | continue
      let some value := kind.apply node | continue
      let rest ← answer maxBits (fuel + 1) (Verified.Expr.replaceSubterm node value expr)
        (chain := chain)
      return rest.map (.rewrite kind node premise premise')
    return none
termination_by (fuel, chain)

/-- The precisions of the certificates of an answer. -/
def answerPrecisions : Answer → List DigitsEval.Precision
  | .sign c => [c.precision]
  | .zero c => precisions c
  | .point p => [p]
  | .rewrite _ _ premise premise' rest =>
    answerPrecisions premise ++ answerPrecisions premise' ++ answerPrecisions rest

deriving instance ToExpr for Rewrite

/-- The kernel term of an answer. -/
def quoteAnswer : Answer → MetaM Lean.Expr
  | .sign c => return mkApp (mkConst ``Answer.sign) (toExpr c)
  | .zero c => return mkApp (mkConst ``Answer.zero) (← quoteZeroCert c)
  | .point p => return mkApp (mkConst ``Answer.point) (toExpr p)
  | .rewrite kind node premise premise' rest =>
    return mkApp5 (mkConst ``Answer.rewrite) (toExpr kind) (← Command.quoteVerifiedExpr node)
      (← quoteAnswer premise) (← quoteAnswer premise') (← quoteAnswer rest)

/-- The theorem of an answer: `SignCert.pos` or `SignCert.neg` for a sign certificate,
`ZeroCert.eval_eq_zero` for a zero certificate, and `Answer.pos`, `Answer.neg` or
`Answer.eval_eq_zero` for an enclosure `[0, 0]` or a rewrite, as its result says. -/
def theoremOf : Answer → Name
  | .sign c => if 0 < c.lo then ``SignCert.pos else ``SignCert.neg
  | .zero _ => ``ZeroCert.eval_eq_zero
  | a => match a.result with
    | .pos => ``Answer.pos
    | .neg => ``Answer.neg
    | .zero => ``Answer.eval_eq_zero

/-- The proof of `0 < expr.eval Fin.elim0`, `expr.eval Fin.elim0 < 0` or `expr.eval Fin.elim0 = 0`,
as the answer `a` says, for the quoted closed expression `expr`: `signProof` or `zeroProof` for a
certificate, and otherwise `Answer.pos`, `Answer.neg` or `Answer.eval_eq_zero` applied to the
kernel's decision of `a.check expr = true`, with the recursion depth of
`Command.Digits.withSeriesRecDepth` at the largest precision of `a`. -/
def answerProof (expr : Lean.Expr) (a : Answer) : MetaM Lean.Expr := do
  match a with
  | .sign c => signProof expr c
  | .zero c => zeroProof expr c
  | _ =>
    let answer ← quoteAnswer a
    let check ← mkEq (mkApp2 (mkConst ``Answer.check) answer expr) (mkConst ``Bool.true)
    let partialProof := mkApp3 (mkConst (theoremOf a)) answer expr
      (← decideAt (answerPrecisions a) check)
    let .forallE _ side _ _ ← whnfR (← inferType partialProof)
      | throwError "sign: unexpected answer theorem shape"
    return mkApp partialProof (← mkDecideProof side)

/-- The rewrites of an answer, outermost first, with their nodes. -/
def rewrites : Answer → List (Rewrite × Verified.Expr (Fin 0))
  | .rewrite kind node _ _ rest => (kind, node) :: rewrites rest
  | _ => []

/-- The certificate that ends the rewrites of an answer. -/
def final : Answer → Answer
  | .rewrite _ _ _ _ rest => final rest
  | a => a

/-- The Mathlib lemma that gives the value of the rewrite. -/
def lemmaOf : Rewrite → Name
  | .divZero => ``div_zero
  | .logZero => ``Real.log_zero
  | .logNeg => ``Real.log_neg_eq_log
  | .sqrtNonpos => ``Real.sqrt_eq_zero_of_nonpos
  | .rpowInt => ``Real.rpow_intCast
  | .rpowZeroBase => ``Real.zero_rpow
  | .rpowZeroExp => ``Real.rpow_zero

/-- A closed expression in real notation, as `Command.Digits.cleanProof` writes statements, with
the types of the numerals when `numericTypes` holds. -/
def render (x : Verified.Expr (Fin 0)) (numericTypes : Bool) : MetaM String := do
  let elim := mkApp (mkConst ``Fin.elim0 [1]) (mkConst ``Real)
  let value ← mkAppM ``Verified.Expr.eval #[elim, ← Command.quoteVerifiedExpr x]
  let context ← Simp.mkContext {} (simpTheorems := #[← Command.Digits.cleanSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp value context #[]
  return toString (← withOptions (pp.numericTypes.set · numericTypes) (ppExpr result.expr))

/-- Rewrites with their nodes, such as those of an answer (`rewrites`), as the reports give them,
as in `log (√2 * √2 - 2) = 0 (Real.log_zero)`, with the types of the numerals for `rpowInt`, whose
two sides print alike without them. -/
def renderRewrites (rewrites : List (Rewrite × Verified.Expr (Fin 0))) : MetaM String := do
  let parts ← rewrites.mapM fun (kind, node) ↦ do
    let value := (kind.apply node).getD node
    let typed := kind == .rpowInt
    return s!"{← render node typed} = {← render value typed} ({lemmaOf kind})"
  return ", ".intercalate parts

end CAS.Constant.Search
