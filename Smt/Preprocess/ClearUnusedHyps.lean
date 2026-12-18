/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Preprocess.Basic
public meta import Smt.Preprocess.Basic
public import Lean.Meta.Tactic.Clear
public meta import Lean.Meta.Tactic.Clear
public import Lean.Util.CollectFVars
public meta import Lean.Util.CollectFVars

public meta section

namespace Smt.Preprocess

open Lean

/-- Clear the propositions in the local context that are not hints and that no hint mentions. The
solver never sees them, so the later steps need not process them (e.g., `embedding` would revert and
rewrite them with the free variables they mention), and the final proof does not refer to them, so
Lean's linter reports them as unused. Instances (e.g., `Nonempty α`) are kept for monomorphization
and proof reconstruction. -/
def clearUnusedHyps (mv : MVarId) (hs : Array Expr) : MetaM Result := mv.withContext do
  let used := (← hs.mapM instantiateMVars).foldl Lean.collectFVars {}
  let mut unused := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || used.fvarSet.contains d.fvarId then continue
    if (← Meta.isProp d.type) && (← Meta.isClass? d.type).isNone then
      unused := unused.push d.fvarId
  return { map := {}, hs, mv := ← mv.tryClearMany unused }

end Smt.Preprocess
