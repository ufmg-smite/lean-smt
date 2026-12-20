module

public import Lean
public meta import Lean

@[expose] public section

theorem Eq.same_root (hac : a = c) (hbc : b = c) : a = b := hac ▸ hbc ▸ rfl

public meta section

namespace Lean.Meta.AC

open Lean.Elab.Tactic

/-! ### Normalizing both sides in one context

Core's `buildNormProof` normalizes one side of an equation, so `rewriteUnnormalizedTop` proves
`l = r` with two normalization proofs. The kernel evaluates `Lean.Data.AC.norm` twice for each
of them, and this evaluation dominates kernel time in bit-blasting proofs. The functions below
adapt `buildNormProof` to prove `l = r` with a single `Context.eq_of_norm`, which halves this
evaluation, and make the evaluation itself cheaper:
- Atoms are numbered in decreasing order of their first occurrence. The kernel's insertion sort
  is then linear when both sides list their atoms in the same order, as in most `ACI_NORM`
  steps, which flatten nested applications.
- The context declares commutativity and idempotence only if the normal forms need them. -/

namespace JointNorm

/-- The state of `toPreExpr`: the atoms in order of first occurrence and their positions. -/
abbrev AtomsState := Array Expr × Std.HashMap Expr Nat

/-- Converts `e` to a `PreExpr` over the operator `op` and records its atoms in `AtomsState`. -/
partial def toPreExpr (op : Expr) (e : Expr) : StateT AtomsState MetaM PreExpr := do
  if let bin op₂ l r := e then
    if ← isDefEq op op₂ then
      return .op (← toPreExpr op l) (← toPreExpr op r)
  modify fun (atoms, idxs) =>
    if idxs.contains e then (atoms, idxs) else (atoms.push e, idxs.insert e atoms.size)
  return .var e

/-- The `ACExpr` of a `PreExpr`, with the variable `idx x` for each atom `x`. -/
def toACExpr (idx : Expr → Nat) : PreExpr → ACExpr
  | .op l r => .op (toACExpr idx l) (toACExpr idx r)
  | .var e => .var (idx e)

/-- The context of `Context.eq_of_norm`, as built by `buildNormProof`. -/
def mkContext (pc : PreContext) (α : Expr) (u : Level) (vars : Array (Expr × Option Expr)) :
    MetaM Expr := do
  let arbitrary := vars[0]!.1
  let plift := mkApp (mkConst ``PLift [.zero])
  let pliftUp := mkApp2 (mkConst ``PLift.up [.zero])
  let noneE tp := mkApp (mkConst ``Option.none [.zero]) (plift tp)
  let someE tp v := mkApp2 (mkConst ``Option.some [.zero]) (plift tp) (pliftUp tp v)
  let vars := vars.toList.map fun (x, inst?) =>
    let isNeutralClass := mkApp3 (mkConst ``Std.LawfulIdentity [u]) α pc.op x
    let isNeutral := match inst? with
      | none => noneE isNeutralClass
      | some isNeutral => someE isNeutralClass isNeutral
    mkApp4 (mkConst ``Lean.Data.AC.Variable.mk [u]) α pc.op x isNeutral
  let vars ← mkListLit (mkApp2 (mkConst ``Lean.Data.AC.Variable [u]) α pc.op) vars
  let commClass := mkApp2 (mkConst ``Std.Commutative [u]) α pc.op
  let comm := match pc.comm with
    | none => noneE commClass
    | some comm => someE commClass comm
  let idemClass := mkApp2 (mkConst ``Std.IdempotentOp [u]) α pc.op
  let idem := match pc.idem with
    | none => noneE idemClass
    | some idem => someE idemClass idem
  return mkApp7 (mkConst ``Lean.Data.AC.Context.mk [u]) α pc.op pc.assoc comm idem vars arbitrary

/-- `e` as a `Lean.Data.AC.Expr` term. -/
def toExprTerm : ACExpr → Expr
  | .op l r => mkApp2 (mkConst ``Lean.Data.AC.Expr.op) (toExprTerm l) (toExprTerm r)
  | .var x => mkApp (mkConst ``Lean.Data.AC.Expr.var) (mkNatLit x)

/-- The value of `e` with operator `op` and atoms `vars`. -/
def toTarget (op : Expr) (vars : Array Expr) : ACExpr → Expr
  | .op l r => mkApp2 op (toTarget op vars l) (toTarget op vars r)
  | .var x => vars[x]!

/-- Proves `l = r` with a single `Context.eq_of_norm` over the AC operator of `pc`, or returns
`none` if `l` and `r` have different normal forms. -/
def proof? (pc : PreContext) (l r : Expr) : MetaM (Option Expr) := do
  let ((pl, pr), (atoms, idxs)) ← (do
    return (← toPreExpr pc.op l, ← toPreExpr pc.op r)).run (#[], {})
  -- The atom at position `i` gets index `n - 1 - i`. So the context lists the atoms reversed.
  let n := atoms.size
  let idx e := n - 1 - idxs.getD e 0
  let acL := toACExpr idx pl
  let acR := toACExpr idx pr
  let atoms := atoms.reverse
  try
    some <$> abstractAtoms pc atoms fun varsData => do
      -- The kernel removes the atoms that `abstractAtoms` declares neutral. These are not all atoms
      -- with a `LawfulIdentity` instance: the instance of the first one shadows the global
      -- instances for the others, e.g., of the atoms `false` and `!true` of `or`.
      let isNeutrals := varsData.map (·.2.isSome)
      let normEq (pc : PreContext) :=
        Data.AC.norm (pc, isNeutrals) acL == Data.AC.norm (pc, isNeutrals) acR
      let pcA := { pc with comm := none, idem := none }
      let pcC := { pc with idem := none }
      let some pc := if normEq pcA then some pcA else if normEq pcC then some pcC
          else if normEq pc then some pc else none
        | throwError "[ac_rfl_top] {l} and {r} have different normal forms"
      let α ← inferType atoms[0]!
      let u ← getLevel α
      let context ← mkContext pc α u varsData
      let proof := mkAppN (mkConst ``Lean.Data.AC.Context.eq_of_norm [u])
        #[α, context, toExprTerm acL, toExprTerm acR, ← mkEqRefl (mkConst ``Bool.true)]
      let vars := varsData.map (·.1)
      return mkExpectedPropHint proof (← mkEq (toTarget pc.op vars acL) (toTarget pc.op vars acR))
  catch _ =>
    return none

/-- The AC operator at the top of `l`, or else at the top of `r`. -/
def topPreContext? (l r : Expr) : MetaM (Option PreContext) := do
  if let bin op _ _ := l then
    if let some pc ← preContext op then
      return some pc
  if let bin op _ _ := r then
    return ← preContext op
  return none

end JointNorm

/-- Similar to `rewriteUnnormalized`, but rewrite is only applied at the top level. -/
def rewriteUnnormalizedTop (mv : MVarId) : MetaM Unit := do
  let some (α, l, r) := (← mv.getType).eq?
    | throwError "[ac_rfl_top] expected a top level equality with AC operator on lhs and/or rhs, got {← mv.getType}"
  if let some pc ← JointNorm.topPreContext? l r then
    if let some p ← JointNorm.proof? pc l r then
      mv.assign p
      return
  let lvl ← Meta.getLevel α
  let (nl, pl) ← normalize l
  let (nr, pr) ← normalize r
  if nl == r then
    let some pl := pl | throwError "[ac_rfl_top] expected {l} to have an AC operator"
    mv.assign pl
  else if l == nr then
    let some pr := pr | throwError "[ac_rfl_top] expected {r} to have an AC operator"
    mv.assign (mkApp4 (.const ``Eq.symm [lvl]) α r l pr)
  else if nl == nr then
    let some pl := pl | throwError "[ac_rfl_top] expected {l} to have an AC operator"
    let some pr := pr | throwError "[ac_rfl_top] expected {r} to have an AC operator"
    mv.assign (mkApp6 (.const ``Eq.same_root [lvl]) α l nl r pl pr)
  else
    throwError "[ac_rfl_top] expected {l} and {r} to have the same AC operator"
where
  normalize (e : Expr) : MetaM (Expr × Option Expr) := do
    let bin op l r := e | return (e, none)
    let some pc ← preContext op | return (e, none)
    let (p, ne) ← buildNormProof pc l r
    return (ne, some p)

syntax (name := ac_rfl_top) "ac_rfl_top" : tactic

@[tactic ac_rfl_top] def evalacRflTop : Lean.Elab.Tactic.Tactic := fun _ => do
  let goal ← getMainGoal
  goal.withContext (rewriteUnnormalizedTop goal)

local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩

example (a b c d : Nat) : 2 * (a + b + c + d) = 2 * (d + (b + c) + a) := by
  try ac_rfl_top
  ac_rfl

example (a b c d : Nat) : a + b + c + d + (2 * (a + b)) = d + (b + c) + a + (2 * (b + a)) := by
  try ac_rfl_top
  ac_rfl

example (a b c d : Nat) : a + b + c + d + (a + b) = d + (b + c) + a + (b + a) := by
  ac_rfl_top

-- `abstractAtoms` declares only the atom `false` neutral, not `!true`.
example (p q : Bool) : (!true || (p || (q || false))) = (false || (p || (q || !true))) := by
  ac_rfl_top

end Lean.Meta.AC
