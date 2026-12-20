/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Gomes Mascarenhas
-/

module

public import Lean
public meta import Lean
public import Qq
public meta import Qq

public import Smt.Reconstruct.Bool.Bridge
public meta import Smt.Reconstruct.Bool.Bridge

public meta section

/-!
# Congruence over `Bool.eq`

The proof of an SMT equality `(= a b)` is a proof of `Bool.eq a b`, where equalities of `a b : α`
are decided by `Smt.Reconstruct.Bool.decEqInst α`, so congruence is proved with the theorems
`Bool.eq.congr` and friends, instantiated with these instances.
-/

namespace Smt.Reconstruct.UF

open Lean Elab Tactic
open Qq

/-- A proof of `Bool.eq a a`. -/
def mkBoolEqRefl (a : Expr) : MetaM Expr := do
  let α ← Meta.inferType a
  return mkApp3 (.const ``Bool.eq.refl [← Meta.getLevel α]) α (← Bool.decEqInst α) a

/-- A proof of `Bool.eq (f a) (g b)` from the proofs `hf` of `Bool.eq f g` and `h` of
`Bool.eq a b`. -/
def mkBoolEqCongr (f g a b hf h : Expr) : MetaM Expr := do
  let fType ← Meta.inferType f
  let some (α, β) := fType.arrow?
    | throwError "[smt_congr]: expected a function, got{indentExpr f}"
  let inst ← Bool.decEqInst fType
  return mkAppN (.const ``Bool.eq.congr [← Meta.getLevel α, ← Meta.getLevel β])
    #[α, β, ← Bool.decEqInst α, ← Bool.decEqInst β, a, b, inst, f, g, hf, h]

/-- A proof of `Bool.eq (f a) (f b)` from the proof `h` of `Bool.eq a b`. -/
def mkBoolEqCongrArg (f a b h : Expr) : MetaM Expr := do
  let some (α, β) := (← Meta.inferType f).arrow?
    | throwError "[smt_congr]: expected a function, got{indentExpr f}"
  return mkAppN (.const ``Bool.eq.congrArg [← Meta.getLevel α, ← Meta.getLevel β])
    #[α, β, ← Bool.decEqInst α, ← Bool.decEqInst β, a, b, f, h]

/-- A proof of `Bool.eq (f a₁ … aₙ) (f b₁ … bₙ)` for the application `l` of `f` to its last
`hs.size` arguments, where each `hs[i]` is the triple `(aᵢ, bᵢ, hᵢ)` of the reconstructions of
SMT-LIB arguments and a proof `hᵢ` of `Bool.eq aᵢ bᵢ`. -/
def smtCongrUF (l : Expr) (hs : Array (Expr × Expr × Expr)) : MetaM Expr := do
  let f := l.getBoundedAppFn hs.size
  let mut f₁ := f
  let mut f₂ := f
  let mut h ← mkBoolEqRefl f
  for (a₁, a₂, ha) in hs do
    h ← mkBoolEqCongr f₁ f₂ a₁ a₂ h ha
    f₁ := .app f₁ a₁
    f₂ := .app f₂ a₂
  return h

/-- Congruence of the application `l = opₙ₋₁ (… (op₁ x₁ x₂) …) xₙ` of left-associative operators,
where the `xᵢ` are the first components of the triples `hs` (see `smtCongrUF`). The operators
`opᵢ` are read off `l`, as they may differ: the instances of `HAppend.hAppend` that concatenate
bit-vectors depend on their widths. -/
def smtCongrLeftAssocOp (l : Expr) (hs : Array (Expr × Expr × Expr)) : MetaM Expr := do
  let mut ops := #[]
  let mut e := l
  for _ in [1:hs.size] do
    let .app (.app op e') _ := e
      | throwError "[smt_congr]: expected an application of a binary operator, got{indentExpr e}"
    ops := ops.push op
    e := e'
  let (x₁, y₁, h₁) := hs[0]!
  let mut x := x₁
  let mut y := y₁
  let mut h := h₁
  for (op, x₂, y₂, h₂) in ops.reverse.zip (hs.extract 1) do
    h ← mkBoolEqCongr (.app op x) (.app op y) x₂ y₂ (← mkBoolEqCongrArg op x y h) h₂
    x := mkApp2 op x x₂
    y := mkApp2 op y y₂
  return h

/-- Congruence of `op x₁ (… (op xₙ₋₁ xₙ))` for the right-associative operator `op`, where the `xᵢ`
are the first components of the triples `hs` (see `smtCongrUF`). -/
def smtCongrRightAssocOp (op : Expr) (hs : Array (Expr × Expr × Expr)) : MetaM Expr := do
  let (xₙ, yₙ, hₙ) := hs[hs.size - 1]!
  let mut x := xₙ
  let mut y := yₙ
  let mut h := hₙ
  for (x₁, y₁, h₁) in hs[:hs.size - 1].toArray.reverse do
    h ← mkBoolEqCongr (.app op x₁) (.app op y₁) x y (← mkBoolEqCongrArg op x₁ y₁ h₁) h
    x := mkApp2 op x₁ x
    y := mkApp2 op y₁ y
  return h

/-- A proof of `Bool.eq l r` by congruence from the triples `hs` (see `smtCongrUF`). -/
def smtCongr (l r : Expr) (hs : Array (Expr × Expr × Expr)) : MetaM Expr := do
  let lp := l.app2? ``Decidable.decide
  let rq := r.app2? ``Decidable.decide
  if let (some (p, hp), some (q, hq)) := (lp, rq) then
    -- Atoms are applications `decide (P a₁ … aₙ)` of Lean predicates `P`.
    let some (a, b, h) := hs.back? | throwError "[smt_congr]: expected arguments of{indentExpr l}"
    let pType ← Meta.inferType p.appFn!
    let some (α, _) := pType.arrow?
      | throwError "[smt_congr]: expected an application of a predicate, got{indentExpr l}"
    return mkAppN (.const ``Bool.eq.decide_congr [← Meta.getLevel α])
      #[α, ← Bool.decEqInst α, a, b, ← Bool.decEqInst pType, p.appFn!, q.appFn!, hp, hq,
        ← smtCongrUF p.appFn! hs.pop, h]
  else if isLeftAssocOp l.getAppFn.constName && hs.size > 2 then
    smtCongrLeftAssocOp l hs
  else if isRightAssocOp l.getAppFn.constName && hs.size > 2 then
    smtCongrRightAssocOp l.appFn!.appFn! hs
  else
    smtCongrUF l hs
where
  isLeftAssocOp (n : Name) : Bool :=
    n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul || n == ``HDiv.hDiv || n == ``HMod.hMod ||
    n == ``HAnd.hAnd || n == ``HOr.hOr || n == ``HXor.hXor || n == ``HAppend.hAppend
  isRightAssocOp (n : Name) : Bool :=
    n == ``and || n == ``or || n == ``xor || n == ``Bool.imp

namespace Tactic

/-- `smtCongr [h₁, …, hₙ]` proves `Bool.eq l r` by congruence from the hypotheses
`hᵢ : Bool.eq aᵢ bᵢ` for the arguments of `l` and `r`. -/
syntax (name := smtCongr) "smtCongr"  ("[" term,* "]")? : tactic

/-- The sides of a goal or hypothesis `Bool.eq a b = true`. -/
def getBoolEq! (e : Expr) : MetaM (Expr × Expr) := do
  let some (_, lhs, _) := (← instantiateMVars e).eq? | throwNotBoolEq
  if !lhs.isAppOfArity ``Bool.eq 4 then throwNotBoolEq
  return (lhs.getArg! 2, lhs.getArg! 3)
where
  throwNotBoolEq {α} : MetaM α := throwError "[smtCongr]: expected `Bool.eq a b`, got{indentExpr e}"

@[tactic smtCongr] def evalSmtCongr : Tactic := fun stx => withMainContext do
  let `(tactic| smtCongr [ $[$hs],* ]) := stx | throwError "[smtCongr]: invalid syntax"
  let hs ← hs.mapM fun h => do
    let h ← elabTerm h none
    let (a, b) ← getBoolEq! (← Meta.inferType h)
    return (a, b, h)
  let mv ← getMainGoal
  let (l, r) ← getBoolEq! (← mv.getType)
  mv.assign (← UF.smtCongr l r hs)
  replaceMainGoal []

example (a b c d : Int) : a =ᵇ b → c =ᵇ d → (a + c) =ᵇ (b + d) := by
  intros h₁ h₂
  smtCongr [h₁, h₂]

example (a b c d e f : Int) : a =ᵇ b → c =ᵇ d → e =ᵇ f →
    (a + c + e) =ᵇ (b + d + f) := by
  intros h₁ h₂ h₃
  smtCongr [h₁, h₂, h₃]

example (a b c d e f : BitVec 8) : a =ᵇ b → c =ᵇ d → e =ᵇ f →
    (a &&& c &&& e) =ᵇ (b &&& d &&& f) := by
  intros h₁ h₂ h₃
  smtCongr [h₁, h₂, h₃]

example (a b : BitVec 2) (c d : BitVec 3) (e f : BitVec 4) : a =ᵇ b → c =ᵇ d → e =ᵇ f →
    (a ++ c ++ e) =ᵇ (b ++ d ++ f) := by
  intros h₁ h₂ h₃
  smtCongr [h₁, h₂, h₃]

example (g : Int → Int → Int → Int) (a b c d e f : Int) : a =ᵇ b → c =ᵇ d → e =ᵇ f →
    (g a c e) =ᵇ (g b d f) := by
  intros h₁ h₂ h₃
  smtCongr [h₁, h₂, h₃]

example (a b c d e f : Bool) : a =ᵇ b → c =ᵇ d → e =ᵇ f →
    (a && (c && e)) =ᵇ (b && (d && f)) := by
  intros h₁ h₂ h₃
  smtCongr [h₁, h₂, h₃]

example {α : Type} [DecidableEq α] (c₁ c₂ : Bool) (x₁ x₂ y₁ y₂ : α) (h₁ : c₁ =ᵇ c₂)
    (h₂ : x₁ =ᵇ x₂) (h₃ : y₁ =ᵇ y₂) : (bif c₁ then x₁ else y₁) =ᵇ (bif c₂ then x₂ else y₂) := by
  smtCongr [h₁, h₂, h₃]

example (a b c d : Int) (h₁ : a =ᵇ b) (h₂ : c =ᵇ d) : (a =ᵇ c) =ᵇ (b =ᵇ d) := by
  smtCongr [h₁, h₂]

example (p : Int → Int → Prop) [∀ a b, Decidable (p a b)] (a b c d : Int) (h₁ : a =ᵇ b)
    (h₂ : c =ᵇ d) : decide (p a c) =ᵇ decide (p b d) := by
  smtCongr [h₁, h₂]

end Smt.Reconstruct.UF.Tactic
