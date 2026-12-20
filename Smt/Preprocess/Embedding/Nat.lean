/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Preprocess.Embedding.Attribute
public meta import Smt.Preprocess.Embedding.Attribute

public import Lean
public meta import Lean
public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Int.Core
public import Smt.Reconstruct.Quant.Lemmas
public import Smt.Reconstruct.Bool.Lemmas

-- Note: not `@[expose]`d; nothing here needs to unfold downstream, and exposing the `simproc`s
-- below would forbid them from using the `private` helpers in this module.
public section

/-! Natural numbers are embedded into integers: variables `x : Nat` become integers `x : Int` with
the hypothesis `x.bge 0 = true`, and terms are cast to integers. The theorems below rewrite terms,
Boolean formulas, and the binders of the variables; the guards `x.bge 0` of `Bool.imp` and of
implications provide the facts `0 ≤ x` that discharge the side conditions (see `addNatGuardFact`). -/

attribute [embedding ↓] Nat.zero_eq
attribute [embedding ↓] Nat.succ_eq_add_one
attribute [embedding ↓] Nat.pred_eq_sub_one
attribute [embedding ↓] Int.toNat_of_nonneg
attribute [embedding ↓] Int.cast_ofNat_Int
attribute [embedding ↓] Int.natCast_add
attribute [embedding ↓] Int.natCast_mul
attribute [embedding ↓] Int.natCast_ediv
attribute [embedding ↓] Int.natCast_emod

@[embedding ↓ low]
theorem Int.ofNat_toNat' {x : Int} : (x.toNat : Int) = (bif x.bge 0 then x else 0) := by
  simp only [Int.bge, Bool.cond_decide]; omega

@[embedding ↓]
theorem Int.cond_eq_of_ge_zero {x : Int} (h : 0 ≤ x) : (bif x.bge 0 then x else 0) = x := by
  simp [Int.bge, h]

@[embedding ↓]
theorem Int.ofNat_sub' {x y : Nat} :
    (x - y : Nat) = (bif (x : Int).bge (y : Int) then (x : Int) - (y : Int) else 0) := by
  simp only [Int.bge, Bool.cond_decide]
  split <;> rename_i h
  · exact Int.natCast_sub (Int.ofNat_le.mp h)
  · rewrite [Int.natCast_eq_zero]
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_le (fun h' => h (Int.ofNat_le.mpr h')))

@[embedding ↓]
theorem Int.natCast_ite [Decidable c] {t e : Nat} :
    (if c then t else e : Nat) = (if c then t else e : Int) := by
  exact apply_ite Nat.cast c t e

@[embedding ↓]
theorem Int.natCast_cond {c : Bool} {t e : Nat} : ((bif c then t else e) : Nat) = ((bif c then t else e) : Int) := by
  cases c <;> rfl

namespace Smt.Preprocess.Embedding

/-! Comparisons of natural numbers are decided as comparisons of their casts. -/

section

variable {x y : Nat}

@[embedding ↓] theorem decide_nat_eq {h : Decidable (x = y)} :
    @decide (x = y) h = ((x : Int) =ᵇ (y : Int)) :=
  decide_eq_decide.mpr Int.ofNat_inj.symm
@[embedding ↓] theorem decide_nat_ne {h : Decidable (x ≠ y)} :
    @decide (x ≠ y) h = Bool.ne (x : Int) (y : Int) :=
  (@decide_not (x = y) (Nat.decEq x y) h).trans
    (congrArg not (decide_eq_decide.mpr Int.ofNat_inj.symm))
@[embedding ↓] theorem decide_nat_lt {h : Decidable (x < y)} :
    @decide (x < y) h = (x : Int).blt (y : Int) :=
  decide_eq_decide.mpr Int.ofNat_lt.symm
@[embedding ↓] theorem decide_nat_le {h : Decidable (x ≤ y)} :
    @decide (x ≤ y) h = (x : Int).ble (y : Int) :=
  decide_eq_decide.mpr Int.ofNat_le.symm
@[embedding ↓] theorem decide_nat_gt {h : Decidable (x > y)} :
    @decide (x > y) h = (x : Int).bgt (y : Int) :=
  decide_eq_decide.mpr Int.ofNat_lt.symm
@[embedding ↓] theorem decide_nat_ge {h : Decidable (x ≥ y)} :
    @decide (x ≥ y) h = (x : Int).bge (y : Int) :=
  decide_eq_decide.mpr Int.ofNat_le.symm

end

/-! Quantifiers over natural numbers in Boolean formulas range over integers `x` with `x.bge 0`. -/

@[embedding ↓]
theorem bool_forall_nat {p : Nat → Bool} :
    Bool.forall p = Bool.forall fun x : Int => (x.bge 0).imp (p x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.forall_eq_true, Bool.imp_eq_true, Int.bge_eq_true]
  constructor
  · intro h x _; exact h x.toNat
  · intro h x; simpa using h x (Int.natCast_nonneg x)

@[embedding ↓]
theorem bool_exists_nat {p : Nat → Bool} :
    Bool.exists p = Bool.exists fun x : Int => x.bge 0 && (x.bge 0).imp (p x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.exists_eq_true, Bool.and_eq_true, Bool.imp_eq_true, Int.bge_eq_true]
  constructor
  · intro ⟨x, hx⟩; exact ⟨x, Int.natCast_nonneg x, fun _ => by simpa using hx⟩
  · intro ⟨x, hx₀, hx⟩; exact ⟨x.toNat, hx hx₀⟩

/-! The variables of natural numbers and of functions to and from natural numbers become integers,
with the guards `x.bge 0` and `Bool.forall fun a => (f a).bge 0`. -/

@[embedding ↓]
theorem forall_nat_as_int {p : Nat → Prop} :
    (∀ f : Nat, p f) ↔ (∀ f : Int, f.bge 0 → p f.toNat) := by
  constructor
  · intro h f hf
    exact h f.toNat
  · intro h f
    have hf := h (f : Int) (decide_eq_true (Int.natCast_nonneg f))
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_out_as_int₁ {p : (α₁ → Nat) → Prop} :
    (∀ f : α₁ → Nat, p f) ↔
    (∀ f : α₁ → Int, Bool.forall (fun a₁ => (f a₁).bge 0) → p (fun a₁ => (f a₁).toNat)) := by
  constructor
  · intro h f hf
    exact h (fun a₁ => (f a₁).toNat)
  · intro h f
    have hf := h (fun a₁ => (f a₁ : Int)) (by simp only [Bool.forall_eq_true, Int.bge_eq_true]; exact fun a₁ => Int.natCast_nonneg _)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_out_as_int₂ {p : (α₁ → a₂ → Nat) → Prop} :
    (∀ f : α₁ → a₂ → Nat, p f) ↔
    (∀ f : α₁ → a₂ → Int, Bool.forall (fun a₁ => Bool.forall (fun a₂ => (f a₁ a₂).bge 0)) → p (fun a₁ a₂ => (f a₁ a₂).toNat)) := by
  constructor
  · intro h f hf
    exact h (fun a₁ a₂ => (f a₁ a₂).toNat)
  · intro h f
    have hf := h (fun a₁ a₂ => (f a₁ a₂ : Int)) (by simp only [Bool.forall_eq_true, Int.bge_eq_true]; exact fun a₁ a₂ => Int.natCast_nonneg _)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_out_as_int₃ {p : (α₁ → a₂ → a₃ → Nat) → Prop} :
    (∀ f : α₁ → a₂ → a₃ → Nat, p f) ↔
    (∀ f : α₁ → a₂ → a₃ → Int, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.forall (fun a₃ => (f a₁ a₂ a₃).bge 0))) → p (fun a₁ a₂ a₃ => (f a₁ a₂ a₃).toNat)) := by
  constructor
  · intro h f hf
    exact h (fun a₁ a₂ a₃ => (f a₁ a₂ a₃).toNat)
  · intro h f
    have hf := h (fun a₁ a₂ a₃ => (f a₁ a₂ a₃ : Int)) (by simp only [Bool.forall_eq_true, Int.bge_eq_true]; exact fun a₁ a₂ a₃ => Int.natCast_nonneg _)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_out_as_int₄ {p : (α₁ → a₂ → a₃ → a₄ → Nat) → Prop} :
    (∀ f : α₁ → a₂ → a₃ → a₄ → Nat, p f) ↔
    (∀ f : α₁ → a₂ → a₃ → a₄ → Int, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.forall (fun a₃ => Bool.forall (fun a₄ => (f a₁ a₂ a₃ a₄).bge 0)))) → p (fun a₁ a₂ a₃ a₄ => (f a₁ a₂ a₃ a₄).toNat)) := by
  constructor
  · intro h f hf
    exact h (fun a₁ a₂ a₃ a₄ => (f a₁ a₂ a₃ a₄).toNat)
  · intro h f
    have hf := h (fun a₁ a₂ a₃ a₄ => (f a₁ a₂ a₃ a₄ : Int))
      (by simp only [Bool.forall_eq_true, Int.bge_eq_true]; exact fun a₁ a₂ a₃ a₄ => Int.natCast_nonneg _)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_out_as_int₅ {p : (α₁ → a₂ → a₃ → a₄ → a₅ → Nat) → Prop} :
    (∀ f : α₁ → a₂ → a₃ → a₄ → a₅ → Nat, p f) ↔
    (∀ f : α₁ → a₂ → a₃ → a₄ → a₅ → Int, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.forall (fun a₃ => Bool.forall (fun a₄ => Bool.forall (fun a₅ => (f a₁ a₂ a₃ a₄ a₅).bge 0))))) → p (fun a₁ a₂ a₃ a₄ a₅ => (f a₁ a₂ a₃ a₄ a₅).toNat)) := by
  constructor
  · intro h f hf
    exact h (fun a₁ a₂ a₃ a₄ a₅ => (f a₁ a₂ a₃ a₄ a₅).toNat)
  · intro h f
    have hf := h (fun a₁ a₂ a₃ a₄ a₅ => (f a₁ a₂ a₃ a₄ a₅ : Int))
      (by simp only [Bool.forall_eq_true, Int.bge_eq_true]; exact fun a₁ a₂ a₃ a₄ a₅ => Int.natCast_nonneg _)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_in_as_int₁ {p : (Nat → α₁) → Prop} :
    (∀ f : Nat → α₁, p f) ↔
    (∀ f : Int → α₁, p (fun a => f (a : Int))) := by
  constructor
  · intro h f
    exact h (fun a => f (a : Int))
  · intro h f
    have hf := h (fun b => f b.toNat)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_in_as_int₂ {p : (α₁ → Nat → α₂) → Prop} :
    (∀ f : α₁ → Nat → α₂, p f) ↔
    (∀ f : α₁ → Int → α₂, p (fun a₁ a => f a₁ (a : Int))) := by
  constructor
  · intro h f
    exact h (fun a₁ a => f a₁ (a : Int))
  · intro h f
    have hf := h (fun a₁ b => f a₁ b.toNat)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_in_as_int₃ {p : (α₁ → α₂ → Nat → α₃) → Prop} :
  (∀ f : α₁ → α₂ → Nat → α₃, p f) ↔
  (∀ f : α₁ → α₂ → Int → α₃, p (fun a₁ a₂ a => f a₁ a₂ (a : Int))) := by
  constructor
  · intro h f
    exact h (fun a₁ a₂ a => f a₁ a₂ (a : Int))
  · intro h f
    have hf := h (fun a₁ a₂ b => f a₁ a₂ b.toNat)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_in_as_int₄ {p : (α₁ → α₂ → α₃ → Nat → α₄) → Prop} :
  (∀ f : α₁ → α₂ → α₃ → Nat → α₄, p f) ↔
  (∀ f : α₁ → α₂ → α₃ → Int → α₄, p (fun a₁ a₂ a₃ a => f a₁ a₂ a₃ (a : Int))) := by
  constructor
  · intro h f
    exact h (fun a₁ a₂ a₃ a => f a₁ a₂ a₃ (a : Int))
  · intro h f
    have hf := h (fun a₁ a₂ a₃ b => f a₁ a₂ a₃ b.toNat)
    simp only [Int.toNat_natCast] at hf
    exact hf

@[embedding ↓]
theorem forall_nat_in_as_int₅ {p : (α₁ → α₂ → α₃ → α₄ → Nat → α₅) → Prop} :
  (∀ f : α₁ → α₂ → α₃ → α₄ → Nat → α₅, p f) ↔
  (∀ f : α₁ → α₂ → α₃ → α₄ → Int → α₅, p (fun a₁ a₂ a₃ a₄ a => f a₁ a₂ a₃ a₄ (a : Int))) := by
  constructor
  · intro h f
    exact h (fun a₁ a₂ a₃ a₄ a => f a₁ a₂ a₃ a₄ (a : Int))
  · intro h f
    have hf := h (fun a₁ a₂ a₃ a₄ b => f a₁ a₂ a₃ a₄ b.toNat)
    simp only [Int.toNat_natCast] at hf
    exact hf

public meta section

open Lean Meta Simp

@[match_pattern]
private abbrev mkIntLitZero :=
  mkApp3 (.const ``OfNat.ofNat [0]) (.const ``Int []) (.lit (.natVal 0)) (.app (.const ``instOfNat []) (.lit (.natVal 0)))

/-- Whether `b` is a guard `x.bge 0`, `Bool.forall fun a => b'` for a guard `b'`, or `g.imp b'` for
guards `g = x.bge 0` and `b'`. -/
partial def isNatGuard : Expr → Bool
  | mkApp2 (.const ``Int.bge []) _ mkIntLitZero => true
  | mkApp2 (.const ``Bool.forall _) _ (.lam _ _ b _) => isNatGuard b
  | mkApp2 (.const ``Bool.imp []) g@(mkApp2 (.const ``Int.bge []) _ _) b =>
    isNatGuard g && isNatGuard b
  | _ => false

/-- The fact that the proof `h` of `b = true` provides for the guard `b` (see `isNatGuard`): `0 ≤ x`
for `x.bge 0`, `∀ a, p a` for `Bool.forall fun a => b'` and the fact `p a` of `b'`, and `0 ≤ x → p`
for `(x.bge 0).imp b'` and the fact `p` of `b'`. -/
partial def natGuardFact (h b : Expr) : MetaM Expr := do
  match b with
  | mkApp2 (.const ``Int.bge []) x z =>
    mkExpectedTypeHint (← mkAppM ``of_decide_eq_true #[h]) (← mkAppM ``LE.le #[z, x])
  | mkApp2 (.const ``Bool.forall [u]) α p@(.lam n _ _ bi) =>
    withLocalDecl n bi α fun a => do
      let h' := mkApp4 (.const ``Smt.Reconstruct.Quant.forall_elim [u]) α p h a
      mkLambdaFVars #[a] (← natGuardFact h' (p.beta #[a]))
  | mkApp2 (.const ``Bool.imp []) g@(mkApp2 (.const ``Int.bge []) x z) b' =>
    withLocalDeclD `h (← mkAppM ``LE.le #[z, x]) fun hg => do
      let hg' ← mkExpectedTypeHint (← mkAppM ``decide_eq_true #[hg]) (← mkEq g (.const ``true []))
      let h' ← mkAppM ``Smt.Reconstruct.Bool.modus_ponens #[hg', h]
      mkLambdaFVars #[hg] (← natGuardFact h' b')
  | _ => throwError "[embedding]: expected a guard, got{indentExpr b}"

/-- Simplify `q` with the theorem `h`, a fact of a guard. -/
def withGuardFact (h : Expr) (q : Expr) : SimpM Result := do
  Simp.withFreshCache do
    let ctx ← Simp.getContext
    let s ← (← Simp.getSimpTheorems).addTheorem (.other `guard) h (config := ctx.indexConfig)
    Simp.withSimpTheorems s (simp q)

/-- Simplify the conclusion `q` of an implication `b = true → q` with the fact of the guard `b`
(see `natGuardFact`), e.g., to discharge the side condition `0 ≤ x` of `Int.toNat_of_nonneg`. -/
def addNatGuardFact : Simproc := fun e => do
  let .forallE n p q bi := e | return .continue
  if q.hasLooseBVars then return .continue
  let rp ← simp p
  let some (_, b, t) := rp.expr.eq? | return .continue
  if !t.isConstOf ``true || !isNatGuard b then return .continue
  let r ← Meta.withLocalDeclD n rp.expr fun hp => do
    let rq ← withGuardFact (← natGuardFact hp b) q
    match rq.proof? with
    | none    => mkImpCongr e rp rq
    | some hq =>
      let hq ← mkLambdaFVars #[hp] hq
      return { expr := .forallE n rp.expr rq.expr bi, proof? := ← mkImpCongrCtx (← rp.getProof) hq }
  return .done r

/-- Simplify `q` in the Boolean implication `b.imp q` with the fact of the guard `b`. -/
def addNatGuardFactImp : Simproc := fun e => do
  let_expr Bool.imp b q := e | return .continue
  let rb ← simp b
  if !isNatGuard rb.expr then return .continue
  let r ← Meta.withLocalDeclD `h (← mkEq rb.expr (.const ``true [])) fun hb => do
    let rq ← withGuardFact (← natGuardFact hb rb.expr) q
    let proof := mkApp6 (.const ``Bool.imp_congr_ctx []) b rb.expr q rq.expr (← rb.getProof)
      (← mkLambdaFVars #[hb] (← rq.getProof))
    return { expr := mkApp2 (.const ``Bool.imp []) rb.expr rq.expr, proof? := proof }
  return .done r

private def simpUsingDecide : Simproc := fun e => do
  if e.hasFVar || e.hasMVar || e.isTrue || e.isFalse then
    return .continue
  try
    let d ← mkDecide e
    let r ← withDefault <| whnf d
    if r.isConstOf ``true then
      return .done { expr := mkConst ``True, proof? := mkAppN (mkConst ``eq_true_of_decide) #[e, d.appArg!, (← mkEqRefl (mkConst ``true))] }
    else if r.isConstOf ``false then
      return .done { expr := mkConst ``False, proof? := mkAppN (mkConst ``eq_false_of_decide) #[e, d.appArg!, (← mkEqRefl (mkConst ``false))] }
    else
      return .continue
  catch _ =>
    return .continue

def decideIntGtZero : Simproc := fun e => do
  simpUsingDecide e

simproc ↓ [embedding] add_nat_guard_fact (_ → _) :=
  addNatGuardFact

simproc ↓ [embedding] add_nat_guard_fact_imp (Bool.imp _ _) :=
  addNatGuardFactImp

simproc ↓ [embedding] decide_int_gt_zero (_ ≥ (0 : Int)) :=
  Smt.Preprocess.Embedding.decideIntGtZero

end

end Smt.Preprocess.Embedding
