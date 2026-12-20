/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Smt.Preprocess.Embedding.Attribute
public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Real.Core
public import Smt.Reconstruct.Quant.Lemmas
public import Smt.Reconstruct.Bool.Lemmas

-- Note: not `@[expose]`d; nothing here needs to unfold downstream, and exposing the `simproc`
-- below would forbid it from using the `private` helper in this module.
public section

@[embedding ↓]
theorem Real.ratCast_zero : ↑(0 : Rat) = (0 : Real) :=
  Rat.cast_zero

@[embedding ↓]
theorem Real.ratCast_one : ↑(1 : Rat) = (1 : Real) :=
  Rat.cast_one

@[embedding ↓]
theorem Real.ratCast_ofNat (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : Rat) : Real) = (ofNat(n) : Real) :=
  Rat.cast_ofNat n

@[embedding ↓]
theorem Real.ratCast_neg (x : Rat) : ↑(-x) = (-(x : Real)) :=
  Rat.cast_neg x

@[embedding ↓]
theorem Real.ratCast_abs (x : Rat) : ↑|x| = |(x : Real)| :=
  Rat.cast_abs x

@[embedding ↓]
theorem Real.ratCast_floor (x : Rat) : ↑⌊x⌋ = ⌊(x : Real)⌋ :=
  (Rat.floor_cast x).symm

@[embedding ↓]
theorem Real.ratCast_ceil (x : Rat) : ↑⌈x⌉ = ⌈(x : Real)⌉ :=
  (Rat.ceil_cast x).symm

@[embedding ↓]
theorem Real.ratCast_add (x y : Rat) : ↑(x + y) = (x + y : Real) :=
  Rat.cast_add x y

@[embedding ↓]
theorem Real.ratCast_sub (x y : Rat) : ↑(x - y) = (x - y : Real) :=
  Rat.cast_sub x y

@[embedding ↓]
theorem Real.ratCast_mul (x y : Rat) : ↑(x * y) = (x * y : Real) :=
  Rat.cast_mul x y

@[embedding ↓]
theorem Real.ratCast_div (x y : Rat) : ↑(x / y) = (x / y : Real) :=
  Rat.cast_div x y

@[embedding ↓]
theorem Real.ratCast_inv (x : Rat) : ↑x⁻¹ = (x⁻¹ : Real) :=
  Rat.cast_inv x

@[embedding ↓]
theorem Real.ratCast_ite [Decidable c] {t e : Rat} :
    (if c then t else e : Rat) = (if c then t else e : Real) :=
  apply_ite Rat.cast c t e

@[embedding ↓]
theorem Real.ratCast_cond {c : Bool} {t e : Rat} : ((bif c then t else e) : Rat) = ((bif c then t else e) : Real) := by
  cases c <;> rfl

/-! Comparisons of rationals are decided as comparisons of their casts. They take precedence over
the Boolean comparisons of rationals of `Smt.Preprocess.Embedding.Prop.Rat`. -/

section

variable {p q : Rat}

open scoped Smt in
@[embedding ↓ high] theorem decide_rat_eq_real {h : Decidable (p = q)} :
    @decide (p = q) h = ((p : Real) =ᵇ (q : Real)) :=
  decide_eq_decide.mpr Rat.cast_inj.symm
@[embedding ↓ high] theorem decide_rat_ne_real {h : Decidable (p ≠ q)} :
    @decide (p ≠ q) h = Bool.ne (p : Real) (q : Real) :=
  (@decide_not (p = q) inferInstance h).trans
    (congrArg not (decide_eq_decide.mpr Rat.cast_inj.symm))
@[embedding ↓ high] theorem decide_rat_lt_real {h : Decidable (p < q)} :
    @decide (p < q) h = (p : Real).blt (q : Real) :=
  decide_eq_decide.mpr Rat.cast_lt.symm
@[embedding ↓ high] theorem decide_rat_le_real {h : Decidable (p ≤ q)} :
    @decide (p ≤ q) h = (p : Real).ble (q : Real) :=
  decide_eq_decide.mpr Rat.cast_le.symm
@[embedding ↓ high] theorem decide_rat_gt_real {h : Decidable (p > q)} :
    @decide (p > q) h = (p : Real).bgt (q : Real) :=
  decide_eq_decide.mpr Rat.cast_lt.symm
@[embedding ↓ high] theorem decide_rat_ge_real {h : Decidable (p ≥ q)} :
    @decide (p ≥ q) h = (p : Real).bge (q : Real) :=
  decide_eq_decide.mpr Rat.cast_le.symm

end

attribute [embedding ↓] Rat.cast_intCast

@[embedding ↓]
theorem Real.cast_intCast {n : Int} : (((n : Int) : Rat) : Real) = (n : Real) :=
  Rat.cast_intCast n

open Classical in
@[expose] noncomputable def Real.toRat (x : Real) : Rat :=
  if h : ∃ a b : Int, x = a / b then
    let a := Exists.choose h
    let b := Exists.choose (Exists.choose_spec h)
    a / b
  else
    0

theorem Real.cast_exists_num_den (x : Rat) : ∃ a b : Int, (x : Real) = a / b := by
  exists x.num, x.den
  rewrite (occs := .pos [1]) [← Rat.num_div_den x]
  simp

theorem Real.toRat_eq {x : Rat} : Real.toRat x = x := by
  have h := Real.cast_exists_num_den x
  have hab : (x : Real) = Exists.choose h / Exists.choose (Exists.choose_spec h) :=
    Exists.choose_spec (Exists.choose_spec h)
  simp [Real.toRat, h, ← @Rat.cast_inj Real, Rat.cast_div, Rat.cast_intCast, ← hab]

@[embedding ↓]
theorem Real.cast_toRat {x : Real} (h : ∃ a b : Int, x = a / b) : (x.toRat : Real) = x := by
  have hab : x = Exists.choose h / Exists.choose (Exists.choose_spec h) :=
    Exists.choose_spec (Exists.choose_spec h)
  simp [Real.toRat, h, ← hab]

open scoped Smt

/-- The guard of a real `x` that is a rational, as a Boolean formula: SMT-LIB's
`(exists ((a Int) (b Int)) (= x (/ a b)))`. -/
theorem exists_div_of_bool {x : Real}
    (h : Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b) :
    ∃ a b : Int, x = a / b := by
  simpa [Bool.eq] using h

theorem bool_of_exists_div {x : Real} (h : ∃ a b : Int, x = a / b) :
    Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b := by
  simpa [Bool.eq] using h

theorem bool_exists_div (x : Rat) :
    Bool.exists fun a : Int => Bool.exists fun b : Int => (x : Real) =ᵇ a / b := by
  simpa [Bool.eq] using Real.cast_exists_num_den x

open Classical in
@[embedding ↓ low]
theorem Real.cast_toRat' {x : Real} :
    x.toRat = (bif Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b then x else 0) := by
  by_cases h : ∃ a b : Int, x = a / b
  · have hb : (Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b) = true := by
      simpa [Bool.eq] using h
    rw [hb, Bool.cond_true]
    exact Real.cast_toRat h
  · have hb : (Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b) = false := by
      simpa [Bool.eq] using h
    rw [hb, Bool.cond_false]
    simp [Real.toRat, h]

/-! Quantifiers over rationals in Boolean formulas range over the reals that satisfy the guard. -/

@[embedding ↓]
theorem bool_forall_rat {p : Rat → Bool} :
    Bool.forall p = Bool.forall fun x : Real =>
      (Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b).imp (p x.toRat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.forall_eq_true, Bool.imp_eq_true]
  constructor
  · intro h x _; exact h x.toRat
  · intro h x; have hx := h x (bool_exists_div x); rwa [Real.toRat_eq] at hx

@[embedding ↓]
theorem bool_exists_rat {p : Rat → Bool} :
    Bool.exists p = Bool.exists fun x : Real =>
      (Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b) &&
        (Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b).imp (p x.toRat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.exists_eq_true, Bool.and_eq_true, Bool.imp_eq_true]
  constructor
  · intro ⟨x, hx⟩
    exact ⟨x, by simpa only [Bool.exists_eq_true] using bool_exists_div x,
      fun _ => by rwa [Real.toRat_eq]⟩
  · intro ⟨x, hx₀, hx⟩; exact ⟨x.toRat, hx hx₀⟩

/-! The variables of rationals and of functions to and from rationals become reals, with the guards
of rationals. -/

@[embedding ↓]
theorem forall_rat_as_real {p : Rat → Prop} :
    (∀ x : Rat, p x) ↔
    (∀ x : Real, (Bool.exists fun a : Int => Bool.exists fun b : Int => x =ᵇ a / b) →
      p x.toRat) := by
  constructor
  · intro h x hx
    apply h
  · intro h x
    have hx := h x (bool_exists_div x)
    rewrite [Real.toRat_eq] at hx
    exact hx

namespace Smt.Preprocess.Embedding

@[embedding ↓]
theorem forall_rat_in_as_real₁ {p : (Rat → α₁) → Prop} :
    (∀ f : Rat → α₁, p f) ↔ (∀ f : Real → α₁, p fun n => f n) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun x => f x.toRat
    simp only [Real.toRat_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_in_as_real₂ {p : (α₁ → Rat → α₂) → Prop} :
    (∀ f : α₁ → Rat → α₂, p f) ↔ (∀ f : α₁ → Real → α₂, p fun a₁ n => f a₁ n) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ x => f a₁ x.toRat
    simp only [Real.toRat_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_in_as_real₃ {p : (α₁ → α₂ → Rat → α₃) → Prop} :
    (∀ f : α₁ → α₂ → Rat → α₃, p f) ↔ (∀ f : α₁ → α₂ → Real → α₃, p fun a₁ a₂ n => f a₁ a₂ n) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ x => f a₁ a₂ x.toRat
    simp only [Real.toRat_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_in_as_real₄ {p : (α₁ → α₂ → α₃ → Rat → α₄) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → Rat → α₄, p f) ↔ (∀ f : α₁ → α₂ → α₃ → Real → α₄, p fun a₁ a₂ a₃ n => f a₁ a₂ a₃ n) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ x => f a₁ a₂ a₃ x.toRat
    simp only [Real.toRat_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_in_as_real₅ {p : (α₁ → α₂ → α₃ → α₄ → Rat → α₅) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → Rat → α₅, p f) ↔ (∀ f : α₁ → α₂ → α₃ → α₄ → Real → α₅, p fun a₁ a₂ a₃ a₄ n => f a₁ a₂ a₃ a₄ n) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ a₄ x => f a₁ a₂ a₃ a₄ x.toRat
    simp only [Real.toRat_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_out_as_real₁ {p : (α₁ → Rat) → Prop} :
    (∀ f : α₁ → Rat, p f) ↔ (∀ f : α₁ → Real, Bool.forall (fun a₁ => Bool.exists fun a : Int => Bool.exists fun b : Int => f a₁ =ᵇ a / b) → p fun a₁ => (f a₁).toRat) := by
  constructor
  · intro h f hf
    apply h
  · intro h f
    have hf := h (fun a₁ => f a₁)
    simp only [bool_exists_div, Bool.forall_eq_true, implies_true, Real.toRat_eq, forall_const] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_out_as_real₂ {p : (α₁ → α₂ → Rat) → Prop} :
    (∀ f : α₁ → α₂ → Rat, p f) ↔ (∀ f : α₁ → α₂ → Real, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.exists fun a : Int => Bool.exists fun b : Int => f a₁ a₂ =ᵇ a / b)) → p fun a₁ a₂ => (f a₁ a₂).toRat) := by
  constructor
  · intro h f hf
    apply h
  · intro h f
    have hf := h (fun a₁ a₂ => f a₁ a₂)
    simp only [bool_exists_div, Bool.forall_eq_true, implies_true, Real.toRat_eq, forall_const] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_out_as_real₃ {p : (α₁ → α₂ → α₃ → Rat) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → Rat, p f) ↔ (∀ f : α₁ → α₂ → α₃ → Real, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.forall (fun a₃ => Bool.exists fun a : Int => Bool.exists fun b : Int => f a₁ a₂ a₃ =ᵇ a / b))) → p fun a₁ a₂ a₃ => (f a₁ a₂ a₃).toRat) := by
  constructor
  · intro h f hf
    apply h
  · intro h f
    have hf := h (fun a₁ a₂ a₃ => f a₁ a₂ a₃)
    simp only [bool_exists_div, Bool.forall_eq_true, implies_true, Real.toRat_eq, forall_const] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_out_as_real₄ {p : (α₁ → α₂ → α₃ → α₄ → Rat) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → Rat, p f) ↔ (∀ f : α₁ → α₂ → α₃ → α₄ → Real, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.forall (fun a₃ => Bool.forall (fun a₄ => Bool.exists fun a : Int => Bool.exists fun b : Int => f a₁ a₂ a₃ a₄ =ᵇ a / b)))) → p fun a₁ a₂ a₃ a₄ => (f a₁ a₂ a₃ a₄).toRat) := by
  constructor
  · intro h f hf
    apply h
  · intro h f
    have hf := h (fun a₁ a₂ a₃ a₄ => f a₁ a₂ a₃ a₄)
    simp only [bool_exists_div, Bool.forall_eq_true, implies_true, Real.toRat_eq, forall_const] at hf
    exact hf

@[embedding ↓]
theorem forall_rat_out_as_real₅ {p : (α₁ → α₂ → α₃ → α₄ → Rat) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → Rat, p f) ↔ (∀ f : α₁ → α₂ → α₃ → α₄ → Real, Bool.forall (fun a₁ => Bool.forall (fun a₂ => Bool.forall (fun a₃ => Bool.forall (fun a₄ => Bool.exists fun a : Int => Bool.exists fun b : Int => f a₁ a₂ a₃ a₄ =ᵇ a / b)))) → p fun a₁ a₂ a₃ a₄ => (f a₁ a₂ a₃ a₄).toRat) := by
  constructor
  · intro h f hf
    apply h
  · intro h f
    have hf := h (fun a₁ a₂ a₃ a₄ => f a₁ a₂ a₃ a₄)
    simp only [bool_exists_div, Bool.forall_eq_true, implies_true, Real.toRat_eq, forall_const] at hf
    exact hf

public meta section

open Lean Meta Simp

/-- Whether `b` is the guard of a real that is a rational (see `exists_div_of_bool`). -/
def isRatBaseGuard : Expr → Bool
  | mkApp2 (.const ``Bool.exists _) (.const ``Int []) (.lam _ _ (
    mkApp2 (.const ``Bool.exists _) (.const ``Int []) (.lam _ _ (
    mkApp4 (.const ``Bool.eq _) (.const ``Real []) _ _ (mkApp6 (.const ``HDiv.hDiv _) ..)) _)) _) =>
    true
  | _ => false

/-- Whether `b` is the guard of a rational (see `isRatBaseGuard`), `Bool.forall fun a => b'` for a
guard `b'`, or `g.imp b'` for guards `g` of a rational and `b'`. -/
partial def isRatGuard (b : Expr) : Bool :=
  isRatBaseGuard b || match b with
  | mkApp2 (.const ``Bool.forall _) _ (.lam _ _ b _) => isRatGuard b
  | mkApp2 (.const ``Bool.imp []) g b => isRatBaseGuard g && isRatGuard b
  | _ => false

/-- The fact that the proof `h` of `b = true` provides for the guard `b` (see `isRatGuard`):
`∃ a b : Int, x = a / b`, `∀ a, p a` for `Bool.forall fun a => b'` and the fact `p a` of `b'`, and
`(∃ a b : Int, x = a / b) → p` for `g.imp b'` and the fact `p` of `b'`. -/
partial def ratGuardFact (h b : Expr) : MetaM Expr := do
  match b with
  | mkApp2 (.const ``Bool.forall [u]) α p@(.lam n _ _ bi) =>
    withLocalDecl n bi α fun a => do
      let h' := mkApp4 (.const ``Smt.Reconstruct.Quant.forall_elim [u]) α p h a
      mkLambdaFVars #[a] (← ratGuardFact h' (p.beta #[a]))
  | mkApp2 (.const ``Bool.imp []) g b' =>
    let gFact ← ratGuardFact (← mkFreshExprMVar (← mkEq g (.const ``true []))) g
    withLocalDeclD `h (← inferType gFact) fun hg => do
        let hg' ← mkAppM ``bool_of_exists_div #[hg]
        let h' ← mkAppM ``Smt.Reconstruct.Bool.modus_ponens #[hg', h]
        mkLambdaFVars #[hg] (← ratGuardFact h' b')
  | _ => mkAppM ``exists_div_of_bool #[h]

/-- Simplify `q` with the theorem `h`, a fact of a guard. -/
def withRatGuardFact (h : Expr) (q : Expr) : SimpM Result := do
  Simp.withFreshCache do
    let ctx ← Simp.getContext
    let s ← (← Simp.getSimpTheorems).addTheorem (.other `guard) h (config := ctx.indexConfig)
    Simp.withSimpTheorems s (simp q)

/-- Simplify the conclusion `q` of an implication `b = true → q` with the fact of the guard `b`
(see `ratGuardFact`), e.g., to discharge the side condition of `Real.cast_toRat`. -/
def addRatGuardFact : Simproc := fun e => do
  let .forallE n p q bi := e | return .continue
  if q.hasLooseBVars then return .continue
  let rp ← simp p
  let some (_, b, t) := rp.expr.eq? | return .continue
  if !t.isConstOf ``true || !isRatGuard b then return .continue
  let r ← Meta.withLocalDeclD n rp.expr fun hp => do
    let rq ← withRatGuardFact (← ratGuardFact hp b) q
    match rq.proof? with
    | none    => mkImpCongr e rp rq
    | some hq =>
      let hq ← mkLambdaFVars #[hp] hq
      return { expr := .forallE n rp.expr rq.expr bi, proof? := ← mkImpCongrCtx (← rp.getProof) hq }
  return .done r

/-- Simplify `q` in the Boolean implication `b.imp q` with the fact of the guard `b`. -/
def addRatGuardFactImp : Simproc := fun e => do
  let_expr Bool.imp b q := e | return .continue
  let rb ← simp b
  if !isRatGuard rb.expr then return .continue
  let r ← Meta.withLocalDeclD `h (← mkEq rb.expr (.const ``true [])) fun hb => do
    let rq ← withRatGuardFact (← ratGuardFact hb rb.expr) q
    let proof := mkApp6 (.const ``Bool.imp_congr_ctx []) b rb.expr q rq.expr (← rb.getProof)
      (← mkLambdaFVars #[hb] (← rq.getProof))
    return { expr := mkApp2 (.const ``Bool.imp []) rb.expr rq.expr, proof? := proof }
  return .done r

simproc ↓ [embedding] add_rat_guard_fact (_ → _) :=
  addRatGuardFact

simproc ↓ [embedding] add_rat_guard_fact_imp (Bool.imp _ _) :=
  addRatGuardFactImp

end

end Smt.Preprocess.Embedding
