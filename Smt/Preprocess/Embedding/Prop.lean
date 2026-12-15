/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Simp
public import Qq
public meta import Qq
public import Smt.Preprocess.Embedding.Attribute
public meta import Smt.Preprocess.Embedding.Attribute
public import Smt.Reconstruct.Bool.Core
public meta import Smt.Reconstruct.Bool.Core
public meta import Smt.Reconstruct.Bool.Bridge
public import Smt.Reconstruct.BitVec.Core
public import Smt.Reconstruct.Int.Core
public import Smt.Reconstruct.String.Core

/-!
# Embedding propositions into Booleans

SMT-LIB's `Bool` sort is Lean's `Bool`: translation and proof reconstruction work with Boolean
formulas, and a proof of a formula `b` is a proof of `b = true`. The embedding turns every
hypothesis `h : p` into `h' : decide p = true`, and the `embedding` theorems then turn it into
`h' : b = true` in a single pass (see `Smt.Preprocess.embedding`):

* They turn propositional variables `x : Prop` into Boolean ones `x : Bool`, whose occurrences
  become `x = true`, and likewise for the arguments and results of functions.
* They push `decide p` into the connectives, quantifiers, and atoms of `p`, which yields the Boolean
  formula `b`:

| proposition    | Boolean formula                          |
|----------------|------------------------------------------|
| `¬p`, `p ∧ q`, `p ∨ q` | `!b`, `b₁ && b₂`, `b₁ \|\| b₂`   |
| `p → q`        | `b₁.imp b₂`                              |
| `p ↔ q`, `p = q`, `p ≠ q` | `Bool.eq b₁ b₂`, `Bool.ne b₁ b₂` |
| `b = true`     | `b`                                      |
| `x = y`, `x ≠ y` | `Bool.eq x y`, `Bool.ne x y`           |
| `∀ x, p x`     | `Bool.forall fun x => b x`               |
| `∃ x, p x`     | `Bool.exists fun x => b x`               |
| `if p then x else y` | `bif b then x else y`              |
| `x < y`, `x ≤ y`, `x > y`, `x ≥ y` | `x.blt y`, `x.ble y`, `x.bgt y`, `x.bge y` (`x.ult y`, … on bit-vectors) |
| other atom `p` | `decide p`                               |

The equalities `Bool.eq x y` and the atoms `decide p` use the same instances as proof
reconstruction: the default ones, or classical ones if there are none (see
`Smt.Reconstruct.Bool.mkBoolEq` and `Smt.Reconstruct.Bool.decideInst`). The theorems that embed
natural numbers and rationals (see `Smt.Preprocess.Embedding.Nat` and
`Smt.Preprocess.Embedding.Rat`) likewise rewrite these Boolean formulas.

These are the Boolean formulas that proof reconstruction builds from SMT-LIB terms, so that the
formulas it reconstructs from cvc5's proofs are syntactically equal to the hypotheses.
-/

public section

namespace Smt.Preprocess.Embedding

/-! ### Propositional variables and functions -/

@[embedding ↓]
theorem forall_prop_as_bool {p : Prop → Prop} : (∀ x : Prop, p x) ↔ (∀ x : Bool, p (x = true)) :=
  ⟨fun h x => h _, fun h x => by
    have hx := h (@decide x (Classical.propDecidable x))
    rwa [@decide_eq_true_eq x (Classical.propDecidable x)] at hx⟩

@[embedding ↓]
theorem exists_prop_as_bool {p : Prop → Prop} : (∃ x : Prop, p x) ↔ (∃ x : Bool, p (x = true)) :=
  ⟨fun ⟨x, hx⟩ => ⟨@decide x (Classical.propDecidable x), by rwa [@decide_eq_true_eq x (Classical.propDecidable x)]⟩,
   fun ⟨_, hx⟩ => ⟨_, hx⟩⟩

@[embedding ↓]
theorem forall_prop_in_as_bool₁ {p : (Prop → α₁) → Prop} :
    (∀ f : Prop → α₁, p f) ↔ (∀ f : Bool → α₁, p fun x => f (@decide x (Classical.propDecidable x))) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun x => f (x = true)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_in_as_bool₂ {p : (α₁ → Prop → α₂) → Prop} :
    (∀ f : α₁ → Prop → α₂, p f) ↔ (∀ f : α₁ → Bool → α₂, p fun a₁ x => f a₁ (@decide x (Classical.propDecidable x))) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ x => f a₁ (x = true)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_in_as_bool₃ {p : (α₁ → α₂ → Prop → α₃) → Prop} :
    (∀ f : α₁ → α₂ → Prop → α₃, p f) ↔
    (∀ f : α₁ → α₂ → Bool → α₃, p fun a₁ a₂ x => f a₁ a₂ (@decide x (Classical.propDecidable x))) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ x => f a₁ a₂ (x = true)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_in_as_bool₄ {p : (α₁ → α₂ → α₃ → Prop → α₄) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → Prop → α₄, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → Bool → α₄, p fun a₁ a₂ a₃ x => f a₁ a₂ a₃ (@decide x (Classical.propDecidable x))) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ x => f a₁ a₂ a₃ (x = true)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_in_as_bool₅ {p : (α₁ → α₂ → α₃ → α₄ → Prop → α₅) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → Prop → α₅, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → α₄ → Bool → α₅, p fun a₁ a₂ a₃ a₄ x => f a₁ a₂ a₃ a₄ (@decide x (Classical.propDecidable x))) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ a₄ x => f a₁ a₂ a₃ a₄ (x = true)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_in_as_bool₆ {p : (α₁ → α₂ → α₃ → α₄ → α₅ → Prop → α₆) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → α₅ → Prop → α₆, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → α₄ → α₅ → Bool → α₆,
      p fun a₁ a₂ a₃ a₄ a₅ x => f a₁ a₂ a₃ a₄ a₅ (@decide x (Classical.propDecidable x))) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ a₄ a₅ x => f a₁ a₂ a₃ a₄ a₅ (x = true)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_out_as_bool₁ {p : (α₁ → Prop) → Prop} :
    (∀ f : α₁ → Prop, p f) ↔ (∀ f : α₁ → Bool, p fun a₁ => f a₁ = true) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ => @decide (f a₁) (Classical.propDecidable _)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_out_as_bool₂ {p : (α₁ → α₂ → Prop) → Prop} :
    (∀ f : α₁ → α₂ → Prop, p f) ↔ (∀ f : α₁ → α₂ → Bool, p fun a₁ a₂ => f a₁ a₂ = true) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ => @decide (f a₁ a₂) (Classical.propDecidable _)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_out_as_bool₃ {p : (α₁ → α₂ → α₃ → Prop) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → Prop, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → Bool, p fun a₁ a₂ a₃ => f a₁ a₂ a₃ = true) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ => @decide (f a₁ a₂ a₃) (Classical.propDecidable _)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_out_as_bool₄ {p : (α₁ → α₂ → α₃ → α₄ → Prop) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → Prop, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → α₄ → Bool, p fun a₁ a₂ a₃ a₄ => f a₁ a₂ a₃ a₄ = true) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ a₄ => @decide (f a₁ a₂ a₃ a₄) (Classical.propDecidable _)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_out_as_bool₅ {p : (α₁ → α₂ → α₃ → α₄ → α₅ → Prop) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → α₅ → Prop, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → α₄ → α₅ → Bool, p fun a₁ a₂ a₃ a₄ a₅ => f a₁ a₂ a₃ a₄ a₅ = true) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ a₄ a₅ => @decide (f a₁ a₂ a₃ a₄ a₅) (Classical.propDecidable _)
    simp only [decide_eq_true_eq] at hf
    exact hf

@[embedding ↓]
theorem forall_prop_out_as_bool₆ {p : (α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Prop) → Prop} :
    (∀ f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Prop, p f) ↔
    (∀ f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Bool,
      p fun a₁ a₂ a₃ a₄ a₅ a₆ => f a₁ a₂ a₃ a₄ a₅ a₆ = true) := by
  constructor
  · intro h f
    apply h
  · intro h f
    have hf := h fun a₁ a₂ a₃ a₄ a₅ a₆ => @decide (f a₁ a₂ a₃ a₄ a₅ a₆) (Classical.propDecidable _)
    simp only [decide_eq_true_eq] at hf
    exact hf

/-! ### Propositions as Boolean formulas

The theorems push `decide` into propositions and decide the parts with the given instances. The
simprocs below apply them with the default instances of the parts, or classical ones if there are
none, as proof reconstruction does (see `Smt.Reconstruct.Bool.decideInst`). The simproc
`decideInstance` replaces the instances of the remaining atoms in the same way, and `decideEq` decides
equalities of data with the instances of proof reconstruction. -/

universe u

variable {p q : Prop} {α : Sort u}

@[embedding ↓] theorem decide_True' {h : Decidable True} : @decide True h := by simp
@[embedding ↓] theorem decide_False' {h : Decidable False} : @decide False h = false := by simp

theorem decide_not' {h : Decidable (¬p)} (hp : Decidable p) : @decide (¬p) h = !@decide p hp := by
  apply Bool.eq_iff_iff.mpr; simp
theorem decide_and' {h : Decidable (p ∧ q)} (hp : Decidable p) (hq : Decidable q) :
    @decide (p ∧ q) h = (@decide p hp && @decide q hq) := by
  apply Bool.eq_iff_iff.mpr; simp
theorem decide_or' {h : Decidable (p ∨ q)} (hp : Decidable p) (hq : Decidable q) :
    @decide (p ∨ q) h = (@decide p hp || @decide q hq) := by
  apply Bool.eq_iff_iff.mpr; simp
theorem decide_imp' {h : Decidable (p → q)} (hp : Decidable p) (hq : Decidable q) :
    @decide (p → q) h = (@decide p hp).imp (@decide q hq) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.imp_eq_true]
theorem decide_iff' {h : Decidable (p ↔ q)} (hp : Decidable p) (hq : Decidable q) :
    @decide (p ↔ q) h = (@decide p hp =ᵇ @decide q hq) := by
  apply Bool.eq_iff_iff.mpr; simp
theorem decide_prop_eq {h : Decidable (p = q)} (hp : Decidable p) (hq : Decidable q) :
    @decide (p = q) h = (@decide p hp =ᵇ @decide q hq) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, decide_eq_decide]
  exact ⟨fun h => h ▸ Iff.rfl, propext⟩

@[embedding ↓ high] theorem decide_bool_eq_true {b : Bool} {h : Decidable (b = true)} :
    @decide (b = true) h = b := by
  cases b <;> simp
theorem decide_eq' {a b : α} {h : Decidable (a = b)} (inst : DecidableEq α) :
    @decide (a = b) h = @Bool.eq α inst a b :=
  congrArg (@decide (a = b)) (Subsingleton.elim h (inst a b))
theorem decide_ne' {a b : α} {h : Decidable (a ≠ b)} (inst : DecidableEq α) :
    @decide (a ≠ b) h = @Bool.ne α inst a b :=
  @decide_not (a = b) (inst a b) h
theorem decide_prop_ne {h : Decidable (p ≠ q)} (hp : Decidable p) (hq : Decidable q) :
    @decide (p ≠ q) h = Bool.ne (@decide p hp) (@decide q hq) :=
  (@decide_not (p = q) (Classical.propDecidable _) h).trans
    (congrArg not (@decide_prop_eq p q (Classical.propDecidable _) hp hq))

theorem decide_ite' {c : Prop} {hc : Decidable c} {h : Decidable (@ite Prop c hc p q)}
    (hp : Decidable p) (hq : Decidable q) :
    @decide (@ite Prop c hc p q) h = (bif @decide c hc then @decide p hp else @decide q hq) := by
  by_cases hc : c
  · simp [hc]
  · simp [hc]

theorem decide_forall' {P : α → Prop} {h : Decidable (∀ x, P x)} (hP : ∀ x, Decidable (P x)) :
    @decide (∀ x, P x) h = Bool.forall fun x => @decide (P x) (hP x) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.forall_eq_true]

theorem decide_exists' {P : α → Prop} {h : Decidable (∃ x, P x)} (hP : ∀ x, Decidable (P x)) :
    @decide (∃ x, P x) h = Bool.exists fun x => @decide (P x) (hP x) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.exists_eq_true]

theorem decide_forall_prop {P : Prop → Prop} {h : Decidable (∀ x, P x)}
    (h' : Decidable (∀ x : Bool, P (x = true))) :
    @decide (∀ x, P x) h = @decide (∀ x : Bool, P (x = true)) h' := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact forall_prop_as_bool

theorem decide_exists_prop {P : Prop → Prop} {h : Decidable (∃ x, P x)}
    (h' : Decidable (∃ x : Bool, P (x = true))) :
    @decide (∃ x, P x) h = @decide (∃ x : Bool, P (x = true)) h' := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact exists_prop_as_bool

/-! Comparisons are decided with the Boolean comparisons that reconstruct SMT-LIB's comparisons. The
ones on rationals and reals are in `Smt.Preprocess.Embedding.Prop.Rat` and
`Smt.Preprocess.Embedding.Prop.Real`. -/

section

variable {x y : Int}

@[embedding ↓] theorem decide_int_lt {h : Decidable (x < y)} : @decide (x < y) h = x.blt y :=
  decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_int_le {h : Decidable (x ≤ y)} : @decide (x ≤ y) h = x.ble y :=
  decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_int_gt {h : Decidable (x > y)} : @decide (x > y) h = x.bgt y :=
  decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_int_ge {h : Decidable (x ≥ y)} : @decide (x ≥ y) h = x.bge y :=
  decide_eq_decide.mpr Iff.rfl

end

section

variable {x y : String}

@[embedding ↓] theorem decide_string_lt {h : Decidable (x < y)} : @decide (x < y) h = x.blt y :=
  decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_string_le {h : Decidable (x ≤ y)} : @decide (x ≤ y) h = x.ble y :=
  decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_string_gt {h : Decidable (x > y)} : @decide (x > y) h = x.bgt y :=
  decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_string_ge {h : Decidable (x ≥ y)} : @decide (x ≥ y) h = x.bge y :=
  decide_eq_decide.mpr Iff.rfl

end

section

variable {w : Nat} {x y : BitVec w}

@[embedding ↓] theorem decide_bitVec_lt {h : Decidable (x < y)} : @decide (x < y) h = x.ult y := by
  rw [BitVec.ult_eq_decide_lt]; exact decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_bitVec_le {h : Decidable (x ≤ y)} : @decide (x ≤ y) h = x.ule y := by
  rw [BitVec.ule_eq_decide_le]; exact decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_bitVec_gt {h : Decidable (x > y)} : @decide (x > y) h = x.ugt y := by
  rw [BitVec.ugt, BitVec.ult_eq_decide_lt]; exact decide_eq_decide.mpr Iff.rfl
@[embedding ↓] theorem decide_bitVec_ge {h : Decidable (x ≥ y)} : @decide (x ≥ y) h = x.uge y := by
  rw [BitVec.uge, BitVec.ule_eq_decide_le]; exact decide_eq_decide.mpr Iff.rfl

end

theorem decide_instance {p : Prop} (h h' : Decidable p) : @decide p h = @decide p h' :=
  congrArg (@decide p) (Subsingleton.elim h h')

theorem ite_eq_cond {c : Prop} {h : Decidable c} {x y : α} :
    @ite α c h x y = (bif @decide c h then x else y) :=
  (Bool.cond_decide c x y).symm

end Smt.Preprocess.Embedding

public meta section

namespace Smt.Preprocess.Embedding

open Lean Meta Simp Qq
open Smt.Reconstruct.Bool (decideInst)

/-- Turn `decide (¬p)` into `!decide p`. -/
simproc ↓ [embedding] decideNot (decide (¬_)) := fun e => do
  let_expr Decidable.decide np h := e | return .continue
  let_expr Not p := np | return .continue
  let p : Q(Prop) ← pure p
  let h : Q(Decidable (¬$p)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  return .visit { expr := q(!@decide $p $hp), proof? := q(@decide_not' $p $h $hp) }

/-- Turn `decide (p ∧ q)` into `decide p && decide q`. -/
simproc ↓ [embedding] decideAnd (decide (_ ∧ _)) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let_expr And p q := pq | return .continue
  let p : Q(Prop) ← pure p
  let q : Q(Prop) ← pure q
  let h : Q(Decidable ($p ∧ $q)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  let hq : Q(Decidable $q) ← decideInst q
  return .visit { expr := q(@decide $p $hp && @decide $q $hq),
                  proof? := q(@decide_and' $p $q $h $hp $hq) }

/-- Turn `decide (p ∨ q)` into `decide p || decide q`. -/
simproc ↓ [embedding] decideOr (decide (_ ∨ _)) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let_expr Or p q := pq | return .continue
  let p : Q(Prop) ← pure p
  let q : Q(Prop) ← pure q
  let h : Q(Decidable ($p ∨ $q)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  let hq : Q(Decidable $q) ← decideInst q
  return .visit { expr := q(@decide $p $hp || @decide $q $hq),
                  proof? := q(@decide_or' $p $q $h $hp $hq) }

/-- Turn the implication `decide (p → q)` into `(decide p).imp (decide q)`. -/
simproc ↓ [embedding] decideImp (decide _) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let .forallE _ p q _ := pq | return .continue
  if q.hasLooseBVars || !(← isProp p) then return .continue
  let p : Q(Prop) ← pure p
  let q : Q(Prop) ← pure q
  let h : Q(Decidable ($p → $q)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  let hq : Q(Decidable $q) ← decideInst q
  return .visit { expr := q((@decide $p $hp).imp (@decide $q $hq)),
                  proof? := q(@decide_imp' $p $q $h $hp $hq) }

/-- Turn `decide (p ↔ q)` into `decide (decide p = decide q)`. -/
simproc ↓ [embedding] decideIff (decide (_ ↔ _)) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let_expr Iff p q := pq | return .continue
  let p : Q(Prop) ← pure p
  let q : Q(Prop) ← pure q
  let h : Q(Decidable ($p ↔ $q)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  let hq : Q(Decidable $q) ← decideInst q
  return .visit { expr := q(@decide $p $hp =ᵇ @decide $q $hq),
                  proof? := q(@decide_iff' $p $q $h $hp $hq) }

/-- Turn `decide (p = q)` for propositions `p` and `q` into `decide (decide p = decide q)`. -/
simproc ↓ [embedding] decidePropEq (decide (_ = _)) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let_expr Eq β p q := pq | return .continue
  if !β.isProp then return .continue
  let p : Q(Prop) ← pure p
  let q : Q(Prop) ← pure q
  let h : Q(Decidable ($p = $q)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  let hq : Q(Decidable $q) ← decideInst q
  return .visit { expr := q(@decide $p $hp =ᵇ @decide $q $hq),
                  proof? := q(@decide_prop_eq $p $q $h $hp $hq) }

/-- Turn `decide (a ≠ b)` into `Bool.ne a b`, SMT-LIB's `distinct`, with the instance of proof
reconstruction (see `Smt.Reconstruct.Bool.mkBoolNe`), and `decide (p ≠ q)` for propositions `p` and
`q` into `Bool.ne (decide p) (decide q)`. -/
simproc ↓ [embedding] decideNe (decide (_ ≠ _)) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let_expr Ne α a b := pq | return .continue
  if α.isProp then
    let p : Q(Prop) ← pure a
    let q : Q(Prop) ← pure b
    let h : Q(Decidable ($p ≠ $q)) ← pure h
    let hp : Q(Decidable $p) ← decideInst p
    let hq : Q(Decidable $q) ← decideInst q
    return .visit { expr := q(Bool.ne (@decide $p $hp) (@decide $q $hq)),
                    proof? := q(@decide_prop_ne $p $q $h $hp $hq) }
  let u ← getLevel α
  let inst ← Smt.Reconstruct.Bool.decEqInst α
  return .visit { expr := mkApp4 (.const ``Bool.ne [u]) α inst a b,
                  proof? := mkApp5 (.const ``decide_ne' [u]) α a b h inst }

/-- Turn `decide (if c then p else q)` for propositions `p` and `q` into
`bif decide c then decide p else decide q`. -/
simproc ↓ [embedding] decideIte (decide (ite _ _ _)) := fun e => do
  let_expr Decidable.decide pq h := e | return .continue
  let_expr ite α c hc p q := pq | return .continue
  if !α.isProp then return .continue
  let c : Q(Prop) ← pure c
  let hc : Q(Decidable $c) ← pure hc
  let p : Q(Prop) ← pure p
  let q : Q(Prop) ← pure q
  let h : Q(Decidable (@ite Prop $c $hc $p $q)) ← pure h
  let hp : Q(Decidable $p) ← decideInst p
  let hq : Q(Decidable $q) ← decideInst q
  return .visit { expr := q(bif @decide $c $hc then @decide $p $hp else @decide $q $hq),
                  proof? := q(@decide_ite' $p $q $c $hc $h $hp $hq) }

/-- Turn `decide (∀ x, p x)` into `Bool.forall fun x => decide (p x)`. Propositional variables
`x : Prop` become Boolean ones, and quantifiers over proofs are atoms. -/
simproc ↓ [embedding] decideForall (decide _) := fun e => do
  let_expr Decidable.decide p h := e | return .continue
  let .forallE n t body bi := p | return .continue
  -- `p → q` is an implication, see `decideImp`.
  if !body.hasLooseBVars && (← isProp t) then return .continue
  let lp := Expr.lam n t body bi
  if t.isProp then
    -- `∀ x : Bool, p (x = true)`
    let pb ← withLocalDecl n bi (.const ``Bool []) fun x => do
      mkForallFVars #[x] (body.instantiate1 (← mkEq x (.const ``true [])))
    let hb ← decideInst pb
    return .visit { expr := mkApp2 (.const ``Decidable.decide []) pb hb,
                    proof? := mkApp3 (.const ``decide_forall_prop []) lp h hb }
  if ← isProp t then return .continue
  let u ← getLevel t
  -- `fun x => decide (p x)` and the instances `fun x => decideInst (p x)`
  let (lb, hp) ← withLocalDecl n bi t fun x => do
    let px := (body.instantiate1 x).headBeta
    let hx ← decideInst px
    return (← mkLambdaFVars #[x] (mkApp2 (.const ``Decidable.decide []) px hx), ← mkLambdaFVars #[x] hx)
  return .visit { expr := mkApp2 (.const ``Bool.forall [u]) t lb,
                  proof? := mkApp4 (.const ``decide_forall' [u]) t lp h hp }

/-- Turn `decide (∃ x, p x)` into `Bool.exists fun x => decide (p x)`. Propositional variables
`x : Prop` become Boolean ones, and quantifiers over proofs are atoms. -/
simproc ↓ [embedding] decideExists (decide (Exists _)) := fun e => do
  let_expr Decidable.decide p h := e | return .continue
  let_expr Exists t lp := p | return .continue
  let .lam n _ body bi := lp | return .continue
  if t.isProp then
    -- `∃ x : Bool, p (x = true)`
    let pb ← withLocalDecl n bi (.const ``Bool []) fun x => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] (body.instantiate1 (← mkEq x (.const ``true [])))]
    let hb ← decideInst pb
    return .visit { expr := mkApp2 (.const ``Decidable.decide []) pb hb,
                    proof? := mkApp3 (.const ``decide_exists_prop []) lp h hb }
  if ← isProp t then return .continue
  let u ← getLevel t
  -- `fun x => decide (p x)` and the instances `fun x => decideInst (p x)`
  let (lb, hp) ← withLocalDecl n bi t fun x => do
    let px := (body.instantiate1 x).headBeta
    let hx ← decideInst px
    return (← mkLambdaFVars #[x] (mkApp2 (.const ``Decidable.decide []) px hx), ← mkLambdaFVars #[x] hx)
  return .visit { expr := mkApp2 (.const ``Bool.exists [u]) t lb,
                  proof? := mkApp4 (.const ``decide_exists' [u]) t lp h hp }

/-- Turn `decide (a = b)` for data `a` and `b` into `Bool.eq a b`, SMT-LIB's `=`, with the instance
of proof reconstruction (see `Smt.Reconstruct.Bool.mkBoolEq`). Equalities of propositions and
Booleans `b = true` are handled by the theorems above. -/
simproc ↓ [embedding] decideEq (decide (_ = _)) := fun e => do
  let_expr Decidable.decide p h := e | return .continue
  let_expr Eq β a b := p | return .continue
  if β.isProp || (← isProp β) then return .continue
  if β.isConstOf ``Bool && b.isConstOf ``true then return .continue
  let u ← getLevel β
  let inst ← Smt.Reconstruct.Bool.decEqInst β
  return .visit { expr := mkApp4 (.const ``Bool.eq [u]) β inst a b,
                  proof? := mkApp5 (.const ``decide_eq' [u]) β a b h inst }

/-- Replace the instance of `decide p`, e.g., one of the problem, by the default one, or a classical
one if there is none, as in proof reconstruction (see `Smt.Reconstruct.Bool.decideInst`). The
equalities of data are left to `decideEq`. The result is visited again, so that the simprocs above
still turn compound propositions into Boolean formulas, whichever runs first. -/
simproc ↓ [embedding] decideInstance (decide _) := fun e => do
  let_expr Decidable.decide p h := e | return .continue
  if let some (β, _, _) := p.eq? then
    if !(β.isProp || (← isProp β)) then return .continue
  let inst ← decideInst p
  if inst == h then return .continue
  return .visit { expr := mkApp2 (.const ``Decidable.decide []) p inst,
                  proof? := mkApp3 (.const ``decide_instance []) p h inst }

/-- Replace `if c then x else y` by `bif decide c then x else y` for non-propositional `x` and `y`. -/
simproc ↓ [embedding] iteToCond (ite _ _ _) := fun e => do
  let_expr ite α c h x y := e | return .continue
  if α.isProp then return .continue
  let u ← getLevel α
  return .visit { expr := mkApp4 (.const ``cond [u]) α (mkApp2 (.const ``Decidable.decide []) c h) x y,
                  proof? := mkAppN (.const ``ite_eq_cond [u]) #[α, c, h, x, y] }

end Smt.Preprocess.Embedding
