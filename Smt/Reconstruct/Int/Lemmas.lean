/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Gomes Mascarenhas, Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Int.Core

@[expose] public section

private theorem Int.mul_eq_zero_left {x y : Int} (hx : x ≠ 0) (hxy : x * y = 0) : y = 0 := by
  rewrite [Int.mul_eq_zero] at hxy
  exact hxy.resolve_left hx

namespace Smt.Reconstruct.Int

/-! The lemmas are stated over the reconstructions of SMT-LIB formulas (see
`Smt.Reconstruct.Int.Rewrite`): a proof of a formula `b` is a proof of `b = true`, except that a
proof of an equality `(= t s)` is a proof of `t = s`. -/

variable {a b c d x₁ x₂ y₁ y₂ : Int}

theorem sum_ub₁ (h₁ : a.blt b) (h₂ : c.blt d) : (a + c).blt (b + d) := by
  simp only [Int.blt_eq_true] at *; omega

theorem sum_ub₂ (h₁ : a.blt b) (h₂ : c.ble d) : (a + c).blt (b + d) := by
  simp only [Int.blt_eq_true, Int.ble_eq_true] at *; omega

theorem sum_ub₃ (h₁ : a.blt b) (h₂ : c =ᵇ d) : (a + c).blt (b + d) := by
  have h₂ := (Bool.eq.to_eq h₂); simp only [Int.blt_eq_true] at *; omega

theorem sum_ub₄ (h₁ : a.ble b) (h₂ : c.blt d) : (a + c).blt (b + d) := by
  simp only [Int.blt_eq_true, Int.ble_eq_true] at *; omega

theorem sum_ub₅ (h₁ : a.ble b) (h₂ : c.ble d) : (a + c).ble (b + d) := by
  simp only [Int.ble_eq_true] at *; omega

theorem sum_ub₆ (h₁ : a.ble b) (h₂ : c =ᵇ d) : (a + c).ble (b + d) := by
  have h₂ := (Bool.eq.to_eq h₂); simp only [Int.ble_eq_true] at *; omega

theorem sum_ub₇ (h₁ : a =ᵇ b) (h₂ : c.blt d) : (a + c).blt (b + d) := by
  have h₁ := (Bool.eq.to_eq h₁); simp only [Int.blt_eq_true] at *; omega

theorem sum_ub₈ (h₁ : a =ᵇ b) (h₂ : c.ble d) : (a + c).ble (b + d) := by
  have h₁ := (Bool.eq.to_eq h₁); simp only [Int.ble_eq_true] at *; omega

theorem sum_ub₉ (h₁ : a =ᵇ b) (h₂ : c =ᵇ d) : (a + c) =ᵇ (b + d) := by
  apply Bool.eq.of_eq
  rw [(Bool.eq.to_eq h₁), (Bool.eq.to_eq h₂)]

theorem ble_of_eq (h : a =ᵇ b) : a.ble b := by
  have h := (Bool.eq.to_eq h); simp only [Int.ble_eq_true]; omega

theorem mul_abs₁ (h₁ : x₁.abs =ᵇ y₁.abs) (h₂ : x₂.abs =ᵇ y₂.abs) :
    (x₁ * x₂).abs =ᵇ (y₁ * y₂).abs := by
  apply Bool.eq.of_eq
  rw [Int.abs_mul x₁ x₂, Int.abs_mul y₁ y₂, (Bool.eq.to_eq h₁), (Bool.eq.to_eq h₂)]

theorem mul_abs₂ (h₁ : x₁.abs.bgt y₁.abs)
    (h₂ : (x₂.abs =ᵇ y₂.abs) && !(x₂.abs =ᵇ 0)) :
    (x₁ * x₂).abs.bgt (y₁ * y₂).abs := by
  simp only [Int.bgt_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at *
  rewrite [Int.abs_mul, Int.abs_mul]
  apply Int.mul_lt_mul h₁ (Int.le_of_eq h₂.left.symm) _ (Int.abs_nonneg x₁)
  rewrite [← h₂.left]
  exact Int.lt_of_le_of_ne (Int.abs_nonneg x₂) (Ne.symm h₂.right)

theorem mul_abs₃ (h₁ : x₁.abs.bgt y₁.abs) (h₂ : x₂.abs.bgt y₂.abs) :
    (x₁ * x₂).abs.bgt (y₁ * y₂).abs := by
  simp only [Int.bgt_eq_true] at *
  rw [Int.abs_mul, Int.abs_mul]
  apply Int.mul_lt_mul' (Int.le_of_lt h₁) h₂ (Int.abs_nonneg y₂)
  cases Int.le_iff_eq_or_lt.mp (Int.abs_nonneg y₁) <;> rename_i h
  · rewrite [h]; exact h₁
  · exact Int.lt_trans h h₁

theorem int_tight_ub {i : Int} (h : i.blt c) : i.ble (c - 1) :=
  decide_eq_true (Int.le_sub_one_of_lt (of_decide_eq_true h))

theorem int_tight_lb {i : Int} (h : i.bgt c) : i.bge (c + 1) :=
  decide_eq_true (of_decide_eq_true h)

/-! The premises `x ≥ c` and `x ≤ c` of `ARITH_TRICHOTOMY` may also be written `¬(x < c)` and
`¬(x > c)`. -/

theorem bge_of_not_blt (h : !(a.blt b)) : a.bge b :=
  decide_eq_true (Int.not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) h)))

theorem ble_of_not_bgt (h : !(a.bgt b)) : a.ble b :=
  decide_eq_true (Int.not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) h)))

theorem trichotomy₁ (h₁ : a.ble b) (h₂ : !(a =ᵇ b)) : a.blt b := by
  simp only [Int.ble_eq_true, Int.blt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  omega

theorem trichotomy₂ (h₁ : a.ble b) (h₂ : a.bge b) : a =ᵇ b := by
  apply Bool.eq.of_eq
  simp only [Int.ble_eq_true, Int.bge_eq_true] at *; omega

theorem trichotomy₃ (h₁ : !(a =ᵇ b)) (h₂ : a.ble b) : a.blt b := by
  simp only [Int.ble_eq_true, Int.blt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  omega

theorem trichotomy₄ (h₁ : !(a =ᵇ b)) (h₂ : a.bge b) : a.bgt b := by
  simp only [Int.bge_eq_true, Int.bgt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  omega

theorem trichotomy₅ (h₁ : a.bge b) (h₂ : a.ble b) : a =ᵇ b := by
  apply Bool.eq.of_eq
  simp only [Int.ble_eq_true, Int.bge_eq_true] at *; omega

theorem trichotomy₆ (h₁ : a.bge b) (h₂ : !(a =ᵇ b)) : a.bgt b := by
  simp only [Int.bge_eq_true, Int.bgt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  omega

theorem abs_elim {x : Int} : x.abs =ᵇ (bif x.blt 0 then -x else x) :=
  Bool.eq.of_eq (Bool.cond_decide (x < 0) (-x) x).symm

theorem lt_eq_sub_lt_zero : (a < b) = (a - b < 0) := by
  apply propext
  constructor
  · apply Int.sub_neg_of_lt
  · apply Int.lt_of_sub_neg

theorem le_eq_sub_le_zero : (a ≤ b) = (a - b ≤ 0) := by
  apply propext
  constructor
  · exact Int.sub_nonpos_of_le
  · exact Int.le_of_sub_nonpos

theorem eq_eq_sub_eq_zero : (a = b) = (a - b = 0) := by
  simp only [Int.sub_eq_zero]

theorem ge_eq_sub_ge_zero : (a ≥ b) = (a - b ≥ 0) := by
  simp only [ge_iff_le, eq_iff_iff]
  constructor
  · exact Int.sub_nonneg_of_le
  · exact Int.le_of_sub_nonneg

theorem gt_eq_sub_gt_zero : (a > b) = (a - b > 0) := by
  simp only [gt_iff_lt, eq_iff_iff]
  constructor
  · exact Int.sub_pos_of_lt
  · exact Int.lt_of_sub_pos

theorem lt_of_sub_eq_pos {c₁ c₂ : Int} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.bgt_eq_true] at hc₁ hc₂
  have {c x y : Int} (hc : c > 0) : (c * (x - y) < 0) = (x - y < 0) := by
    rw (config := { occs := .pos [1] }) [← Int.mul_zero c, Int.mul_lt_mul_left hc]
  simp only [Int.blt]; apply decide_eq_decide.mpr; apply Iff.of_eq
  rw [lt_eq_sub_lt_zero, @lt_eq_sub_lt_zero b₁, ← this hc₁, ← this hc₂, h]

theorem lt_of_sub_eq_neg {c₁ c₂ : Int} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.blt_eq_true] at hc₁ hc₂
  rewrite [← Int.mul_eq_mul_left_iff (by decide : -1 ≠ 0), ← Int.mul_assoc (-1), ← Int.mul_assoc (-1)] at h
  exact (Bool.eq.to_eq (lt_of_sub_eq_pos (by simp only [Int.bgt_eq_true]; omega) (by simp only [Int.bgt_eq_true]; omega) (Bool.eq.of_eq h)))

theorem le_of_sub_eq_pos {c₁ c₂ : Int} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.bgt_eq_true] at hc₁ hc₂
  have {c x y : Int} (hc : c > 0) : (c * (x - y) ≤ 0) = (x - y ≤ 0) := by
    rw (config := { occs := .pos [1] }) [← Int.mul_zero c, Int.mul_le_mul_left hc]
  simp only [Int.ble]; apply decide_eq_decide.mpr; apply Iff.of_eq
  rw [le_eq_sub_le_zero, @le_eq_sub_le_zero b₁, ← this hc₁, ← this hc₂, h]

theorem le_of_sub_eq_neg {c₁ c₂ : Int} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.blt_eq_true] at hc₁ hc₂
  rewrite [← Int.mul_eq_mul_left_iff (by decide : -1 ≠ 0), ← Int.mul_assoc (-1), ← Int.mul_assoc (-1)] at h
  exact (Bool.eq.to_eq (le_of_sub_eq_pos (by simp only [Int.bgt_eq_true]; omega) (by simp only [Int.bgt_eq_true]; omega) (Bool.eq.of_eq h)))

theorem eq_of_sub_eq {c₁ c₂ : Int} (hc₁ : !(c₁ =ᵇ 0)) (hc₂ : !(c₂ =ᵇ 0)) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁ =ᵇ a₂) =ᵇ (b₁ =ᵇ b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc₁ hc₂
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  apply Iff.intro
  · intro ha
    rewrite [ha, Int.sub_self, Int.mul_zero, eq_comm, Int.mul_eq_zero] at h
    omega
  · intro hb
    rewrite [hb, Int.sub_self, Int.mul_zero, Int.mul_eq_zero] at h
    omega

theorem ge_of_sub_eq_pos {c₁ c₂ : Int} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.bgt_eq_true] at hc₁ hc₂
  have {c x y : Int} (hc : c > 0) : (c * (x - y) ≥ 0) = (x - y ≥ 0) := by
    rw (config := { occs := .pos [1] }) [← Int.mul_zero c, ge_iff_le, Int.mul_le_mul_left hc]
  simp only [Int.bge]; apply decide_eq_decide.mpr; apply Iff.of_eq
  rw [ge_eq_sub_ge_zero, @ge_eq_sub_ge_zero b₁, ← this hc₁, ← this hc₂, h]

theorem ge_of_sub_eq_neg {c₁ c₂ : Int} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.blt_eq_true] at hc₁ hc₂
  rewrite [← Int.mul_eq_mul_left_iff (by decide : -1 ≠ 0), ← Int.mul_assoc (-1), ← Int.mul_assoc (-1)] at h
  exact (Bool.eq.to_eq (ge_of_sub_eq_pos (by simp only [Int.bgt_eq_true]; omega) (by simp only [Int.bgt_eq_true]; omega) (Bool.eq.of_eq h)))

theorem gt_of_sub_eq_pos {c₁ c₂ : Int} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.bgt_eq_true] at hc₁ hc₂
  have {c x y : Int} (hc : c > 0) : (c * (x - y) > 0) = (x - y > 0) := by
    rw (config := { occs := .pos [1] }) [← Int.mul_zero c, gt_iff_lt, Int.mul_lt_mul_left hc]
  simp only [Int.bgt]; apply decide_eq_decide.mpr; apply Iff.of_eq
  rw [gt_eq_sub_gt_zero, @gt_eq_sub_gt_zero b₁, ← this hc₁, ← this hc₂, h]

theorem gt_of_sub_eq_neg {c₁ c₂ : Int} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Int.blt_eq_true] at hc₁ hc₂
  rewrite [← Int.mul_eq_mul_left_iff (by decide : -1 ≠ 0), ← Int.mul_assoc (-1), ← Int.mul_assoc (-1)] at h
  exact (Bool.eq.to_eq (gt_of_sub_eq_pos (by simp only [Int.bgt_eq_true]; omega) (by simp only [Int.bgt_eq_true]; omega) (Bool.eq.of_eq h)))

theorem mul_sign₁ (ha : a.blt 0) (hb : b.blt 0) : (a * b).bgt 0 := by
  simp only [Int.blt_eq_true, Int.bgt_eq_true] at *
  have h := Int.mul_lt_mul_of_neg_right ha hb
  simp at h
  exact h

theorem mul_sign₃ (ha : a.blt 0) (hb : b.bgt 0) : (a * b).blt 0 := by
  simp only [Int.blt_eq_true, Int.bgt_eq_true] at *
  have h := Int.mul_lt_mul_of_pos_right ha hb
  simp at h
  exact h

theorem mul_sign₄ (ha : a.bgt 0) (hb : b.blt 0) : (a * b).blt 0 := by
  simp only [Int.blt_eq_true, Int.bgt_eq_true] at *
  have h := Int.mul_lt_mul_of_pos_left hb ha
  simp at h
  exact h

theorem mul_sign₆ (ha : a.bgt 0) (hb : b.bgt 0) : (a * b).bgt 0 := by
  simp only [Int.bgt_eq_true] at *
  have h := Int.mul_lt_mul_of_pos_left hb ha
  simp at h
  exact h

theorem mul_sign₀ (ha : !(a =ᵇ 0)) : (a * a).bgt 0 :=
  match Int.lt_trichotomy a 0 with
  | .inl hn         => mul_sign₁ (decide_eq_true hn) (decide_eq_true hn)
  | .inr (.inl hz)  => absurd hz (Bool.not_decide_eq_true_iff.mp ha)
  | .inr (.inr hp)  => mul_sign₆ (decide_eq_true hp) (decide_eq_true hp)

theorem mul_sign₂ (ha : a.blt 0) (hb : !(b =ᵇ 0)) :
    (a * b * b).blt 0 :=
  match Int.lt_trichotomy b 0 with
  | .inl hn         => mul_sign₄ (mul_sign₁ ha (decide_eq_true hn)) (decide_eq_true hn)
  | .inr (.inl hz)  => absurd hz (Bool.not_decide_eq_true_iff.mp hb)
  | .inr (.inr hp)  => mul_sign₃ (mul_sign₃ ha (decide_eq_true hp)) (decide_eq_true hp)

theorem mul_sign₅ (ha : a.bgt 0) (hb : !(b =ᵇ 0)) :
    (a * b * b).bgt 0 :=
  match Int.lt_trichotomy b 0 with
  | .inl hn         => mul_sign₁ (mul_sign₄ ha (decide_eq_true hn)) (decide_eq_true hn)
  | .inr (.inl hz)  => absurd hz (Bool.not_decide_eq_true_iff.mp hb)
  | .inr (.inr hp)  => mul_sign₆ (mul_sign₆ ha (decide_eq_true hp)) (decide_eq_true hp)

theorem mul_pos_lt : (c.bgt 0 && a.blt b).imp ((c * a).blt (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_lt_mul_of_pos_left h.2 h.1

theorem mul_pos_le : (c.bgt 0 && a.ble b).imp ((c * a).ble (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt h.1)

theorem mul_pos_gt : (c.bgt 0 && a.bgt b).imp ((c * a).bgt (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_lt_mul_of_pos_left h.2 h.1

theorem mul_pos_ge : (c.bgt 0 && a.bge b).imp ((c * a).bge (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt h.1)

theorem mul_pos_eq : (c.bgt 0 && (a =ᵇ b)).imp (c * a =ᵇ c * b) := by
  simp only [Bool.imp_eq_true, Bool.and_eq_true, Int.bgt_eq_true, decide_eq_true_eq]
  exact fun h => by rw [h.2]

theorem mul_neg_lt : (c.blt 0 && a.blt b).imp ((c * a).bgt (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_lt_mul_of_neg_left h.2 h.1

theorem mul_neg_le : (c.blt 0 && a.ble b).imp ((c * a).bge (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_le_mul_of_nonpos_left (Int.le_of_lt h.1) h.2

theorem mul_neg_gt : (c.blt 0 && a.bgt b).imp ((c * a).blt (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_lt_mul_of_neg_left h.2 h.1

theorem mul_neg_ge : (c.blt 0 && a.bge b).imp ((c * a).ble (c * b)) :=
  Bool.decide_imp_and_of fun h => Int.mul_le_mul_of_nonpos_left (Int.le_of_lt h.1) h.2

theorem mul_neg_eq : (c.blt 0 && (a =ᵇ b)).imp (c * a =ᵇ c * b) := by
  simp only [Bool.imp_eq_true, Bool.and_eq_true, Int.blt_eq_true, decide_eq_true_eq]
  exact fun h => by rw [h.2]

/-! The bounds on the quotient `t / d` that `ARITH_REDUCTION` states for `div_total t d` and
`mod_total t d` (see `OperatorElim::eliminateOperators` in cvc5). -/

theorem div_bounds_pos {t d : Int} (h : d.bgt 0) :
    (d * (t / d)).ble t && t.blt (d * (t / d + 1)) := by
  simp only [Int.bgt_eq_true] at h
  have h₁ := Int.mul_ediv_add_emod t d
  have h₂ := Int.emod_nonneg t (Int.ne_of_gt h)
  have h₃ := Int.emod_lt_of_pos t h
  simp only [Bool.and_eq_true, Int.ble_eq_true, Int.blt_eq_true]
  rw [Int.mul_add, Int.mul_one]
  omega

theorem div_bounds_neg {t d : Int} (h : d.blt 0) :
    (d * (t / d)).ble t && t.blt (d * (t / d + -1)) := by
  simp only [Int.blt_eq_true] at h
  have h₁ := Int.mul_ediv_add_emod t d
  have h₂ := Int.emod_nonneg t (Int.ne_of_lt h)
  have h₃ := Int.emod_lt_of_pos t (Int.neg_pos_of_neg h)
  rw [Int.emod_neg] at h₃
  simp only [Bool.and_eq_true, Int.ble_eq_true, Int.blt_eq_true]
  rw [Int.mul_add, Int.mul_neg, Int.mul_one]
  omega

theorem div_bounds {t d : Int} :
    (d.bgt 0).imp ((d * (t / d)).ble t && t.blt (d * (t / d + 1))) &&
    (d.blt 0).imp ((d * (t / d)).ble t && t.blt (d * (t / d + -1))) :=
  Eq.mpr (Bool.and_eq_true _ _)
    ⟨Eq.mpr Bool.imp_eq_true div_bounds_pos, Eq.mpr Bool.imp_eq_true div_bounds_neg⟩

/-! `ARITH_REDUCTION` for the partial `div` and `mod`: the case `d = 0` is the skolem
`int_div_by_zero` (resp. `mod_by_zero`), which reconstructs as `fun x => x / 0`
(resp. `fun x => x % 0`). -/

theorem div_elim {t d : Int} : t / d =ᵇ (bif d =ᵇ 0 then (fun x => x / 0) t else t / d) := by
  apply Bool.eq.of_eq
  rw [Bool.cond_decide]
  split <;> simp_all

theorem mod_elim {t d : Int} : t % d =ᵇ (bif d =ᵇ 0 then (fun x => x % 0) t else t % d) := by
  apply Bool.eq.of_eq
  rw [Bool.cond_decide]
  split <;> simp_all

end Smt.Reconstruct.Int
