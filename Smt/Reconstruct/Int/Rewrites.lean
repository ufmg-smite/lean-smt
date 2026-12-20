/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Int.Core

@[expose] public section

namespace Smt.Reconstruct.Int.Rewrite

open Function

-- https://github.com/cvc5/cvc5/blob/main/src/theory/arith/rewrites

/-! The rewrites are stated over the reconstructions of SMT-LIB terms: `(< t s)` is `t.blt s`, `(<= t s)`
is `t.ble s`, `(> t s)` is `t.bgt s`, `(>= t s)` is `t.bge s`, `(= t s)` is `t =ᵇ s`, and
`(ite c t s)` is `bif c then t else s`. A rewrite `(= lhs rhs)` is stated as `lhs =ᵇ rhs`, and so are
the conditions of conditional rewrites, e.g., `(s =ᵇ 0) =ᵇ false`. -/

variable {t s x y : Int}

theorem div_total : (s =ᵇ 0) =ᵇ false → (t / s) =ᵇ (t / s) :=
  const _ (Bool.eq.refl _)
theorem div_total_one : (t / 1) =ᵇ t :=
  Bool.eq.of_eq <| Int.ediv_one t
theorem div_total_zero : (t / 0) =ᵇ 0 :=
  Bool.eq.of_eq <| Int.ediv_zero t

theorem div_total_neg : (s.blt 0) =ᵇ true → (t / s) =ᵇ (-(t / -s)) :=
  const _ (Bool.eq.of_eq (Int.ediv_neg t s ▸ Int.neg_neg _ ▸ rfl))

theorem mod_total : (s =ᵇ 0) =ᵇ false → (t % s) =ᵇ (t % s) :=
  const _ (Bool.eq.refl _)
theorem mod_total_one : (t % 1) =ᵇ 0 :=
  Bool.eq.of_eq <| Int.emod_one t
theorem mod_total_zero : (t % 0) =ᵇ t :=
  Bool.eq.of_eq <| Int.emod_zero t

theorem mod_total_neg : (s.blt 0) =ᵇ true → (t % s) =ᵇ (t % -s) :=
  const _ (Bool.eq.of_eq (Int.emod_neg t s ▸ rfl))

-- Eliminations

theorem elim_gt : (t.bgt s) =ᵇ (!t.ble s) :=
  Bool.eq.of_decide_iff_not Int.not_le.symm
theorem elim_lt : (t.blt s) =ᵇ (!t.bge s) :=
  Bool.eq.of_decide_iff_not Int.not_le.symm
theorem elim_gt_add_one : (t.bgt s) =ᵇ (t.bge (s + 1)) :=
  Bool.eq.of_decide_iff Int.lt_iff_add_one_le
theorem elim_lt_add_one : (t.blt s) =ᵇ (s.bge (t + 1)) :=
  Bool.eq.of_decide_iff Int.lt_iff_add_one_le
theorem elim_leq : (t.ble s) =ᵇ (s.bge t) :=
  Bool.eq.of_eq <| rfl

theorem leq_norm : (t.ble s) =ᵇ (!t.bge (s + 1)) :=
  Bool.eq.of_decide_iff_not ⟨fun hts => Int.not_le.mpr (Int.add_le_add_right hts _),
                              Int.not_lt.mp⟩

theorem geq_tighten : (!t.bge s) =ᵇ (s.bge (t + 1)) :=
  Bool.eq.of_not_decide_iff Int.not_le

theorem geq_norm1 : (t.bge s) =ᵇ ((t - s).bge 0) :=
  Bool.eq.of_decide_iff ⟨Int.sub_nonneg_of_le, Int.le_of_sub_nonneg⟩

theorem eq_elim : (t =ᵇ s) =ᵇ (t.bge s && t.ble s) :=
  Bool.eq.of_decide_iff_and
    ⟨(· ▸ And.intro (Int.le_refl t) (Int.le_refl t)), fun ⟨hst, hts⟩ => Int.le_antisymm hts hst⟩

theorem mod_over_mod : (c =ᵇ 0) =ᵇ false →
    (Int.addN (ts ++ r % c :: ss) % c) =ᵇ (Int.addN (ts ++ r :: ss) % c) := by
  intro _
  apply Bool.eq.of_eq
  simp only [Int.addN_append, Int.addN_cons_append, Int.emod_add_cancel_left,
    Int.emod_add_cancel_right, Int.emod_emod]

/-- SMT-LIB's `(_ divisible n)` has no Boolean counterpart in Lean, so it is decided. -/
theorem divisible_elim {n t : Int} (_ : (n =ᵇ 0) =ᵇ false) :
    (decide (n ∣ t)) =ᵇ (t % n =ᵇ 0) :=
  Bool.eq.of_eq <| decide_eq_decide.mpr Int.dvd_iff_emod_eq_zero

-- Absolute value comparisons

theorem abs_eq : (x.abs =ᵇ y.abs) =ᵇ ((x =ᵇ y) || (x =ᵇ -y)) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  cases hx : decide (x < 0) <;> cases hy : decide (y < 0) <;> simp_all [Int.abs] <;> omega

theorem abs_gt : Bool.eq (x.abs.bgt y.abs)
    (bif x.bge 0 then bif y.bge 0 then x.bgt y else x.bgt (-y) else bif y.bge 0 then (-x).bgt y else (-x).bgt (-y)) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  cases hx : x.bge 0 <;> cases hy : y.bge 0 <;>
    simp only [Int.bge_eq_true, Int.bge_eq_false, Int.bgt_eq_true, Bool.cond_true, Bool.cond_false] at * <;>
    simp only [Int.abs] <;> split <;> split <;> omega

-- ITE lifting

theorem geq_ite_lift {c : Bool} {t s r : Int} :
    ((bif c then t else s).bge r) =ᵇ (bif c then t.bge r else s.bge r) := by
  apply Bool.eq.of_eq
  cases c <;> rfl

theorem leq_ite_lift {c : Bool} {t s r : Int} :
    ((bif c then t else s).ble r) =ᵇ (bif c then t.ble r else s.ble r) := by
  apply Bool.eq.of_eq
  cases c <;> rfl

-- min/max rules

theorem min_lt1 : ((bif t.blt s then t else s).ble t) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.blt s <;> simp_all <;> omega

theorem min_lt2 : ((bif t.blt s then t else s).ble s) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.blt s <;> simp_all <;> omega

theorem max_geq1 : ((bif t.bge s then t else s).bge t) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.bge s <;> simp_all <;> omega

theorem max_geq2 : ((bif t.bge s then t else s).bge s) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.bge s <;> simp_all <;> omega

end Smt.Reconstruct.Int.Rewrite
