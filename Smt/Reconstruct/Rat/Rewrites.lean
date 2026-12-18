/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed, Harun Khan
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Rat.Lemmas

@[expose] public section

namespace Smt.Reconstruct.Rat.Rewrite

open Function

-- https://github.com/cvc5/cvc5/blob/main/src/theory/arith/rewrites

/-! The rewrites are stated over the reconstructions of SMT-LIB terms (see
`Smt.Reconstruct.Int.Rewrite`). -/

variable {t s x y : Rat}

theorem div_total_zero : (t / 0) =ᵇ 0 :=
  Bool.eq.of_eq <| Rat.div_def t 0 ▸ Rat.inv_zero.symm ▸ Rat.mul_zero t

-- Eliminations

theorem elim_gt : (t.bgt s) =ᵇ (!t.ble s) :=
  Bool.eq.of_iff (Rat.not_le.symm.trans Bool.not_decide_eq_true_iff.symm)
theorem elim_lt : (t.blt s) =ᵇ (!t.bge s) :=
  Bool.eq.of_iff (Rat.not_le.symm.trans Bool.not_decide_eq_true_iff.symm)
theorem elim_leq : (t.ble s) =ᵇ (s.bge t) :=
  Bool.eq.of_eq <| rfl

theorem geq_norm1 : (t.bge s) =ᵇ ((t - s).bge 0) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  rw [Rat.bge_eq_true, Rat.bge_eq_true]
  exact Rat.le_iff_sub_nonneg s t

theorem eq_elim : (t =ᵇ s) =ᵇ (t.bge s && t.ble s) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Bool.and_eq_true, Rat.bge_eq_true, Rat.ble_eq_true, ge_iff_le, And.comm]
  exact Rat.le_antisymm_iff

theorem eq_conflict {t : Int} {c : Rat} (hcc : ((c.floor : Rat) =ᵇ c) =ᵇ false) :
    ((t : Rat) =ᵇ c) =ᵇ false := by
  apply Bool.eq.of_eq
  have hcc := (Bool.eq.to_eq hcc)
  simp only [decide_eq_false_iff_not] at *
  intro htc
  have hcc : c.floor < c := (Rat.le_iff_eq_or_lt.mp (Rat.floor_le_self c)).resolve_right hcc
  cases Int.lt_trichotomy t c.floor <;> rename_i htcf
  · have hntc : ↑t ≠ c := (Rat.lt_iff_le_and_ne.mp (Rat.lt_trans (Rat.cast_lt2 htcf) hcc)).right
    contradiction
  · cases htcf <;> rename_i htcf
    · simp_all
    · have h : c < t := by
        apply @Rat.lt_of_lt_of_le _ _ _
        · exact Rat.self_le_floor_add_one c
        · exact Rat.cast_le2 htcf
      simp_all [Rat.lt_irrefl]

/-- If `c : Rat` is not an integer and `cc = c.floor + 1`, then an integer `t` satisfies
`(t : Rat) ≥ c` if and only if `t ≥ cc`. -/
theorem geq_tighten {t : Int} {c : Rat} {cc : Int}
    (hc : ((c.floor : Rat) =ᵇ c) =ᵇ false) (hcc : cc =ᵇ (c.floor + 1)) :
    ((t : Rat).bge c) =ᵇ (t.bge cc) := by
  apply Bool.eq.of_eq
  have hcc := (Bool.eq.to_eq hcc)
  apply Bool.eq_iff_iff.mpr
  rw [Rat.bge_eq_true, Int.bge_eq_true]
  simp only [hcc, ge_iff_le, Rat.le_iff_eq_or_lt, ← Rat.floor_lt_iff]
  have h : ↑t ≠ c := by
    simpa [decide_eq_false_iff_not] using (Bool.eq.to_eq (eq_conflict (t := t) hc))
  apply Iff.intro <;> intro hct
  · have h := hct.resolve_right h.symm
    omega
  · omega

-- Absolute value comparisons

/-- Two rationals `x` and `y` have equal absolute values if and only if `x = y` or `x = -y`. -/
theorem abs_eq : (x.abs =ᵇ y.abs) =ᵇ ((x =ᵇ y) || (x =ᵇ -y)) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  rw [Smt.Reconstruct.Rat.abs_eq (Rat.abs_nonneg y)]
  cases Rat.le_total (a := 0) (b := y) with
  | inl hy => rw [Rat.abs_of_nonneg hy]
  | inr hy => rw [Rat.abs_of_nonpos hy, Rat.neg_neg, Or.comm]

/-- Case-splitting characterization of `x.abs > y.abs` over the signs of `x` and `y`. -/
theorem abs_gt : Bool.eq (x.abs.bgt y.abs)
    (bif x.bge 0 then bif y.bge 0 then x.bgt y else x.bgt (-y) else bif y.bge 0 then (-x).bgt y else (-x).bgt (-y)) := by
  apply Bool.eq.of_eq
  cases hx : x.bge 0 <;> cases hy : y.bge 0 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    simp only [Rat.bge_eq_true, Rat.bge_eq_false, ge_iff_le] at hx hy
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx)),
      Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hy))]
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx)), Rat.abs_of_nonneg hy]
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hy))]
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy]

-- ITE lifting

theorem geq_ite_lift {c : Bool} {t s r : Rat} :
    ((bif c then t else s).bge r) =ᵇ (bif c then t.bge r else s.bge r) := by
  apply Bool.eq.of_eq
  cases c <;> rfl

theorem leq_ite_lift {c : Bool} {t s r : Rat} :
    ((bif c then t else s).ble r) =ᵇ (bif c then t.ble r else s.ble r) := by
  apply Bool.eq.of_eq
  cases c <;> rfl

-- min/max rules

theorem min_lt1 : ((bif t.blt s then t else s).ble t) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.blt s
  · rw [Bool.cond_false, Rat.ble_eq_true]; rw [Rat.blt_eq_false] at h; exact Rat.not_lt.mp h
  · rw [Bool.cond_true, Rat.ble_eq_true]; exact Rat.le_refl

theorem min_lt2 : ((bif t.blt s then t else s).ble s) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.blt s
  · rw [Bool.cond_false, Rat.ble_eq_true]; exact Rat.le_refl
  · rw [Bool.cond_true, Rat.ble_eq_true]; exact Rat.le_of_lt h

theorem max_geq1 : ((bif t.bge s then t else s).bge t) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.bge s
  · rw [Bool.cond_false, Rat.bge_eq_true]; rw [Rat.bge_eq_false] at h; exact Rat.le_of_not_le h
  · rw [Bool.cond_true, Rat.bge_eq_true]; exact Rat.le_refl

theorem max_geq2 : ((bif t.bge s then t else s).bge s) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.bge s
  · rw [Bool.cond_false, Rat.bge_eq_true]; exact Rat.le_refl
  · rw [Bool.cond_true]; exact h

end Smt.Reconstruct.Rat.Rewrite
