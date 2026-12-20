/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Int.Core
public import Smt.Reconstruct.Real.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Smt.Reconstruct.Real.Rewrite

open Function

-- https://github.com/cvc5/cvc5/blob/main/src/theory/arith/rewrites

/-! The rewrites are stated over the reconstructions of SMT-LIB terms (see
`Smt.Reconstruct.Int.Rewrite`). -/

variable {t s x y : Real}

theorem div_total_zero : (x / 0) =ᵇ 0 :=
  Bool.eq.of_eq <| div_zero x

-- Eliminations

theorem elim_gt : (t.bgt s) =ᵇ (!t.ble s) :=
  Bool.eq.of_decide_iff_not not_le.symm
theorem elim_lt : (t.blt s) =ᵇ (!t.bge s) :=
  Bool.eq.of_decide_iff_not not_le.symm
theorem elim_leq : (t.ble s) =ᵇ (s.bge t) :=
  Bool.eq.of_eq <| decide_eq_decide.mpr Iff.rfl

theorem geq_norm1 : (t.bge s) =ᵇ ((t - s).bge 0) :=
  Bool.eq.of_eq <| decide_eq_decide.mpr ⟨sub_nonneg_of_le, le_of_sub_nonneg⟩

theorem eq_elim : (t =ᵇ s) =ᵇ (t.bge s && t.ble s) :=
  Bool.eq.of_decide_iff_and (Iff.symm antisymm_iff)

theorem eq_conflict {t : Int} {c : Real} (hcc : ((⌊c⌋ : Real) =ᵇ c) =ᵇ false) :
    ((t : Real) =ᵇ c) =ᵇ false := by
  apply Bool.eq.of_eq
  have hcc := (Bool.eq.to_eq hcc)
  simp only [decide_eq_false_iff_not] at *
  intro htc
  have hcc : ⌊c⌋ < c := (le_iff_eq_or_lt.mp (Int.floor_le c)).resolve_left hcc
  cases Int.lt_trichotomy t ⌊c⌋ <;> rename_i htcf
  · have hntc : ↑t ≠ c := (lt_iff_le_and_ne.mp (lt_trans (Int.cast_lt.mpr htcf) hcc)).right
    contradiction
  · cases htcf <;> rename_i htcf
    · simp_all
    · have h : c < t := by
        apply @lt_of_lt_of_le _ _ _
        · apply ((Int.floor_eq_iff (z := ⌊c⌋) (a := c)).mp rfl).right
        · rewrite [← Int.cast_one, ← Int.cast_add, Int.cast_le]
          exact htcf
      simp_all

theorem geq_tighten {t : Int} {c : Real} {cc : Int} (hc : ((⌊c⌋ : Real) =ᵇ c) =ᵇ false)
    (hcc : cc =ᵇ (⌊c⌋ + 1)) : ((t : Real).bge c) =ᵇ (t.bge cc) := by
  apply Bool.eq.of_eq
  have hcc := (Bool.eq.to_eq hcc)
  apply Bool.eq_iff_iff.mpr
  rw [Real.bge_eq_true, Int.bge_eq_true]
  simp only [hcc, ge_iff_le, le_iff_eq_or_lt, ← Int.floor_lt]
  have h : ↑t ≠ c := by simpa using (Bool.eq.to_eq (eq_conflict (t := t) hc))
  apply Iff.intro <;> intro hct
  · have h := hct.resolve_left h.symm
    omega
  · omega

-- Absolute value comparisons

theorem abs_eq : (|x| =ᵇ |y|) =ᵇ ((x =ᵇ y) || (x =ᵇ -y)) :=
  Bool.eq.of_decide_iff_or abs_eq_abs

theorem abs_gt : Bool.eq (|x|.bgt |y|)
    (bif x.bge 0 then bif y.bge 0 then x.bgt y else x.bgt (-y) else bif y.bge 0 then (-x).bgt y else (-x).bgt (-y)) := by
  apply Bool.eq.of_eq
  cases hx : x.bge 0 <;> cases hy : y.bge 0 <;>
    simp only [Real.bge_eq_true, Real.bge_eq_false, Bool.cond_true, Bool.cond_false] at hx hy ⊢
  · rw [abs_eq_neg_self.mpr (le_of_not_ge hx), abs_eq_neg_self.mpr (le_of_not_ge hy)]
  · rw [abs_eq_neg_self.mpr (le_of_not_ge hx), abs_eq_self.mpr hy]
  · rw [abs_eq_self.mpr hx, abs_eq_neg_self.mpr (le_of_not_ge hy)]
  · rw [abs_eq_self.mpr hx, abs_eq_self.mpr hy]

-- ITE lifting

theorem geq_ite_lift {c : Bool} {t s r : Real} :
    ((bif c then t else s).bge r) =ᵇ (bif c then t.bge r else s.bge r) := by
  apply Bool.eq.of_eq
  cases c <;> rfl

theorem leq_ite_lift {c : Bool} {t s r : Real} :
    ((bif c then t else s).ble r) =ᵇ (bif c then t.ble r else s.ble r) := by
  apply Bool.eq.of_eq
  cases c <;> rfl

-- min/max rules

theorem min_lt1 : ((bif t.blt s then t else s).ble t) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.blt s <;> simp_all

theorem min_lt2 : ((bif t.blt s then t else s).ble s) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.blt s <;> simp_all [le_of_lt]

theorem max_geq1 : ((bif t.bge s then t else s).bge t) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.bge s <;> simp_all [le_of_lt]

theorem max_geq2 : ((bif t.bge s then t else s).bge s) =ᵇ true := by
  apply Bool.eq.of_eq
  cases h : t.bge s <;> simp_all

theorem arith_sine_zero : (Real.sin 0) =ᵇ 0 := Bool.eq.of_eq <| Real.sin_zero
theorem arith_sine_pi2 : (Real.sin ((1/2) * Real.pi)) =ᵇ 1 := by
  apply Bool.eq.of_eq
  have : 1 / 2 * Real.pi = Real.pi / 2 := one_div_mul_eq_div 2 Real.pi
  rw [this]
  exact Real.sin_pi_div_two

theorem arith_cosine_elim (x : Real) : (Real.cos x) =ᵇ (Real.sin ((1/2) * Real.pi - x)) := by
  apply Bool.eq.of_eq
  have : 1 / 2 * Real.pi = Real.pi / 2 := one_div_mul_eq_div 2 Real.pi
  rw [this]
  exact Eq.symm (Real.sin_pi_div_two_sub x)

theorem arith_tangent_elim (x : Real) : (Real.tan x) =ᵇ (Real.sin x / Real.cos x) :=
  Bool.eq.of_eq <| Real.tan_eq_sin_div_cos x
theorem arith_cotangent_elim (x : Real) : (Real.cot x) =ᵇ (Real.cos x / Real.sin x) :=
  Bool.eq.of_eq <| Real.cot_eq_cos_div_sin x

-- TODO: Secant and cosecant. There is no definition for those in mathlib. Should we define our own?

end Smt.Reconstruct.Real.Rewrite
