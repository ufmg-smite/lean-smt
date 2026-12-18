/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Gomes Mascarenhas, Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Int.Core
public import Smt.Reconstruct.Rat.Core

@[expose] public section

namespace Rat

section le_lt_defs

variable {x y : Rat}

theorem le_of_not_le {a b : Rat} : ¬ a ≤ b → b ≤ a := Rat.le_total.resolve_left

theorem lt_iff_le_not_le (a b : Rat) : a < b ↔ a ≤ b ∧ ¬b ≤ a := by
  rw [← Rat.not_le]
  refine Iff.symm ((and_iff_right_of_imp (a := a ≤ b) (b := ¬ b ≤ a)) ?_)
  intro h
  cases Rat.le_total with
  | inl hl => exact hl
  | inr hr => exact False.elim (h hr)

theorem neg_self_add (c : Rat) : -c + c = 0 := by
  simp only [add_def, neg_num, Int.neg_mul, neg_den, Int.add_left_neg, normalize_zero]

protected theorem divInt_lt_divInt
  {a b c d : Int} (b0 : 0 < b) (d0 : 0 < d)
: a /. b < c /. d ↔ a * d < c * b := by
  rw [Rat.lt_iff_sub_pos, ← Int.sub_pos]
  simp only [Rat.sub_eq_add_neg, Rat.neg_divInt]
  rw [Rat.divInt_add_divInt]
  simp only [Int.neg_mul, Rat.divInt_pos_iff_of_pos_right (Int.mul_pos d0 b0), Int.sub_pos]
  rw [← Int.sub_pos (a := c * b)]
  rw [← Int.sub_eq_add_neg]
  · exact Ne.symm (Int.ne_of_lt d0)
  · exact Ne.symm (Int.ne_of_lt b0)

variable {x y : Rat}

theorem add_sub_add_left_eq_sub (a b c : Rat) : c + a - (c + b) = a - b := by
  rw [ Rat.sub_eq_add_neg,
       Rat.add_assoc c a (-(c + b)),
       Rat.add_comm a (-(c + b)),
       <- Rat.add_assoc c (-(c + b)) a,
       Rat.neg_add,
       Rat.sub_eq_add_neg,
       <- Rat.add_assoc c (-c) (-b),
       Rat.add_neg_self,
       Rat.zero_add,
       Rat.add_comm,
    ]

protected theorem le_def' : x ≤ y ↔ x.num * y.den ≤ y.num * x.den := by
  rw [← num_divInt_den y, ← num_divInt_den x]
  conv => rhs ; simp only [num_divInt_den]
  exact Rat.divInt_le_divInt (mod_cast x.den_pos) (mod_cast y.den_pos)

protected theorem lt_def' : x < y ↔ x.num * y.den < y.num * x.den := by
  rw [Rat.lt_iff_le_and_ne, Rat.le_def']
  suffices x ≠ y ↔ x.num * y.den ≠ y.num * x.den by
    constructor <;> intro h
    · exact Int.lt_iff_le_and_ne.mpr ⟨h.left, this.mp h.right⟩
    · have tmp := Int.lt_iff_le_and_ne.mp h
      exact ⟨tmp.left, this.mpr tmp.right⟩
  exact Decidable.not_iff_not.mpr Rat.eq_iff_mul_eq_mul

end le_lt_defs

theorem floor_le_self (r : Rat) : r.floor ≤ r := Rat.le_floor.mp (Int.le_refl r.floor)

/-- Every rational `r` is strictly less than `↑(r.floor + 1)`. -/
theorem self_le_floor_add_one (r : Rat) : r < ↑(r.floor + 1) :=
  Rat.lt_floor_add_one r

end Rat

private theorem Rat.mul_le_mul_left {c x y : Rat} (hc : c > 0) : (c * x ≤ c * y) = (x ≤ y) := by
  ext; constructor
  · apply Rat.le_of_mul_le_mul_left (hc := hc)
  · apply Rat.mul_le_mul_of_nonneg_left (hc := Rat.le_of_lt hc)

private theorem Rat.mul_le_mul_left' {c x y : Rat} (hc : c ≥ 0) : x ≤ y → (c * x ≤ c * y) := by
  intro h
  cases Rat.le_iff_lt_or_eq.mp hc
  next hlt =>
    exact (Rat.mul_le_mul_left hlt).mpr h
  next heq =>
    rw [<- heq]
    simp +decide

private theorem Rat.mul_eq_zero_left {x y : Rat} : x ≠ 0 → x * y = 0 → y = 0 :=
  numDenCasesOn' x fun nx dx nz_dx =>
    numDenCasesOn' y fun ny dy nz_dy => by
       intros h1 h2
       apply (Rat.mkRat_eq_zero nz_dy).mpr
       have nxn0 := (Rat.mkRat_ne_zero nz_dx).mp h1
       suffices nx * ny = 0
         by have nxy0 := Int.mul_eq_zero.mp this
            cases nxy0 with
            | inl nx0 => exact False.elim (nxn0 nx0)
            | inr ny0 => exact ny0
       have nz_dy' : (dy : Int) ≠ 0 := Int.ofNat_ne_zero.mpr nz_dy
       have nz_dx' : (dx : Int) ≠ 0 := Int.ofNat_ne_zero.mpr nz_dx
       rw [Rat.divInt_mul_divInt nx ny] at h2
       have nz_dxdy : (dx * dy) ≠ 0 := Nat.mul_ne_zero nz_dx nz_dy
       exact (Rat.mkRat_eq_zero nz_dxdy).mp h2

namespace Smt.Reconstruct.Rat

/-! The lemmas used by proof reconstruction are stated over the reconstructions of SMT-LIB formulas
(see `Smt.Reconstruct.Int`): a proof of a formula `b` is a proof of `b = true`, except that a proof
of an equality `(= t s)` is a proof of `t = s`. Since `a < b` is `a.blt b = true` and `a > b` is
`a.bgt b = true` by definition, facts about `<` and `>` apply to `blt` and `bgt` as they are. -/

variable {a b c d x₁ x₂ y₁ y₂ : Rat}

theorem add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b :=
  Rat.numDenCasesOn' a fun n₁ d₁ h₁ ↦ Rat.numDenCasesOn' b fun n₂ d₂ h₂ ↦ by
    have d₁0 : 0 < (d₁ : Int) := mod_cast Nat.pos_of_ne_zero h₁
    have d₂0 : 0 < (d₂ : Int) := mod_cast Nat.pos_of_ne_zero h₂
    intro n₁0 n₂0
    rw [Rat.divInt_add_divInt _ _ (Int.ofNat_ne_zero.mpr h₁) (Int.ofNat_ne_zero.mpr h₂)]
    have : (0 : Int) < d₁ * d₂ := by exact Int.mul_pos d₁0 d₂0
    apply (Rat.divInt_nonneg_iff_of_pos_right this).mpr
    apply Int.add_nonneg
    · apply Int.mul_nonneg
      · exact (Rat.divInt_nonneg_iff_of_pos_right d₁0).mp n₁0
      · exact Int.natCast_nonneg d₂
    · apply Int.mul_nonneg
      · exact (Rat.divInt_nonneg_iff_of_pos_right d₂0).mp n₂0
      · exact Int.natCast_nonneg d₁

theorem le_trans (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [Rat.le_iff_sub_nonneg] at hab hbc
  have := Rat.add_nonneg hab hbc
  rw [Rat.add_comm] at this
  rw [Rat.sub_eq_add_neg] at this
  rw [Rat.add_assoc] at this
  rw [Rat.sub_eq_add_neg] at this
  rw [<- Rat.add_assoc (-b) b (-a)] at this
  rw [Rat.neg_self_add] at this
  rw [Rat.zero_add] at this
  rw [<- Rat.sub_eq_add_neg] at this
  exact (Rat.le_iff_sub_nonneg a c).mpr this

theorem lt_of_le_not_le (hab : a ≤ b) (hba : ¬ b ≤ a) : a < b := (Rat.lt_iff_le_not_le _ _).mpr ⟨hab, hba⟩

theorem le_of_lt (hab : a < b) : a ≤ b := ((Rat.lt_iff_le_not_le _ _).1 hab).1

theorem not_le_of_lt (hab : a < b) : ¬ b ≤ a := ((Rat.lt_iff_le_not_le _ _).1 hab).2

theorem lt_of_lt_of_le (hab : a < b) (hbc : b ≤ c) : a < c :=
  lt_of_le_not_le (le_trans (le_of_lt hab) hbc) fun hca ↦ not_le_of_lt hab (le_trans hbc hca)

theorem lt_trans (hab : a < b) (hbc : b < c) : a < c := lt_of_lt_of_le hab (le_of_lt hbc)

theorem lt_of_le_of_lt (hab : a ≤ b) (hbc : b < c) : a < c :=
  lt_of_le_not_le (le_trans hab (le_of_lt hbc)) fun hca ↦ not_le_of_lt hbc (le_trans hca hab)

theorem sum_ub₁ (h₁ : a.blt b) (h₂ : c.blt d) : (a + c).blt (b + d) := by
  simp only [Rat.blt_eq_true] at *
  have h' : c + a < c + b := Rat.add_lt_add_left.mpr h₁
  have h'' : b + c < b + d := Rat.add_lt_add_left.mpr h₂
  rewrite [Rat.add_comm, Rat.add_comm c b] at h'
  exact lt_trans h' h''

theorem sum_ub₂ (h₁ : a.blt b) (h₂ : c.ble d) : (a + c).blt (b + d) := by
  simp only [Rat.blt_eq_true, Rat.ble_eq_true] at *
  have h' : c + a < c + b := Rat.add_lt_add_left.mpr h₁
  have h'' : b + c ≤ b + d := Rat.add_le_add_left.mpr h₂
  rewrite [Rat.add_comm, Rat.add_comm c b] at h'
  exact lt_of_lt_of_le h' h''

theorem sum_ub₃ (h₁ : a.blt b) (h₂ : c =ᵇ d) : (a + c).blt (b + d) := by
  have h₂ := (Bool.eq.to_eq h₂)
  simp only [Rat.blt_eq_true] at *
  rewrite [h₂]
  have : d + a < d + b := Rat.add_lt_add_left.mpr h₁
  rewrite [Rat.add_comm, Rat.add_comm d b] at this
  exact this

theorem sum_ub₄ (h₁ : a.ble b) (h₂ : c.blt d) : (a + c).blt (b + d) := by
  simp only [Rat.blt_eq_true, Rat.ble_eq_true] at *
  have h' : c + a ≤ c + b := Rat.add_le_add_left.mpr h₁
  have h'' : b + c < b + d := Rat.add_lt_add_left.mpr h₂
  rewrite [Rat.add_comm, Rat.add_comm c b] at h'
  exact lt_of_le_of_lt h' h''

theorem sum_ub₅ (h₁ : a.ble b) (h₂ : c.ble d) : (a + c).ble (b + d) := by
  simp only [Rat.ble_eq_true] at *
  have h' : c + a ≤ c + b := Rat.add_le_add_left.mpr h₁
  have h'' : b + c ≤ b + d := Rat.add_le_add_left.mpr h₂
  rewrite [Rat.add_comm, Rat.add_comm c b] at h'
  exact le_trans h' h''

theorem sum_ub₆ (h₁ : a.ble b) (h₂ : c =ᵇ d) : (a + c).ble (b + d) := by
  have h₂ := (Bool.eq.to_eq h₂)
  simp only [Rat.ble_eq_true] at *
  rewrite [h₂, Rat.add_comm, Rat.add_comm b d]
  exact Rat.add_le_add_left.mpr h₁

theorem sum_ub₇ (h₁ : a =ᵇ b) (h₂ : c.blt d) : (a + c).blt (b + d) := by
  have h₁ := (Bool.eq.to_eq h₁)
  simp only [Rat.blt_eq_true] at *
  rewrite [h₁, Rat.add_comm b c, Rat.add_comm b d]
  exact sum_ub₃ h₂ (Bool.eq.refl _)

theorem sum_ub₈ (h₁ : a =ᵇ b) (h₂ : c.ble d) : (a + c).ble (b + d) := by
  have h₁ := (Bool.eq.to_eq h₁)
  simp only [Rat.ble_eq_true] at *
  rewrite [h₁]
  exact Rat.add_le_add_left.mpr h₂

theorem sum_ub₉ (h₁ : a =ᵇ b) (h₂ : c =ᵇ d) : (a + c) =ᵇ (b + d) := by
  apply Bool.eq.of_eq
  rw [(Bool.eq.to_eq h₁), (Bool.eq.to_eq h₂)]

theorem ble_of_eq (h : a =ᵇ b) : a.ble b := by
  rw [Rat.ble_eq_true, (Bool.eq.to_eq h)]; exact Rat.le_refl

theorem trichotomy₁ (h₁ : a.ble b) (h₂ : !(a =ᵇ b)) : a.blt b := by
  simp only [Rat.ble_eq_true, Rat.blt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  refine Rat.not_le.mp ?_
  intro abs
  have h := Rat.le_antisymm h₁ abs
  exact h₂ h

theorem trichotomy₂ (h₁ : a.ble b) (h₂ : a.bge b) : a =ᵇ b :=
  Bool.eq.of_eq (Rat.le_antisymm (of_decide_eq_true h₁) (of_decide_eq_true h₂))

theorem trichotomy₃ (h₁ : !(a =ᵇ b)) (h₂ : a.ble b) : a.blt b :=
  trichotomy₁ h₂ h₁

theorem trichotomy₄ (h₁ : !(a =ᵇ b)) (h₂ : a.bge b) : a.bgt b := by
  simp only [Rat.bge_eq_true, Rat.bgt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  exact Rat.not_le.mp fun h => h₁ (Rat.le_antisymm h h₂)

theorem trichotomy₅ (h₁ : a.bge b) (h₂ : a.ble b) : a =ᵇ b := by
  apply Bool.eq.of_eq
  simp only [Rat.ble_eq_true, Rat.bge_eq_true] at *
  exact Rat.le_antisymm h₂ h₁

theorem trichotomy₆ (h₁ : a.bge b) (h₂ : !(a =ᵇ b)) : a.bgt b := by
  simp only [Rat.bge_eq_true, Rat.bgt_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at *
  exact Rat.not_le.mp fun h => h₂ (Rat.le_antisymm h h₁)

theorem abs_eq_ite {x : Rat} : x.abs = if x < 0 then -x else x := by
  unfold Rat.abs
  by_cases h : x < 0
  · rw [ite_eq_left h, ite_eq_right (Rat.not_le.mpr h)]
  · rw [ite_eq_right h, ite_eq_left (Rat.not_lt.mp h)]

theorem abs_elim {x : Rat} : x.abs =ᵇ (bif x.blt 0 then -x else x) := by
  apply Bool.eq.of_eq
  rw [abs_eq_ite]
  cases h : x.blt 0
  · have hx : ¬x < 0 := by rw [← Rat.blt_eq_true, h]; decide
    exact ite_eq_right hx
  · exact ite_eq_left h

theorem abs_eq {a b : Rat} (hb : 0 ≤ b) : a.abs = b ↔ a = b ∨ a = -b := by
  rewrite [abs_eq_ite]
  cases Classical.em (a < 0)
  next hl =>
    simp only [hl, ↓reduceIte]
    constructor
    · intro h
      right
      have := congrArg (fun x => -x) h
      simp at this
      exact this
    · intro h
      cases h
      next h1 =>
        rw [h1] at hl
        apply False.elim
        have := lt_of_le_of_lt hb hl
        exact (Bool.eq_not_self (Rat.blt 0 0)).mp this
      next h2 =>
        have := congrArg (fun x => -x) h2
        simp at this
        exact this
  next hr =>
    simp [hr]
    intro h
    have := Rat.not_lt.mp hr
    rw [h] at this
    have : 0 = b := Eq.symm (Rat.nonneg_antisymm hb this)
    rw [<- this] at h
    simp at h
    exact trans h this

theorem neg_of_pos {a : Rat} : 0 < a → -a < 0 := by
  intro h
  rw [<- Rat.neg_self_add a]
  have : -a = -a + 0 := by simp [Rat.add_zero]
  conv =>
    lhs
    rw [this]
    skip
  exact sum_ub₇ (Bool.eq.refl _) h

theorem pos_of_neg {a : Rat} : a < 0 → 0 < -a := by
  intro h
  rw [<- Rat.neg_self_add a]
  have : -a = -a + 0 := by simp [Rat.add_zero]
  conv =>
    rhs
    rw [this]
    skip
  exact sum_ub₇ (Bool.eq.refl _) h

theorem abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  rewrite [abs_eq_ite]
  split
  next hx =>
    have := pos_of_neg hx
    exact le_of_lt this
  next hx =>
    exact Rat.not_lt.mp hx

theorem abs_of_nonpos (h : a ≤ 0) : a.abs = -a := by
  rewrite [abs_eq_ite]
  split
  next => rfl
  next hx =>
    have := Rat.not_lt.mp hx
    have : a = 0 := Rat.le_antisymm h this
    rw [this]
    simp

theorem abs_of_nonneg {a : Rat} (h : 0 ≤ a) : a.abs = a := by
  rewrite [abs_eq_ite]
  split
  next hx =>
    have : a ≤ 0 := le_of_lt hx
    have : a = 0 := Rat.le_antisymm this h
    rw [this]
    simp
  next => rfl

theorem abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  rw [Rat.abs_eq (Rat.mul_nonneg (Rat.abs_nonneg a) (Rat.abs_nonneg b))]
  rcases @Rat.le_total a 0 with ha | ha <;> rcases @Rat.le_total b 0 with hb | hb <;>
    simp only [Rat.abs_of_nonpos, Rat.abs_of_nonneg, true_or, or_true, Rat.neg_mul,
      Rat.mul_neg, Rat.neg_neg, *]

theorem mul_abs₁ (h₁ : x₁.abs =ᵇ y₁.abs) (h₂ : x₂.abs =ᵇ y₂.abs) :
    (x₁ * x₂).abs =ᵇ (y₁ * y₂).abs := by
  apply Bool.eq.of_eq
  rw [Rat.abs_mul x₁ x₂, Rat.abs_mul y₁ y₂, (Bool.eq.to_eq h₁), (Bool.eq.to_eq h₂)]

theorem mul_abs₂ (h₁ : x₁.abs.bgt y₁.abs)
    (h₂ : (x₂.abs =ᵇ y₂.abs) && !(x₂.abs =ᵇ 0)) :
    (x₁ * x₂).abs.bgt (y₁ * y₂).abs := by
  simp only [Rat.bgt_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at *
  obtain ⟨hxy, hx⟩ := h₂
  rw [Rat.abs_mul, Rat.abs_mul]
  rw [<- hxy]
  rw [Rat.mul_comm, Rat.mul_comm (y₁.abs)]
  refine (Rat.mul_lt_mul_left ?_).mpr h₁
  · have : 0 ≤ x₂.abs := abs_nonneg x₂
    exact Rat.not_le.mp fun h => hx (Rat.le_antisymm h this)

theorem mul_abs₃ (h₁ : x₁.abs.bgt y₁.abs) (h₂ : x₂.abs.bgt y₂.abs) :
    (x₁ * x₂).abs.bgt (y₁ * y₂).abs := by
  simp only [Rat.bgt_eq_true] at *
  rw [Rat.abs_mul, Rat.abs_mul]
  show y₁.abs * y₂.abs < x₁.abs * x₂.abs
  have : 0 < x₁.abs := lt_of_le_of_lt (abs_nonneg y₁) h₁
  have lt : x₁.abs * y₂.abs < x₁.abs * x₂.abs := (Rat.mul_lt_mul_left this).mpr h₂
  have le : y₁.abs * y₂.abs ≤ x₁.abs * y₂.abs := by
    rw [Rat.mul_comm, Rat.mul_comm x₁.abs]
    have : 0 ≤ y₂.abs := abs_nonneg y₂
    apply Rat.mul_le_mul_left' this
    exact le_of_lt h₁
  exact lt_of_le_of_lt le lt

theorem neg_lt_neg  : a < b → -a > -b :=
  Rat.numDenCasesOn' a fun na da da_nz =>
    Rat.numDenCasesOn' b fun nb db db_nz => by
      intro h
      simp only [Rat.neg_divInt]
      refine (Rat.lt_iff_sub_pos (Rat.divInt (-nb) ↑db) (Rat.divInt (-na) ↑da)).mpr ?_
      have h' := (Rat.lt_iff_sub_pos (Rat.divInt na da) (Rat.divInt nb db)).mp h
      have foo : (db : Int) ≠ 0 := Int.ofNat_ne_zero.mpr db_nz
      have bar : (da : Int) ≠ 0 := Int.ofNat_ne_zero.mpr da_nz
      rw [Rat.divInt_sub_divInt _ _ foo bar] at h'
      rw [Rat.divInt_sub_divInt _ _ bar foo]
      have foo' : (0 : Int) < da := Int.cast_pos' da_nz
      have bar' : (0 : Int) < db := Int.cast_pos' db_nz
      have : ((0 : Int) < da * db) := Int.mul_pos foo' bar'
      rw [Rat.divInt_pos_iff_of_pos_right this]
      have : ((0 : Int) < db * da) := Int.mul_pos bar' foo'
      rw [Rat.divInt_pos_iff_of_pos_right this] at h'
      simp only [Int.neg_mul, Int.sub_neg, gt_iff_lt]
      rw [Int.add_comm, <- Int.sub_eq_add_neg]
      exact h'

theorem neg_le_neg : a ≤ b → -a ≥ -b :=
  Rat.numDenCasesOn' a fun na da da_nz =>
    Rat.numDenCasesOn' b fun nb db db_nz => by
      intro h
      simp only [Rat.neg_divInt]
      refine (Rat.le_iff_sub_nonneg (Rat.divInt (-nb) ↑db) (Rat.divInt (-na) ↑da)).mpr ?_
      have h' := (Rat.le_iff_sub_nonneg (Rat.divInt na da) (Rat.divInt nb db)).mp h
      have foo : (db : Int) ≠ 0 := Int.ofNat_ne_zero.mpr db_nz
      have bar : (da : Int) ≠ 0 := Int.ofNat_ne_zero.mpr da_nz
      rw [Rat.divInt_sub_divInt _ _ foo bar] at h'
      rw [Rat.divInt_sub_divInt _ _ bar foo]
      have foo' : (0 : Int) < da := Int.cast_pos' da_nz
      have bar' : (0 : Int) < db := Int.cast_pos' db_nz
      have : ((0 : Int) < da * db) := Int.mul_pos foo' bar'
      rw [Rat.divInt_nonneg_iff_of_pos_right this]
      have : ((0 : Int) < db * da) := Int.mul_pos bar' foo'
      rw [Rat.divInt_nonneg_iff_of_pos_right this] at h'
      simp only [Int.neg_mul, Int.sub_neg, ge_iff_le]
      rw [Int.add_comm, <- Int.sub_eq_add_neg]
      exact h'

theorem int_tight_lb {i : Int} (h : (i : Rat).bgt c) : i.bge (c.floor + 1) := by
  simp only [Rat.bgt_eq_true, Int.bge_eq_true] at *
  cases Int.lt_trichotomy i (c.floor + 1) with
  | inl iltc =>
    have ilec := (Int.lt_iff_add_one_le).mp iltc
    have h2 : i ≤ c.floor := by exact (Int.add_le_add_iff_right 1).mp iltc
    have c_le_floor := Rat.floor_le_self c
    have : i ≤ c := Rat.le_trans (Rat.cast_le'.mp h2) c_le_floor
    have abs := Rat.lt_of_le_of_lt this h
    apply False.elim
    exact Rat.lt_irrefl abs
  | inr h' =>
    cases h' with
    | inl ieqc => exact Int.le_of_eq (id (Eq.symm ieqc))
    | inr igtc => exact Int.le_of_lt igtc

theorem floor_neg : Rat.floor (-a) = -Rat.ceil' a := by
  simp [Rat.ceil']

theorem int_tight_ub {i : Int} (h : (i : Rat).blt c) : i.ble (c.ceil' - 1) := by
  simp only [Rat.blt_eq_true, Int.ble_eq_true] at *
  have h' := Rat.neg_lt_neg h
  have i_le_floor_neg_c := int_tight_lb h'
  rw [Int.bge_eq_true] at i_le_floor_neg_c
  rw [floor_neg] at i_le_floor_neg_c
  have pf := Int.neg_le_neg i_le_floor_neg_c
  simp [Int.add_comm, Int.neg_add] at pf
  rw [Int.add_comm] at pf
  rw [Int.sub_eq_add_neg]
  exact pf

theorem lt_eq_sub_lt_zero : (a < b) = (a - b < 0) := by
  apply propext
  rw [Rat.lt_iff_sub_pos]
  constructor
  · intro h
    have h' := Rat.neg_lt_neg h
    rw [Rat.neg_sub] at h'
    exact h'
  · intro h
    have h' := Rat.neg_lt_neg h
    simp at h'
    rw [Rat.neg_sub] at h'
    exact h'

theorem le_eq_sub_le_zero : (a ≤ b) = (a - b ≤ 0) := by
  apply propext
  constructor
  · intro h
    have h' := (Rat.add_le_add_left (c := -b)).mpr h
    rw [Rat.add_comm, Rat.add_comm (-b) b] at h'
    simp [Rat.add_neg_self, <- Rat.sub_eq_add_neg] at h'
    exact h'
  · intro h
    have h' := (Rat.add_le_add_left (c := b)).mpr h
    rw [Rat.sub_eq_add_neg, Rat.add_comm, Rat.add_assoc, Rat.neg_self_add] at h'
    simp [Rat.add_zero] at h'
    exact h'

theorem eq_eq_sub_eq_zero : (a = b) = (a - b = 0) := by
  apply propext
  constructor
  · intro h; rw [h]; simp [Rat.sub_self]
  · intro h
    have h' := congrArg (fun z => z + b) h
    simp [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_self_add, Rat.add_zero] at h'
    exact h'

theorem ge_eq_sub_ge_zero : (a ≥ b) = (a - b ≥ 0) := by
  apply propext
  exact Rat.le_iff_sub_nonneg b a

theorem gt_eq_sub_gt_zero : (a > b) = (a - b > 0) := by
  apply propext
  exact Rat.lt_iff_sub_pos b a

theorem lt_of_sub_eq_pos {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  have {c x y : Rat} (hc : c > 0) : (c * (x - y) < 0) = (x - y < 0) := by
    rw (config := { occs := .pos [1] }) [← Rat.mul_zero c, Rat.mul_lt_mul_left hc]
  apply Bool.eq_iff_iff.mpr; apply Iff.of_eq; show (a₁ < a₂) = (b₁ < b₂)
  rw [lt_eq_sub_lt_zero, @lt_eq_sub_lt_zero b₁, ← this hc₁, ← this hc₂, h]

theorem mul_sign₁ (ha : a.blt 0) (hb : b.blt 0) : (a * b).bgt 0 :=
  (show a < 0 → b < 0 → a * b > 0 from Rat.numDenCasesOn' a fun a_num a_den a_den_nz ha =>
    Rat.numDenCasesOn' b fun b_num b_den b_den_nz hb => by
      have : 0 < a_den := Nat.zero_lt_of_ne_zero a_den_nz
      have a_den_pos : (0 : Int) < a_den := Int.natCast_pos.mpr this
      have a_num_neg : a_num < 0 := (Rat.divInt_neg_iff_of_neg_right a_den_pos).mp ha
      have : 0 < b_den := Nat.zero_lt_of_ne_zero b_den_nz
      have b_den_pos : (0 : Int) < b_den := Int.natCast_pos.mpr this
      have b_num_neg : b_num < 0 := (Rat.divInt_neg_iff_of_neg_right b_den_pos).mp hb
      have bar : (a_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr a_den_nz
      have bar' : (b_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr b_den_nz
      rw [Rat.divInt_mul_divInt _ _]
      have : 0 < (a_den : Int) * b_den := Int.mul_pos a_den_pos b_den_pos
      apply (Rat.divInt_pos_iff_of_pos_right this).mpr
      exact Int.mul_pos_of_neg_of_neg a_num_neg b_num_neg) ha hb

theorem mul_sign₃ (ha : a.blt 0) (hb : b.bgt 0) : (a * b).blt 0 :=
  (show a < 0 → b > 0 → a * b < 0 from Rat.numDenCasesOn' a fun a_num a_den a_den_nz ha =>
    Rat.numDenCasesOn' b fun b_num b_den b_den_nz hb => by
      have : 0 < a_den := Nat.zero_lt_of_ne_zero a_den_nz
      have a_den_pos : (0 : Int) < a_den := Int.natCast_pos.mpr this
      have a_num_neg : a_num < 0 := (Rat.divInt_neg_iff_of_neg_right a_den_pos).mp ha
      have : 0 < b_den := Nat.zero_lt_of_ne_zero b_den_nz
      have b_den_pos : (0 : Int) < b_den := Int.natCast_pos.mpr this
      have b_num_neg : 0 < b_num := (Rat.divInt_pos_iff_of_pos_right b_den_pos).mp hb
      have bar : (a_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr a_den_nz
      have bar' : (b_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr b_den_nz
      rw [Rat.divInt_mul_divInt _ _]
      have : 0 < (a_den : Int) * b_den := Int.mul_pos a_den_pos b_den_pos
      apply (Rat.divInt_neg_iff_of_neg_right this).mpr
      exact Int.mul_neg_of_neg_of_pos a_num_neg b_num_neg) ha hb

theorem mul_sign₄ (ha : a.bgt 0) (hb : b.blt 0) : (a * b).blt 0 := by
  rw [Rat.mul_comm]
  exact mul_sign₃ hb ha

theorem le_mul_of_lt_of_le (a b : Rat) : a < 0 → b ≤ 0 → 0 ≤ a * b := by
  intros h1 h2
  cases Rat.le_iff_eq_or_lt.mp h2 with
  | inl hlt => have := mul_sign₁ h1 hlt; exact le_of_lt this
  | inr heq => rw [heq, Rat.mul_zero]; exact rfl

theorem nonpos_of_mul_nonneg (a b : Rat) : a < 0 → 0 ≤ a * b → b ≤ 0 := by
  intros h1 h2
  apply Classical.byContradiction
  intro h3
  have : 0 < b := (Rat.not_nonpos _).mp h3
  have : a * b < 0 := mul_sign₃ h1 this
  have := Rat.lt_of_lt_of_le this h2
  exact Rat.lt_irrefl this

theorem neg_of_mul_pos (a b : Rat) : a < 0 → 0 < a * b → b < 0 := by
  intros h1 h2
  apply Classical.byContradiction
  intro h3
  have : 0 ≤ b := Rat.not_lt.mp h3
  cases Rat.le_iff_eq_or_lt.mp this with
  | inl hlt => have := mul_sign₃ h1 hlt; have := Rat.lt_trans h2 this; exact Rat.lt_irrefl this
  | inr heq => rw [<-heq, Rat.mul_zero] at h2; exact Rat.lt_irrefl h2

theorem le_iff_sub_nonneg' (x y : Rat) : y ≤ x ↔ y - x ≤ 0 := by
  rw [Rat.le_iff_sub_nonneg]
  rw [Rat.nonneg_iff_sub_nonpos]
  rw [Rat.neg_sub]

theorem lt_iff_sub_pos' (x y : Rat) : y < x ↔ y - x < 0 := by
  rw [Rat.lt_iff_sub_pos]
  rw [Rat.pos_iff_neg_nonpos]
  rw [Rat.neg_sub]

theorem lt_of_sub_eq_neg' {c₁ c₂ : Rat} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (h : c₁ * (a₁ - a₂) = c₂ * (b₁ - b₂)) : (a₁ < a₂) → (b₁ < b₂) := by
  intro h2
  have := (Rat.lt_iff_sub_pos' a₂ a₁).mp h2
  have : 0 < c₁ * (a₁ - a₂) := mul_sign₁ hc₁ this
  rw [h] at this
  have := neg_of_mul_pos c₂ (b₁ - b₂) hc₂ this
  exact (lt_iff_sub_pos' b₂ b₁).mpr this

theorem lt_of_sub_eq_neg {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact lt_of_sub_eq_neg' hc₁ hc₂ h
  · intro h2
    exact lt_of_sub_eq_neg' (c₁ := c₂) (c₂ := c₁) (a₁ := b₁) (a₂ := b₂) (b₁ := a₁) (b₂ := a₂) hc₂ hc₁ (Eq.symm h) h2

theorem le_of_sub_eq_pos {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  have {c x y : Rat} (hc : c > 0) : (c * (x - y) ≤ 0) = (x - y ≤ 0) := by
    rw (config := { occs := .pos [1] }) [← Rat.mul_zero c, Rat.mul_le_mul_left hc]
  apply Bool.eq_iff_iff.mpr; rw [Rat.ble_eq_true, Rat.ble_eq_true]; apply Iff.of_eq
  rw [le_eq_sub_le_zero, @le_eq_sub_le_zero b₁, ← this hc₁, ← this hc₂, h]

theorem le_of_sub_eq_neg' {c₁ c₂ : Rat} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (h : c₁ * (a₁ - a₂) = c₂ * (b₁ - b₂)) : (a₁ ≤ a₂) → (b₁ ≤ b₂) := by
  intro h2
  have := (Rat.le_iff_sub_nonneg' a₂ a₁).mp h2
  have : 0 ≤ c₁ * (a₁ - a₂) := le_mul_of_lt_of_le c₁ (a₁ - a₂) hc₁ this
  rw [h] at this
  have := nonpos_of_mul_nonneg c₂ (b₁ - b₂) hc₂ this
  exact (Rat.le_iff_sub_nonneg' b₂ b₁).mpr this

theorem le_of_sub_eq_neg {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  apply Bool.eq_iff_iff.mpr; rw [Rat.ble_eq_true, Rat.ble_eq_true]
  constructor
  · exact le_of_sub_eq_neg' hc₁ hc₂ h
  · intro h2
    exact le_of_sub_eq_neg' (c₁ := c₂) (c₂ := c₁) (a₁ := b₁) (a₂ := b₂) (b₁ := a₁) (b₂ := a₂) hc₂ hc₁ (Eq.symm h) h2

theorem eq_of_sub_eq {c₁ c₂ : Rat} (hc₁ : !(c₁ =ᵇ 0)) (hc₂ : !(c₂ =ᵇ 0)) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁ =ᵇ a₂) =ᵇ (b₁ =ᵇ b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc₁ hc₂
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq]
  apply Iff.intro
  · intro ha
    rw [ha] at h
    simp only [Rat.sub_self, Rat.mul_zero] at h
    have := Rat.mul_eq_zero_left hc₂ (Eq.symm h)
    rw [eq_eq_sub_eq_zero]
    exact this
  · intro hb
    rw [hb] at h
    simp only [Rat.sub_self, Rat.mul_zero] at h
    have := Rat.mul_eq_zero_left hc₁ h
    rw [eq_eq_sub_eq_zero]
    exact this

theorem ge_of_sub_eq_pos {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  have {c x y : Rat} (hc : c > 0) : (c * (x - y) ≥ 0) = (x - y ≥ 0) := by
    rw (config := { occs := .pos [1] }) [← Rat.mul_zero c, ge_iff_le, Rat.mul_le_mul_left hc]
  apply Bool.eq_iff_iff.mpr; rw [Rat.bge_eq_true, Rat.bge_eq_true]; apply Iff.of_eq
  rw [ge_eq_sub_ge_zero, @ge_eq_sub_ge_zero b₁, ← this hc₁, ← this hc₂, h]

theorem mul_neg (a b : Rat) : a * (-b) = - (a * b) :=
  Rat.numDenCasesOn' a fun a_num a_den a_den_nz =>
    Rat.numDenCasesOn' b fun b_num b_den b_den_nz => by
      rw [Rat.divInt_mul_divInt _ _]
      rw [Rat.neg_divInt]
      rw [Rat.divInt_mul_divInt _ _]
      rw [Int.mul_neg, Rat.neg_divInt]

theorem neg_eq {a b : Rat} : -a = -b → a = b := by
  intro h
  have h' := congrArg (fun z => -z) h
  simp only [Rat.neg_neg] at h'
  exact h'

theorem ge_of_sub_eq_neg {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  show a₂.ble a₁ = b₂.ble b₁
  rw [<- Rat.neg_sub, <- Rat.neg_sub b₂ b₁, mul_neg, mul_neg] at h
  have h' := neg_eq h
  exact (Bool.eq.to_eq (le_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h')))

theorem gt_of_sub_eq_pos {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  have {c x y : Rat} (hc : c > 0) : (c * (x - y) > 0) = (x - y > 0) := by
    rw (config := { occs := .pos [1] }) [← Rat.mul_zero c, gt_iff_lt, Rat.mul_lt_mul_left hc]
  apply Bool.eq_iff_iff.mpr; apply Iff.of_eq; show (a₁ > a₂) = (b₁ > b₂)
  rw [gt_eq_sub_gt_zero, @gt_eq_sub_gt_zero b₁, ← this hc₁, ← this hc₂, h]

theorem gt_of_sub_eq_neg {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  show a₂.blt a₁ = b₂.blt b₁
  rw [<- Rat.neg_sub, <- Rat.neg_sub b₂ b₁, mul_neg, mul_neg] at h
  have h' := neg_eq h
  exact (Bool.eq.to_eq (lt_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h')))

theorem cast_blt {a b : Int} : a.blt b = (a : Rat).blt b :=
  Bool.eq_iff_iff.mpr (by rw [Int.blt_eq_true]; exact Rat.cast_lt')

theorem cast_ble {a b : Int} : a.ble b = (a : Rat).ble b :=
  Bool.eq_iff_iff.mpr (by rw [Int.ble_eq_true, Rat.ble_eq_true]; exact Rat.cast_le')

theorem cast_bgt {a b : Int} : a.bgt b = (a : Rat).bgt b :=
  Bool.eq_iff_iff.mpr (by rw [Int.bgt_eq_true]; exact Rat.cast_gt')

theorem cast_bge {a b : Int} : a.bge b = (a : Rat).bge b :=
  Bool.eq_iff_iff.mpr (by rw [Int.bge_eq_true, Rat.bge_eq_true]; exact Rat.cast_ge')

theorem cast_decide_eq {a b : Int} : (a =ᵇ b) = ((a : Rat) =ᵇ b) :=
  Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq]; exact Rat.cast_eq)

theorem lt_of_sub_eq_pos_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_blt]
  exact (Bool.eq.to_eq (lt_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem lt_of_sub_eq_neg_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_blt]
  exact (Bool.eq.to_eq (lt_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem le_of_sub_eq_pos_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_ble]
  exact (Bool.eq.to_eq (le_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem le_of_sub_eq_neg_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_ble]
  exact (Bool.eq.to_eq (le_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem eq_of_sub_eq_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : !(c₁ =ᵇ 0)) (hc₂ : !(c₂ =ᵇ 0)) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁ =ᵇ a₂) =ᵇ (b₁ =ᵇ b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_decide_eq]
  exact (Bool.eq.to_eq (eq_of_sub_eq hc₁ hc₂ (Bool.eq.of_eq h)))

theorem ge_of_sub_eq_pos_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bge]
  exact (Bool.eq.to_eq (ge_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem ge_of_sub_eq_neg_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bge]
  exact (Bool.eq.to_eq (ge_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem gt_of_sub_eq_pos_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bgt]
  exact (Bool.eq.to_eq (gt_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem gt_of_sub_eq_neg_int_left {a₁ a₂ : Int} {b₁ b₂ c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * ↑(a₁ - a₂)) =ᵇ (c₂ * (b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bgt]
  exact (Bool.eq.to_eq (gt_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem lt_of_sub_eq_pos_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_blt]
  exact (Bool.eq.to_eq (lt_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem lt_of_sub_eq_neg_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.blt a₂) =ᵇ (b₁.blt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_blt]
  exact (Bool.eq.to_eq (lt_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem le_of_sub_eq_pos_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_ble]
  exact (Bool.eq.to_eq (le_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem le_of_sub_eq_neg_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.ble a₂) =ᵇ (b₁.ble b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_ble]
  exact (Bool.eq.to_eq (le_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem eq_of_sub_eq_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : !(c₁ =ᵇ 0)) (hc₂ : !(c₂ =ᵇ 0)) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁ =ᵇ a₂) =ᵇ (b₁ =ᵇ b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_decide_eq]
  exact (Bool.eq.to_eq (eq_of_sub_eq hc₁ hc₂ (Bool.eq.of_eq h)))

theorem ge_of_sub_eq_pos_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bge]
  exact (Bool.eq.to_eq (ge_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem ge_of_sub_eq_neg_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.bge a₂) =ᵇ (b₁.bge b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bge]
  exact (Bool.eq.to_eq (ge_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem gt_of_sub_eq_pos_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.bgt 0) (hc₂ : c₂.bgt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bgt]
  exact (Bool.eq.to_eq (gt_of_sub_eq_pos hc₁ hc₂ (Bool.eq.of_eq h)))

theorem gt_of_sub_eq_neg_int_right {a₁ a₂ : Rat} {b₁ b₂ : Int} {c₁ c₂ : Rat} (hc₁ : c₁.blt 0) (hc₂ : c₂.blt 0) (h : (c₁ * (a₁ - a₂)) =ᵇ (c₂ * ↑(b₁ - b₂))) : (a₁.bgt a₂) =ᵇ (b₁.bgt b₂) := by
  apply Bool.eq.of_eq
  have h := (Bool.eq.to_eq h)
  rw [Rat.intCast_sub] at h
  rw [cast_bgt]
  exact (Bool.eq.to_eq (gt_of_sub_eq_neg hc₁ hc₂ (Bool.eq.of_eq h)))

theorem mul_sign₆ (ha : a.bgt 0) (hb : b.bgt 0) : (a * b).bgt 0 :=
  (show a > 0 → b > 0 → a * b > 0 from Rat.numDenCasesOn' a fun a_num a_den a_den_nz ha =>
    Rat.numDenCasesOn' b fun b_num b_den b_den_nz hb => by
      have : 0 < a_den := Nat.zero_lt_of_ne_zero a_den_nz
      have a_den_pos : (0 : Int) < a_den := Int.natCast_pos.mpr this
      have a_num_pos : 0 < a_num := (Rat.divInt_pos_iff_of_pos_right a_den_pos).mp ha
      have : 0 < b_den := Nat.zero_lt_of_ne_zero b_den_nz
      have b_den_pos : (0 : Int) < b_den := Int.natCast_pos.mpr this
      have b_num_pos : 0 < b_num := (Rat.divInt_pos_iff_of_pos_right b_den_pos).mp hb
      have bar : (a_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr a_den_nz
      have bar' : (b_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr b_den_nz
      rw [Rat.divInt_mul_divInt _ _]
      have : 0 < (a_den : Int) * b_den := Int.mul_pos a_den_pos b_den_pos
      apply (Rat.divInt_pos_iff_of_pos_right this).mpr
      exact Int.mul_pos a_num_pos b_num_pos) ha hb

theorem Int.square_pos {i : Int} : i ≠ 0 → 0 < i * i := by
  intro h
  cases Int.lt_or_lt_of_ne h with
  | inl h' => exact Int.mul_pos_of_neg_of_neg h' h'
  | inr h' => exact Int.mul_pos h' h'

theorem mul_sign₀ (ha : !(a =ᵇ 0)) : (a * a).bgt 0 :=
  (show a ≠ 0 → a * a > 0 from Rat.numDenCasesOn' a fun a_num a_den a_den_nz ha => by
    have : a_num ≠ 0 := (Rat.mkRat_ne_zero a_den_nz).mp ha
    have : 0 < a_num * a_num := Int.square_pos this
    have bar : (a_den : Int) ≠ (0 : Int) := Int.ofNat_ne_zero.mpr a_den_nz
    have foo : (0 : Int) < a_den * a_den := Int.square_pos bar
    rw [Rat.divInt_mul_divInt _ _]
    exact (Rat.divInt_pos_iff_of_pos_right foo).mpr this) (Bool.not_decide_eq_true_iff.mp ha)

theorem mul_sign₂ (ha : a.blt 0) (hb : !(b =ᵇ 0)) :
    (a * b * b).blt 0 := by
  have := mul_sign₀ hb
  rw [Rat.mul_assoc]
  exact mul_sign₃ ha this

theorem mul_sign₅ (ha : a.bgt 0) (hb : !(b =ᵇ 0)) :
    (a * b * b).bgt 0 := by
  have := mul_sign₀ hb
  rw [Rat.mul_assoc]
  exact mul_sign₆ ha this

theorem mul_pos_lt : (c.bgt 0 && a.blt b).imp ((c * a).blt (c * b)) := by
  simp only [Bool.imp_eq_true, Bool.and_eq_true, Rat.bgt_eq_true, Rat.blt_eq_true]
  intro h
  have ⟨h1, h2⟩ := h
  exact (Rat.mul_lt_mul_left h1).mpr h2

theorem mul_pos_le : (c.bgt 0 && a.ble b).imp ((c * a).ble (c * b)) := by
  simp only [Bool.imp_eq_true, Bool.and_eq_true, Rat.bgt_eq_true, Rat.ble_eq_true]
  intro h
  have ⟨h1, h2⟩ := h
  exact (Rat.mul_le_mul_left h1).mpr h2

theorem mul_pos_gt : (c.bgt 0 && a.bgt b).imp ((c * a).bgt (c * b)) :=
  mul_pos_lt (a := b) (b := a)

theorem mul_pos_ge : (c.bgt 0 && a.bge b).imp ((c * a).bge (c * b)) :=
  mul_pos_le (a := b) (b := a)

theorem mul_pos_eq : (c.bgt 0 && (a =ᵇ b)).imp (c * a =ᵇ c * b) := by
  simp only [Bool.imp_eq_true, Bool.and_eq_true, Rat.bgt_eq_true, decide_eq_true_eq]
  intro h
  rw [h.2]

theorem mul_neg_lt : (c.blt 0 && a.blt b).imp ((c * a).bgt (c * b)) :=
  Bool.imp_and_of <| Rat.numDenCasesOn' a fun a_num a_den a_den_nz =>
    Rat.numDenCasesOn' b fun b_num b_den b_den_nz =>
      Rat.numDenCasesOn' c fun c_num c_den c_den_nz => by
        rintro ⟨h1, h2⟩
        rw [Rat.divInt_mul_divInt _ _]
        rw [Rat.divInt_mul_divInt _ _]
        have c_den_pos : (0 : Int) < c_den := Int.cast_pos' c_den_nz
        have a_den_pos : (0 : Int) < a_den := Int.cast_pos' a_den_nz
        have b_den_pos : (0 : Int) < b_den := Int.cast_pos' b_den_nz
        have : c_num < 0 := (Rat.divInt_neg_iff_of_neg_right c_den_pos).mp h1
        have h3 := (Rat.divInt_lt_divInt a_den_pos b_den_pos).mp h2
        have ca_pos : (0 : Int) < c_den * a_den := Int.mul_pos c_den_pos a_den_pos
        have cb_pos : (0 : Int) < c_den * b_den := Int.mul_pos c_den_pos b_den_pos
        show (Rat.divInt (c_num * b_num) (↑c_den * ↑b_den) < Rat.divInt (c_num * a_num) (↑c_den * ↑a_den))
        rw [(Rat.divInt_lt_divInt cb_pos ca_pos)]
        have c_num_neg : c_num < 0 := (Rat.divInt_neg_iff_of_neg_right c_den_pos).mp h1
        rw [Int.mul_assoc, Int.mul_assoc]
        apply Int.mul_lt_mul_of_neg_left _ c_num_neg
        rw [Int.mul_comm, Int.mul_comm b_num (c_den * a_den)]
        rw [Int.mul_assoc, Int.mul_assoc]
        apply Int.mul_lt_mul_of_pos_left _ c_den_pos
        rw [Int.mul_comm, Int.mul_comm a_den b_num]
        exact h3

theorem mul_neg_gt : (c.blt 0 && a.bgt b).imp ((c * a).blt (c * b)) :=
  mul_neg_lt (a := b) (b := a)

theorem mul_neg_eq : (c.blt 0 && (a =ᵇ b)).imp (c * a =ᵇ c * b) := by
  simp only [Bool.imp_eq_true, Bool.and_eq_true, Rat.blt_eq_true, decide_eq_true_eq]
  intro h
  rw [h.2]

theorem Int.mul_le_mul_of_neg_left {a b c : Int} (h : b ≤ a) (hc : c < 0) : c * a ≤ c * b :=
  match Int.le_iff_eq_or_lt.mp h with
  | Or.inl heq => by rw [heq]; exact Int.le_refl (c * a)
  | Or.inr hlt => by have := Int.mul_lt_mul_of_neg_left hlt hc; exact Int.le_of_lt this

theorem Int.mul_le_mul_of_pos_left {a b c : Int} (h : a ≤ b) (hc : 0 < c) : c * a ≤ c * b :=
  match Int.le_iff_eq_or_lt.mp h with
  | Or.inl heq => by rw [heq]; exact Int.le_refl (c * b)
  | Or.inr hlt => by have := Int.mul_lt_mul_of_pos_left hlt hc; exact Int.le_of_lt this

theorem Rat.neg_mul (a b : Rat) : -a * b = - (a * b) := by
  rw [Rat.mul_comm]
  rw [Rat.mul_neg]
  rw [Rat.mul_comm]

theorem Int.ge_of_mul_le_mul_left_neg {a b c : Int} (w : a * b ≤ a * c) (h : a < 0) : c ≤ b := by
  have w := Int.sub_nonneg_of_le w
  rw [← Int.mul_sub] at w
  have w := Int.ediv_nonpos_of_nonneg_of_nonpos w (Int.le_of_lt h)
  rw [Int.mul_ediv_cancel_left _ (Int.ne_of_lt h)] at w
  exact Int.le_of_sub_nonpos w

theorem Int.mul_le_mul_neg {a b c : Int} (h : a < 0) : a * b ≤ a * c <-> c ≤ b :=
  ⟨fun x => ge_of_mul_le_mul_left_neg x h , fun x => mul_le_mul_of_neg_left x h⟩

theorem Rat.mul_le_mul_of_neg_left (a b c : Rat) : c < 0 -> (a ≤ b <-> c * a ≥ c * b) :=
  Rat.numDenCasesOn' a fun a_num a_den a_den_nz =>
    Rat.numDenCasesOn' b fun b_num b_den b_den_nz =>
      Rat.numDenCasesOn' c fun c_num c_den c_den_nz => by
        intro h1
        have : (0 : Int) < c_den := Int.cast_pos' c_den_nz
        have c_num_neg : c_num < 0 := (Rat.divInt_neg_iff_of_neg_right this).mp h1
        clear h1
        have a_den_pos : (0 : Int) < a_den := Int.cast_pos' a_den_nz
        have b_den_pos : (0 : Int) < b_den := Int.cast_pos' b_den_nz
        have c_den_pos : (0 : Int) < c_den := Int.cast_pos' c_den_nz
        have a_den_nz' : (a_den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr a_den_nz
        have b_den_nz' : (b_den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr b_den_nz
        have c_den_nz' : (c_den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr c_den_nz
        have ca_den_pos : (0 : Int) < c_den * a_den := Int.mul_pos this a_den_pos
        have cb_den_pos : (0 : Int) < c_den * b_den := Int.mul_pos this b_den_pos
        rw [Rat.divInt_le_divInt a_den_pos b_den_pos]
        rw [Rat.divInt_mul_divInt _ _]
        rw [Rat.divInt_mul_divInt _ _]
        show a_num * ↑b_den ≤ b_num * ↑a_den ↔ Rat.divInt _ _ ≤ Rat.divInt _ _
        rw [Rat.divInt_le_divInt cb_den_pos ca_den_pos]
        rw [Int.mul_assoc, Int.mul_assoc]
        rw [Int.mul_le_mul_neg c_num_neg]
        rw [Int.mul_comm a_num (c_den * b_den)]
        rw [Int.mul_comm b_num (c_den * a_den)]
        rw [Int.mul_assoc, Int.mul_assoc]
        constructor
        · intro h2; rw [Int.mul_comm b_den a_num, Int.mul_comm a_den b_num]; exact Int.mul_le_mul_of_pos_left h2 this
        · intro h2; rw [Int.mul_comm a_num b_den, Int.mul_comm b_num a_den]; exact Int.le_of_mul_le_mul_left h2 this

theorem mul_neg_le : (c.blt 0 && a.ble b).imp ((c * a).bge (c * b)) :=
  Bool.imp_and_of fun h =>
    decide_eq_true ((Rat.mul_le_mul_of_neg_left a b c h.1).mp (of_decide_eq_true h.2))

theorem mul_neg_ge : (c.blt 0 && a.bge b).imp ((c * a).ble (c * b)) :=
  mul_neg_le (a := b) (b := a)

theorem mul_tangent_mp_lower (h : x * y ≤ b * x + a * y - a * b)
  : x ≤ a ∧ y ≥ b ∨ x ≥ a ∧ y ≤ b := by
  apply Classical.or_iff_not_imp_right.mpr
  have h := Rat.add_le_add_left (c := (- b * x)).mpr h
  rw [Rat.sub_eq_add_neg] at h
  rw [Rat.add_assoc (b * x)] at h
  rw [<- Rat.add_assoc (-b * x) (b * x) (a * y + -(a * b))] at h
  rw [Rat.neg_mul] at h
  rw [Rat.neg_self_add] at h
  rw [Rat.zero_add] at h
  rw [<- Rat.neg_mul, Rat.mul_comm] at h
  rw [<- Rat.mul_add x (-b) y] at h
  rw [<- Rat.mul_neg] at h
  rw [<- Rat.mul_add] at h
  rw [Rat.add_comm] at h
  rw [<- Rat.sub_eq_add_neg] at h
  intro h2
  have h2 := Classical.not_and_iff_not_or_not.mp h2
  rw [Rat.not_le, Rat.not_le] at h2
  cases h2 with
  | inl h2 =>
    constructor
    · exact le_of_lt h2
    · apply Classical.byContradiction
      intro h3
      rw [Rat.not_le] at h3
      have h3 := (Rat.lt_iff_sub_pos' _ _).mp h3
      rw [Rat.mul_comm, Rat.mul_comm a _] at h
      have := (Rat.mul_le_mul_of_neg_left _ _ _ h3).mpr h
      have := Rat.lt_of_lt_of_le h2 this
      exact Rat.lt_irrefl this
  | inr h2 =>
    rw [and_comm]
    constructor
    · exact le_of_lt h2
    · apply Classical.byContradiction
      intro h3
      rw [Rat.not_le] at h3
      rw [Rat.mul_comm, Rat.mul_comm a _] at h
      have : 0 < y - b := (Rat.lt_iff_sub_pos b y).mp h2
      rw [Rat.mul_le_mul_left this] at h
      exact Rat.lt_irrefl (Rat.lt_of_le_of_lt h h3)

theorem mul_tangent_mpr_lower (h : x ≤ a ∧ y ≥ b ∨ x ≥ a ∧ y ≤ b)
  : x * y ≤ b * x + a * y - a * b := by
  rw [<- Rat.add_le_add_left (c := -b * x)]
  rw [Rat.sub_eq_add_neg]
  rw [Rat.add_assoc (b * x)]
  rw [<- Rat.add_assoc (-b * x) (b * x) (a * y + -(a * b))]
  rw [Rat.neg_mul]
  rw [Rat.neg_self_add]
  rw [Rat.zero_add]
  rw [<- Rat.neg_mul, Rat.mul_comm]
  rw [<- Rat.mul_add x (-b) y]
  rw [<- Rat.mul_neg]
  rw [<- Rat.mul_add]
  rw [Rat.add_comm]
  rw [<- Rat.sub_eq_add_neg]
  rw [Rat.mul_comm, Rat.mul_comm a _]
  cases h with
  | inl h =>
    have ⟨h1, h2⟩ := h
    have : 0 ≤ y - b := (Rat.le_iff_sub_nonneg b y).mp h2
    cases Rat.le_iff_eq_or_lt.mp this with
    | inl lt => rw [Rat.mul_le_mul_left lt]; exact h1
    | inr eq => rw [<- eq]; simp only [Rat.zero_mul, ge_iff_le]; rfl
  | inr h =>
    have ⟨h1, h2⟩ := h
    have : y - b ≤ 0 := (le_iff_sub_nonneg' b y).mp h2
    cases Rat.le_iff_eq_or_lt.mp this with
    | inl lt => show (y - b) * a ≥ (y - b) * x; rw [<- Rat.mul_le_mul_of_neg_left a x _ lt]; exact h1
    | inr eq => rw [eq]; simp only [Rat.zero_mul, ge_iff_le]; rfl

theorem mul_tangent_lower :
  x * y ≤ b * x + a * y - a * b ↔ x ≤ a ∧ y ≥ b ∨ x ≥ a ∧ y ≤ b :=
  ⟨mul_tangent_mp_lower, mul_tangent_mpr_lower⟩

theorem mul_tangent_lower_eq {x y : Rat} :
    ((x * y).ble (b * x + a * y - a * b)) =ᵇ (x.ble a && y.bge b || x.bge a && y.ble b) :=
  Bool.eq.of_decide_iff_or_and mul_tangent_lower

theorem mul_tangent_mp_upper (h : x * y ≥ b * x + a * y - a * b)
  : x ≤ a ∧ y ≤ b ∨ x ≥ a ∧ y ≥ b := by
  apply Classical.or_iff_not_imp_right.mpr
  have h := Rat.add_le_add_left (c := (- b * x)).mpr h
  rw [Rat.sub_eq_add_neg (b * x + a * y) _] at h
  rw [Rat.add_assoc (b * x)] at h
  rw [<- Rat.add_assoc (-b * x) (b * x) (a * y + -(a * b))] at h
  rw [Rat.neg_mul] at h
  rw [Rat.neg_self_add] at h
  rw [Rat.zero_add] at h
  rw [<- Rat.neg_mul b, Rat.mul_comm (-b) x] at h
  rw [<- Rat.mul_add x (-b) y] at h
  rw [<- Rat.mul_neg] at h
  rw [<- Rat.mul_add] at h
  rw [Rat.add_comm (-b) y] at h
  rw [<- Rat.sub_eq_add_neg] at h
  rw [Rat.mul_comm, Rat.mul_comm x _] at h
  intro h2
  have h2 := Classical.not_and_iff_not_or_not.mp h2
  rw [Rat.not_le, Rat.not_le] at h2
  cases h2 with
  | inl h2 =>
    constructor
    · exact le_of_lt h2
    · apply Classical.byContradiction
      intro h3
      rw [Rat.not_le] at h3
      have : 0 < y - b := (Rat.lt_iff_sub_pos b y).mp h3
      rw [Rat.mul_le_mul_left this] at h
      exact Rat.lt_irrefl (Rat.lt_of_lt_of_le h2 h)
  | inr h2 =>
    constructor
    · have : y - b < 0 := by exact (lt_iff_sub_pos' b y).mp h2
      exact (Rat.mul_le_mul_of_neg_left _ _ _ this).mpr h
    · exact le_of_lt h2

theorem mul_tangent_mpr_upper (h : x ≤ a ∧ y ≤ b ∨ x ≥ a ∧ y ≥ b)
  : x * y ≥ b * x + a * y - a * b := by
  show _ ≤ _
  rw [<- Rat.add_le_add_left (c := -b * x)]
  show _ ≥ _
  rw [Rat.sub_eq_add_neg (b * x + a * y) _]
  rw [Rat.add_assoc (b * x)]
  rw [<- Rat.add_assoc (-b * x) (b * x) (a * y + -(a * b))]
  rw [Rat.neg_mul]
  rw [Rat.neg_self_add]
  rw [Rat.zero_add]
  rw [<- Rat.neg_mul, Rat.mul_comm]
  rw [<- Rat.mul_add x (-b) y]
  rw [<- Rat.mul_neg]
  rw [<- Rat.mul_add]
  rw [Rat.add_comm]
  rw [<- Rat.sub_eq_add_neg]
  rw [Rat.mul_comm, Rat.mul_comm a _]
  cases h with
  | inl h =>
    have ⟨h1, h2⟩ := h
    cases Rat.le_iff_eq_or_lt.mp h2 with
    | inl lt =>
      have : y - b < 0 := (lt_iff_sub_pos' b y).mp lt
      exact (Rat.mul_le_mul_of_neg_left x a (y - b) this).mp h1
    | inr eq => rw [eq]; simp only [Rat.sub_self, Rat.zero_mul, ge_iff_le]; rfl
  | inr h =>
    have ⟨h1, h2⟩ := h
    cases Rat.le_iff_eq_or_lt.mp h2 with
    | inl lt =>
      have : 0 < y - b := (Rat.lt_iff_sub_pos b y).mp lt
      show _ ≤ _
      rw [Rat.mul_le_mul_left this]
      exact h1
    | inr eq => rw [eq]; simp only [Rat.sub_self, Rat.zero_mul, ge_iff_le]; rfl

theorem mul_tangent_upper
  : x * y ≥ b * x + a * y - a * b ↔ x ≤ a ∧ y ≤ b ∨ x ≥ a ∧ y ≥ b :=
  ⟨mul_tangent_mp_upper, mul_tangent_mpr_upper⟩

theorem mul_tangent_upper_eq {x y : Rat} :
    ((x * y).bge (b * x + a * y - a * b)) =ᵇ (x.ble a && y.ble b || x.bge a && y.bge b) :=
  Bool.eq.of_decide_iff_or_and mul_tangent_upper

end Smt.Reconstruct.Rat
