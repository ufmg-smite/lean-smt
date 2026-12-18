/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.BitVec.Core

@[expose] public section

namespace Smt.Reconstruct.BitVec.Rewrite

open Function

/-! The rewrites are stated over the reconstructions of SMT-LIB terms: `bvult` is `BitVec.ult`,
`bvugt` is `BitVec.ugt` (see `Smt.Reconstruct.BitVec.Core`), `(= t s)` is `t =ᵇ s`, `ite` is
`bif`, and the Boolean connectives are `!`, `&&`, `||`, and `^^`. A rewrite `(= lhs rhs)` is stated
as `lhs =ᵇ rhs`. -/

-- https://github.com/cvc5/cvc5/blob/main/src/theory/bv/rewrites-elimination

private theorem testBit_eq_decide_le {m n : Nat} (h : m < 2 ^ (n + 1)) :
    m.testBit n = decide (2 ^ n ≤ m) := by
  rw [Nat.pow_succ] at h
  by_cases hm : m < 2 ^ n
  · rw [Nat.testBit_lt_two_pow hm]; simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 ^ n + k := ⟨m - 2 ^ n, by omega⟩
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
    simp

private theorem intMin_eq_cast {n w : Nat} (h : 1 + n = w) :
    BitVec.intMin w = (1#1 ++ 0#n).cast h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_intMin, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_zero]
  split
  · simp; omega
  · simp; omega

-- Operator Elimination Rules

theorem ugt_eliminate {w : Nat} {x y : BitVec w} : (x.ugt y) =ᵇ (y.ult x) :=
  Bool.eq.of_eq <| rfl
theorem uge_eliminate {w : Nat} {x y : BitVec w} : (x.uge y) =ᵇ (y.ule x) :=
  Bool.eq.of_eq <| rfl
theorem sgt_eliminate {w : Nat} {x y : BitVec w} : (x.sgt y) =ᵇ (y.slt x) :=
  Bool.eq.of_eq <| rfl
theorem sge_eliminate {w : Nat} {x y : BitVec w} : (x.sge y) =ᵇ (y.sle x) :=
  Bool.eq.of_eq <| rfl
theorem sle_eliminate {w : Nat} {x y : BitVec w} : (x.sle y) =ᵇ (!y.slt x) :=
  Bool.eq.of_eq <| BitVec.sle_eq_not_slt

theorem redor_eliminate {w : Nat} {x : BitVec w} : x.smtRedor =ᵇ (~~~(x.smtComp (0#w))) := by
  apply Bool.eq.of_eq
  unfold BitVec.smtRedor BitVec.smtComp
  split <;> decide
theorem redand_eliminate {w : Nat} {x : BitVec w} : x.smtRedand =ᵇ (x.smtComp (~~~(0#w))) := by
  apply Bool.eq.of_eq
  rw [BitVec.not_zero]; rfl

theorem ule_eliminate {w : Nat} {x y : BitVec w} : (x.ule y) =ᵇ (!y.ult x) :=
  Bool.eq.of_decide_iff_not BitVec.not_lt.symm
theorem comp_eliminate {w : Nat} {x y : BitVec w} :
    (x.smtComp y) =ᵇ (bif x =ᵇ y then 1#1 else 0#1) :=
  Bool.eq.of_eq (Bool.cond_decide (x = y) 1#1 0#1).symm

theorem rotate_left_eliminate_1 {w : Nat} {x : BitVec w} {amount : Nat}
    (h : (amount % w = 0) = False) (hw : 0 < w) :
    Bool.eq (x.rotateLeft amount)
      ((x.extractLsb (w - (1 + amount % w)) 0 ++ x.extractLsb (w - 1) (w - amount % w)).cast
        (by have := of_eq_false h; have := Nat.mod_lt amount hw; omega)) := by
  apply Bool.eq.of_eq
  have ha := Nat.mod_lt amount hw
  have ha0 := of_eq_false h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb]
  generalize amount % w = a at *
  rw [show w - 1 - (w - a) + 1 = a by omega, show w - (1 + a) - 0 + 1 = w - a by omega]
  by_cases hia : i < a
  · simp [hia]
  · simp [hia, hi, show i - a < w - a by omega]
theorem rotate_left_eliminate_2 {w : Nat} {x : BitVec w} {amount : Nat} (h : amount % w = 0) :
    (x.rotateLeft amount) =ᵇ x := by
  apply Bool.eq.of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [h, hi]
theorem rotate_right_eliminate_1 {w : Nat} {x : BitVec w} {amount : Nat}
    (h : (amount % w = 0) = False) (hw : 0 < w) :
    Bool.eq (x.rotateRight amount)
      ((x.extractLsb (amount % w - 1) 0 ++ x.extractLsb (w - 1) (amount % w)).cast
        (by have := of_eq_false h; have := Nat.mod_lt amount hw; omega)) := by
  apply Bool.eq.of_eq
  have ha := Nat.mod_lt amount hw
  have ha0 := of_eq_false h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb]
  generalize amount % w = a at *
  rw [show w - 1 - a + 1 = w - a by omega, show a - 1 - 0 + 1 = a by omega]
  by_cases hia : i < w - a
  · simp [hia]
  · simp [hia, hi, show i - (w - a) < a by omega]
theorem rotate_right_eliminate_2 {w : Nat} {x : BitVec w} {amount : Nat} (h : amount % w = 0) :
    (x.rotateRight amount) =ᵇ x := by
  apply Bool.eq.of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [h, hi]

theorem nand_eliminate {w : Nat} {x y : BitVec w} : (x.smtNand y) =ᵇ (~~~(x &&& y)) :=
  Bool.eq.of_eq <| rfl
theorem nor_eliminate {w : Nat} {x y : BitVec w} : (x.smtNor y) =ᵇ (~~~(x ||| y)) :=
  Bool.eq.of_eq <| rfl
theorem xnor_eliminate {w : Nat} {x y : BitVec w} : (x.smtXnor y) =ᵇ (~~~(x ^^^ y)) :=
  Bool.eq.of_eq <| rfl

theorem sdiv_eliminate {w : Nat} {x y : BitVec w} :
    Bool.eq (x.smtSDiv y)
      (bif (x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) ^^
          (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) then -((bif x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -x else x).smtUDiv
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -y else y)) else (bif x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -x else x).smtUDiv
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -y else y)) := by
  apply Bool.eq.of_eq
  have hx : (x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) = x.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_one_iff rfl]
  have hy : (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) = y.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_one_iff rfl]
  rw [hx, hy, BitVec.smtSDiv_eq]
  cases x.msb <;> cases y.msb <;> simp

theorem zero_extend_eliminate {w : Nat} {x : BitVec w} {n : Nat} :
    (x.zeroExtend (w + n)) =ᵇ ((0#n ++ x).cast (by omega)) := by
  apply Bool.eq.of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_zero]
  split
  · simp; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inr (BitVec.getLsbD_of_ge x i (by omega))

theorem uaddo_eliminate {w : Nat} {x y : BitVec w} :
    Bool.eq (x.uaddOverflow y)
      (((0#1 ++ x) + (0#1 ++ y)).extractLsb w w =ᵇ (1#1).cast (by omega)) := by
  apply Bool.eq.of_eq
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← eq_iff_iff]
  rw [BitVec.extractLsb_eq_one_iff, ← BitVec.testBit_toNat, BitVec.toNat_add, BitVec.toNat_append,
    BitVec.toNat_append]
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have hp : 2 ^ (1 + w) = 2 * 2 ^ w := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
  rw [Nat.mod_eq_of_lt (by omega), testBit_eq_decide_le (by rw [Nat.pow_succ]; omega)]
  simp [BitVec.uaddOverflow]
theorem saddo_eliminate {w : Nat} {x y : BitVec w} :
    Bool.eq (x.saddOverflow y)
      ((((x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) &&
            (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega))) &&
          ((x + y).extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega))) ||
        (((x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) &&
            (y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega))) &&
          ((x + y).extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)))) := by
  apply Bool.eq.of_eq
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [← eq_iff_iff]
  simp only [BitVec.extractLsb_msb_eq_one_iff rfl, BitVec.extractLsb_msb_eq_zero_iff rfl,
    BitVec.saddOverflow_eq]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> simp
theorem sdivo_eliminate {w : Nat} {x y : BitVec w} (hw : 0 < w) :
    Bool.eq (x.sdivOverflow y)
      ((x =ᵇ (1#1 ++ 0#(w - 1)).cast (by omega)) && (y =ᵇ ~~~(0#w))) := by
  apply Bool.eq.of_eq
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← eq_iff_iff]
  rw [BitVec.sdivOverflow_eq, ← intMin_eq_cast, BitVec.not_zero]
  simp [hw]
theorem smod_eliminate {w : Nat} {x y : BitVec w} :
    Bool.eq (x.smod y)
      (bif (bif x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then x else -x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then y else -y) =ᵇ 0#w then (bif x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then x else -x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then y else -y) else bif (x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) &&
          (y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) then (bif x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then x else -x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then y else -y) else bif (x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) &&
          (y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) then -((bif x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then x else -x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then y else -y)) + y else bif (x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) &&
          (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) then (bif x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then x else -x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then y else -y) + y else -((bif x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then x else -x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega) then y else -y))) := by
  apply Bool.eq.of_eq
  have hx0 : (x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) = !x.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_zero_iff rfl]; simp
  have hy0 : (y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) = !y.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_zero_iff rfl]; simp
  have hx1 : (x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) = x.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_one_iff rfl]
  have hy1 : (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) = y.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_one_iff rfl]
  rw [hx0, hy0, hx1, hy1, BitVec.smod_eq, BitVec.umod_eq]
  cases x.msb <;> cases y.msb <;> simp
  · rw [BitVec.sub_eq_add_neg, BitVec.add_comm y]
  · intro hu
    rw [hu, BitVec.neg_zero]

theorem srem_eliminate {w : Nat} {x y : BitVec w} :
    Bool.eq (x.srem y)
      (bif x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -((bif x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -x else x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -y else y)) else (bif x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -x else x) %
          (bif y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega) then -y else y)) := by
  apply Bool.eq.of_eq
  have hx : (x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) = x.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_one_iff rfl]
  have hy : (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) = y.msb := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitVec.extractLsb_msb_eq_one_iff rfl]
  rw [hx, hy, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;> simp

theorem usubo_eliminate {n : Nat} {x y : BitVec n} :
    Bool.eq (x.usubOverflow y)
      ((x.zeroExtend (n + 1) - y.zeroExtend (n + 1)).extractLsb n n =ᵇ
        (1#1).cast (by omega)) := by
  apply Bool.eq.of_eq
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← eq_iff_iff]
  have hx := x.isLt
  have hy := y.isLt
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hx' : (x.zeroExtend (n + 1)).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hy' : (y.zeroExtend (n + 1)).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.usubOverflow_eq, BitVec.extractLsb_eq_one_iff, ← BitVec.testBit_toNat]
  by_cases hxy : x.toNat < y.toNat
  · rw [BitVec.toNat_sub_of_lt (by rw [BitVec.lt_def, hx', hy']; exact hxy), hx', hy',
      testBit_eq_decide_le (by omega)]
    simp [BitVec.lt_def, hxy]
    omega
  · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hx', hy']; omega), hx', hy',
      Nat.testBit_lt_two_pow (by omega)]
    simp [BitVec.lt_def, hxy]
theorem ssubo_eliminate {w : Nat} {x y : BitVec w} :
    Bool.eq (x.ssubOverflow y)
      ((((x.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)) &&
            (y.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega))) &&
          ((x - y).extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega))) ||
        (((x.extractLsb (w - 1) (w - 1) =ᵇ (0#1).cast (by omega)) &&
            (y.extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega))) &&
          ((x - y).extractLsb (w - 1) (w - 1) =ᵇ (1#1).cast (by omega)))) := by
  apply Bool.eq.of_eq
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [← eq_iff_iff]
  simp only [BitVec.extractLsb_msb_eq_one_iff rfl, BitVec.extractLsb_msb_eq_zero_iff rfl,
    BitVec.ssubOverflow_eq]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> simp

theorem nego_eliminate {w : Nat} {x : BitVec w} (hw : 0 < w) :
    x.negOverflow =ᵇ (x =ᵇ (1#1 ++ 0#(w - 1)).cast (by omega)) := by
  apply Bool.eq.of_eq
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← eq_iff_iff]
  rw [BitVec.negOverflow_eq, ← intMin_eq_cast]
  simp [hw]

end Smt.Reconstruct.BitVec.Rewrite
