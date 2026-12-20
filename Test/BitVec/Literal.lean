import Smt

open BitVec

theorem bv2_five_eq_one : (5#2 : BitVec 2) = 1#2 := by
  smt

theorem bv2_four_eq_zero : (4#2 : BitVec 2) = 0#2 := by
  smt

theorem bv2_six_eq_two : (6#2 : BitVec 2) = 2#2 := by
  smt

theorem bv2_seven_eq_three : (7#2 : BitVec 2) = 3#2 := by
  smt

theorem bv1_two_eq_zero : (2#1 : BitVec 1) = 0#1 := by
  smt

theorem bv1_three_eq_one : (3#1 : BitVec 1) = 1#1 := by
  smt

theorem bv8_256_eq_zero : (256#8 : BitVec 8) = 0#8 := by
  smt

theorem bv8_257_eq_one : (257#8 : BitVec 8) = 1#8 := by
  smt

theorem bv4_ofNat_19_eq_three : BitVec.ofNat 4 19 = 3#4 := by
  smt

theorem bv2_add_overflow_lits : (5#2 : BitVec 2) + 6#2 = 3#2 := by
  smt

theorem bv2_five_ne_two : (5#2 : BitVec 2) ≠ 2#2 := by
  smt

theorem bv2_hyp_five_eq_one (x : BitVec 2) (h : x = 5#2) : x = 1#2 := by
  smt [h]
