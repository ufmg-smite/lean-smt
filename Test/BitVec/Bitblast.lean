import Smt

/-! cvc5 proves these goals by bit-blasting (`BV_BITBLAST_STEP`), one example per operator. -/

open BitVec

-- Bitwise operations

example {x : BitVec 8} : ¬(x = 3#8 ∧ ~~~x = 5#8) := by
  smt

-- Arithmetic

example {x : BitVec 8} : ¬(x = 3#8 ∧ -x = 4#8) := by
  smt

example {x y : BitVec 8} : ¬(x = 7#8 ∧ y = 2#8 ∧ x.smtUDiv y = 5#8) := by
  smt

example {x y : BitVec 8} : ¬(x = 7#8 ∧ y = 2#8 ∧ x % y = 0#8) := by
  smt

example (x y : BitVec 4) : (x.smtUDiv y).ule x ∨ y = 0#4 := by
  smt

-- Shifts by a variable amount, at a width that is not a power of two

example {x y : BitVec 5} : ¬(x = 3#5 ∧ y = 1#5 ∧ x <<< y = 7#5) := by
  smt

example {x y : BitVec 5} : ¬(x = 6#5 ∧ y = 1#5 ∧ x >>> y = 2#5) := by
  smt

example {x y : BitVec 5} : ¬(x = 22#5 ∧ y = 1#5 ∧ x.sshiftRight' y = 2#5) := by
  smt

-- Comparisons

example {x y : BitVec 8} : ¬(x = 3#8 ∧ y = 5#8 ∧ y < x) := by
  smt

example {x y : BitVec 8} : ¬(x = 3#8 ∧ y = 5#8 ∧ y ≤ x) := by
  smt

example {x y : BitVec 8} : ¬(x = 1#8 ∧ y = 2#8 ∧ y.slt x) := by
  smt

example {x y : BitVec 8} : ¬(x = 1#8 ∧ y = 2#8 ∧ y.sle x) := by
  smt

example {x y : BitVec 8} : ¬(x = 3#8 ∧ y = 3#8 ∧ x.smtComp y = 0#1) := by
  smt

-- Concatenation, extraction, and sign extension

example {x y : BitVec 4} : ¬(x = 3#4 ∧ y = 1#4 ∧ x ++ y = 0#8) := by
  smt

example {x : BitVec 8} : ¬(x = 6#8 ∧ x.extractLsb 2 1 = 0#2) := by
  smt

example {x : BitVec 8} : ¬(x = 6#8 ∧ x.signExtend 10 = 7#10) := by
  smt

-- `bvite`, and operators with more than two arguments, only come from SMT-LIB input. SMT-LIB input
-- also fixes the order of the declarations, which decides how cvc5 orders the arguments of the
-- commutative operators. The goals are the refutations of the queries, so that the kernel checks
-- their proofs.

#guard_msgs (drop info) in
open Smt in
example (c : BitVec 1) (x y : BitVec 3) :
    (!((c.smtIte x y =ᵇ c.smtIte y x) && !(x =ᵇ y))) = true := by
  reconstruct "(set-logic ALL)
(declare-const c (_ BitVec 1))
(declare-const x (_ BitVec 3))
(declare-const y (_ BitVec 3))
(assert (= (bvite c x y) (bvite c y x)))
(assert (not (= x y)))
(check-sat)"
  assumption

#guard_msgs (drop info) in
open Smt in
example (x y z : BitVec 4) :
    (!((x =ᵇ 3#4) && ((y =ᵇ 6#4) && ((z =ᵇ 12#4) && (x &&& y &&& z =ᵇ 5#4))))) = true := by
  reconstruct "(set-logic ALL)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-const z (_ BitVec 4))
(assert (= x #b0011))
(assert (= y #b0110))
(assert (= z #b1100))
(assert (= (bvand x y z) #b0101))
(check-sat)"
  assumption

#guard_msgs (drop info) in
open Smt in
example (x y z : BitVec 4) :
    (!((x =ᵇ 3#4) && ((y =ᵇ 6#4) && ((z =ᵇ 12#4) && (x ||| y ||| z =ᵇ 5#4))))) = true := by
  reconstruct "(set-logic ALL)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-const z (_ BitVec 4))
(assert (= x #b0011))
(assert (= y #b0110))
(assert (= z #b1100))
(assert (= (bvor x y z) #b0101))
(check-sat)"
  assumption

#guard_msgs (drop info) in
open Smt in
example (x y z : BitVec 4) :
    (!((x =ᵇ 3#4) && ((y =ᵇ 6#4) && ((z =ᵇ 12#4) && (x ^^^ y ^^^ z =ᵇ 5#4))))) = true := by
  reconstruct "(set-logic ALL)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-const z (_ BitVec 4))
(assert (= x #b0011))
(assert (= y #b0110))
(assert (= z #b1100))
(assert (= (bvxor x y z) #b0101))
(check-sat)"
  assumption

#guard_msgs (drop info) in
open Smt in
example (x y z : BitVec 4) :
    (!((x =ᵇ 3#4) && ((y =ᵇ 6#4) && ((z =ᵇ 12#4) && (x + y + z =ᵇ 4#4))))) = true := by
  reconstruct "(set-logic ALL)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-const z (_ BitVec 4))
(assert (= x #b0011))
(assert (= y #b0110))
(assert (= z #b1100))
(assert (= (bvadd x y z) #b0100))
(check-sat)"
  assumption

#guard_msgs (drop info) in
open Smt in
example (x y z : BitVec 4) :
    (!((x =ᵇ 3#4) && ((y =ᵇ 6#4) && ((z =ᵇ 12#4) && (x * y * z =ᵇ 5#4))))) = true := by
  reconstruct "(set-logic ALL)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-const z (_ BitVec 4))
(assert (= x #b0011))
(assert (= y #b0110))
(assert (= z #b1100))
(assert (= (bvmul x y z) #b0101))
(check-sat)"
  assumption

#guard_msgs (drop info) in
open Smt in
example (x y z : BitVec 2) :
    (!((x =ᵇ 1#2) && ((y =ᵇ 2#2) && ((z =ᵇ 3#2) && (x ++ y ++ z =ᵇ 0#6))))) = true := by
  reconstruct "(set-logic ALL)
(declare-const x (_ BitVec 2))
(declare-const y (_ BitVec 2))
(declare-const z (_ BitVec 2))
(assert (= x #b01))
(assert (= y #b10))
(assert (= z #b11))
(assert (= (concat x y z) #b000000))
(check-sat)"
  assumption
