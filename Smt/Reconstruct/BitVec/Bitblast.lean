/-
Copyright (c) 2021-2024 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core

@[expose] public section

/-!
# Lemmas for cvc5's bit-blasting steps

cvc5 bit-blasts a bit-vector `x` of width `n` into the bit-vector `cons xₙ₋₁ (… (cons x₀ nil))` of
its bits, where each bit `xᵢ` is a Boolean formula.
-/

open scoped Smt

namespace BitVec

def bb (x : BitVec w) : BitVec w :=
  (iunfoldr (fun i _ => ((), x.getLsbD i)) ()).snd

theorem self_eq_bb (x : BitVec w) : x = x.bb := by
  unfold bb
  rw [iunfoldr_replace_snd (λ _ => ()) (init:=rfl)]
  intro i
  rfl

theorem eq_of_bb_eq {x x' : BitVec w} (h : x.bb = x') : x =ᵇ x' :=
  Bool.eq.of_eq ((self_eq_bb x).trans h)

theorem cons_eq_cons {a b : Bool} {xs ys : BitVec w} : (cons a xs = cons b ys) = (xs = ys ∧ a = b) := by
  apply propext
  constructor
  · intro h
    exact ⟨by simpa using congrArg (setWidth w) h, by simpa using congrArg BitVec.msb h⟩
  · intro ⟨hxy, hab⟩
    rw [hxy, hab]

/-! cvc5 compares bit-vectors bit by bit from their least significant bits:
`(x =ᵇ y) = ((x₀ =ᵇ y₀) && (… && (xₙ₋₁ =ᵇ yₙ₋₁)))`. -/

theorem decide_eq_cons_cons (a b : Bool) (xs ys : BitVec w) :
    (cons a xs =ᵇ cons b ys) =ᵇ ((xs =ᵇ ys) && (a =ᵇ b)) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, cons_eq_cons]

theorem decide_eq_cons_cons_and (a b acc : Bool) (xs ys : BitVec w) :
    Bool.eq ((cons a xs =ᵇ cons b ys) && acc)
      ((xs =ᵇ ys) && ((a =ᵇ b) && acc)) := by
  rw [(Bool.eq.to_eq (decide_eq_cons_cons a b xs ys)), Bool.and_assoc]
  exact Bool.eq.refl _

theorem decide_eq_nil_nil_and (acc : Bool) : ((nil =ᵇ nil) && acc) =ᵇ acc := by
  rw [Bool.eq.refl nil, Bool.true_and]
  exact Bool.eq.refl _

/-- Carry function for bitwise addition. -/
def adcb' (x y c : Bool) : Bool × Bool := (x && y || Bool.xor x y && c, (Bool.xor (Bool.xor x y) c))

theorem adcb_eq_adcb' : adcb = adcb' := by
  funext x y c
  cases x <;> cases y <;> cases c <;> rfl

/-- Bitwise addition implemented via a ripple carry adder. -/
def adc' (x y : BitVec w) : Bool → Bool × BitVec w :=
  iunfoldr fun (i : Fin w) c => adcb' (x.getLsbD i) (y.getLsbD i) c

theorem adc_eq_adc' : @adc = @adc' := by
  funext x y c
  rw [adc, adc', adcb_eq_adcb']

theorem add_eq_adc' (x y : BitVec w) : x + y = (adc' x y false).snd := by
  rw [add_eq_adc, adc_eq_adc']

theorem add_eq_of_adc'_eq {x y z : BitVec w} (h : (adc' x y false).snd = z) : (x + y) =ᵇ z :=
  Bool.eq.of_eq ((add_eq_adc' x y).trans h)

end BitVec
