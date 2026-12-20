/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core

@[expose] public section

/-!
# cvc5's Boolean, `ite`, and equality rewrite rules over `Bool`

Each theorem states a rewrite `⟦lhs⟧ =ᵇ ⟦rhs⟧` between the reconstructions of the two sides of a
cvc5 rewrite rule, i.e., the proof `Bool.eq ⟦lhs⟧ ⟦rhs⟧ = true` of the SMT formula `(= lhs rhs)`. So
are the conditions of conditional rewrites.
-/

namespace Smt.Reconstruct.Bool

universe u

-- https://github.com/cvc5/cvc5/blob/main/src/theory/booleans/rewrites

section

variable {t s x y w c z y₁ y₂ z₁ : Bool} {xs ys zs : List Bool}

theorem bool_double_not_elim : (!!t) =ᵇ t := Bool.eq.of_eq <| Bool.not_not t
theorem bool_not_true (h : t =ᵇ false) : (!t) =ᵇ true :=
  Bool.eq.of_eq (congrArg not (Bool.eq.to_eq h))
theorem bool_not_false (h : t =ᵇ true) : (!t) =ᵇ false :=
  Bool.eq.of_eq (congrArg not (Bool.eq.to_eq h))

theorem bool_eq_true : (t =ᵇ true) =ᵇ t := Bool.eq.of_eq <| match t with
    | true | false => rfl
theorem bool_eq_false : (t =ᵇ false) =ᵇ (!t) := Bool.eq.of_eq <| match t with
    | true | false => rfl
theorem bool_eq_nrefl : (t =ᵇ !t) =ᵇ false := Bool.eq.of_eq <| match t with
    | true | false => rfl

theorem bool_impl_false1 : (t.imp false) =ᵇ (!t) := Bool.eq.of_eq <| match t with
    | true | false => rfl
theorem bool_impl_false2 : (false.imp t) =ᵇ true := Bool.eq.of_eq <| rfl
theorem bool_impl_true1 : (t.imp true) =ᵇ true := Bool.eq.of_eq <| match t with
    | true | false => rfl
theorem bool_impl_true2 : (true.imp t) =ᵇ t := Bool.eq.of_eq <| rfl
theorem bool_impl_elim : (t.imp s) =ᵇ (!t || s) := Bool.eq.of_eq <| rfl

theorem bool_dual_impl_eq : (t.imp s && s.imp t) =ᵇ (t =ᵇ s) :=
  Bool.eq.of_eq <| match t, s with
    | true, true | true, false | false, true | false, false => rfl

theorem bool_and_conf : (Bool.andN (xs ++ w :: (ys ++ (!w) :: zs))) =ᵇ false := by
  apply Bool.eq.of_eq
  cases w <;> simp
theorem bool_and_conf2 : (Bool.andN (xs ++ (!w) :: (ys ++ w :: zs))) =ᵇ false := by
  apply Bool.eq.of_eq
  cases w <;> simp
theorem bool_or_taut : (Bool.orN (xs ++ w :: (ys ++ (!w) :: zs))) =ᵇ true := by
  apply Bool.eq.of_eq
  cases w <;> simp
theorem bool_or_taut2 : (Bool.orN (xs ++ (!w) :: (ys ++ w :: zs))) =ᵇ true := by
  apply Bool.eq.of_eq
  cases w <;> simp

theorem bool_or_de_morgan :
    (!Bool.orN (x :: y :: zs)) =ᵇ (Bool.andN [!x, !Bool.orN (y :: zs)]) :=
  Bool.eq.of_eq (Bool.not_or x _)
theorem bool_implies_de_morgan : (!x.imp y) =ᵇ (Bool.andN [x, !y]) :=
  Bool.eq.of_eq <| match x, y with
    | true, true | true, false | false, true | false, false => rfl
theorem bool_and_de_morgan :
    (!Bool.andN (x :: y :: zs)) =ᵇ (Bool.orN [!x, !Bool.andN (y :: zs)]) :=
  Bool.eq.of_eq (Bool.not_and x _)

theorem bool_or_and_distrib :
    Bool.eq (Bool.orN (Bool.andN (y₁ :: y₂ :: ys) :: z₁ :: zs))
      (Bool.andN [Bool.orN (y₁ :: z₁ :: zs), Bool.orN (Bool.andN (y₂ :: ys) :: z₁ :: zs)]) :=
  Bool.eq.of_eq (Bool.or_and_distrib_right y₁ _ _)

theorem bool_implies_or_distrib :
    Bool.eq ((Bool.orN (y₁ :: y₂ :: ys)).imp z)
      (Bool.andN [y₁.imp z, (Bool.orN (y₂ :: ys)).imp z]) :=
  Bool.eq.of_eq ((congrArg (· || z) (Bool.not_or y₁ _)).trans (Bool.or_and_distrib_right _ _ z))

theorem bool_xor_refl : (xor x x) =ᵇ false := Bool.eq.of_eq <| match x with
    | true | false => rfl
theorem bool_xor_nrefl : (xor x (!x)) =ᵇ true := Bool.eq.of_eq <| match x with
    | true | false => rfl
theorem bool_xor_false : (xor x false) =ᵇ x := Bool.eq.of_eq <| match x with
    | true | false => rfl
theorem bool_xor_true : (xor x true) =ᵇ (!x) := Bool.eq.of_eq <| match x with
    | true | false => rfl
theorem bool_xor_comm : (xor x y) =ᵇ (xor y x) :=
  Bool.eq.of_eq <| match x, y with
    | true, true | true, false | false, true | false, false => rfl
theorem bool_xor_elim : (xor x y) =ᵇ ((!x) =ᵇ y) :=
  Bool.eq.of_eq <| match x, y with
    | true, true | true, false | false, true | false, false => rfl
theorem bool_not_xor_elim : (!xor x y) =ᵇ (x =ᵇ y) :=
  Bool.eq.of_eq <| match x, y with
    | true, true | true, false | false, true | false, false => rfl

theorem bool_not_eq_elim1 : (!(x =ᵇ y)) =ᵇ ((!x) =ᵇ y) :=
  Bool.eq.of_eq <| match x, y with
    | true, true | true, false | false, true | false, false => rfl
theorem bool_not_eq_elim2 : (!(x =ᵇ y)) =ᵇ (x =ᵇ !y) :=
  Bool.eq.of_eq <| match x, y with
    | true, true | true, false | false, true | false, false => rfl

theorem ite_neg_branch (h : x =ᵇ (!y)) : (bif c then x else y) =ᵇ (c =ᵇ x) :=
  Bool.eq.of_eq <| Eq.mpr (congrArg (fun x => (bif c then x else y) = (c =ᵇ x)) (Bool.eq.to_eq h)) <|
    match c, y with
    | true, true | true, false | false, true | false, false => rfl

theorem ite_then_true : (bif c then true else x) =ᵇ (c || x) := Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_else_false : (bif c then x else false) =ᵇ (c && x) :=
  Bool.eq.of_eq <| match c, x with
    | true, true | true, false | false, true | false, false => rfl
theorem ite_then_false : (bif c then false else x) =ᵇ (!c && x) := Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_else_true : (bif c then x else true) =ᵇ (!c || x) :=
  Bool.eq.of_eq <| match c, x with
    | true, true | true, false | false, true | false, false => rfl

theorem ite_then_lookahead_self : (bif c then c else x) =ᵇ (bif c then true else x) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_else_lookahead_self : (bif c then x else c) =ᵇ (bif c then x else false) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_then_lookahead_not_self : (bif c then !c else x) =ᵇ (bif c then false else x) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_else_lookahead_not_self : (bif c then x else !c) =ᵇ (bif c then x else true) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl

theorem ite_expand : (bif c then x else y) =ᵇ ((!c || x) && (c || y)) :=
  Bool.eq.of_eq <| match c, x with
    | true, true | true, false | false, _ => rfl

theorem bool_not_ite_elim : (!(bif c then x else y)) =ᵇ (bif c then !x else !y) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl

end

-- https://github.com/cvc5/cvc5/blob/main/src/theory/builtin/rewrites

section

variable {α : Sort u} [DecidableEq α] {c : Bool}

theorem ite_true_cond {x y : α} : (bif true then x else y) =ᵇ x := Bool.eq.of_eq <| rfl
theorem ite_false_cond {x y : α} : (bif false then x else y) =ᵇ y := Bool.eq.of_eq <| rfl
theorem ite_not_cond {x y : α} : (bif !c then x else y) =ᵇ (bif c then y else x) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_eq_branch {x : α} : (bif c then x else x) =ᵇ x := Bool.eq.of_eq <| match c with
    | true | false => rfl

theorem ite_then_lookahead {x y z : α} : (bif c then bif c then x else y else z) =ᵇ (bif c then x else z) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_else_lookahead {x y z : α} : (bif c then x else bif c then y else z) =ᵇ (bif c then x else z) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_then_neg_lookahead {x y z : α} : (bif c then bif !c then x else y else z) =ᵇ (bif c then y else z) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl
theorem ite_else_neg_lookahead {x y z : α} : (bif c then x else bif !c then y else z) =ᵇ (bif c then x else y) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl

end

-- https://github.com/cvc5/cvc5/blob/main/src/theory/uf/rewrites

/-! The theorems about equalities decide them with the instance of a `DecidableEq α`, which proof
reconstruction instantiates with `Smt.Reconstruct.Bool.decEqInst α`. -/

section

variable {α : Sort u} [DecidableEq α]

theorem eq_refl {t : α} : (t =ᵇ t) =ᵇ true := Bool.eq.of_eq <| decide_eq_true rfl

theorem eq_symm {t s : α} : (t =ᵇ s) =ᵇ (s =ᵇ t) :=
  Bool.eq.of_eq <| decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

theorem eq_cond_deq {t s r : α} (h : (s =ᵇ r) =ᵇ false) :
    ((t =ᵇ s) =ᵇ (t =ᵇ r)) =ᵇ (!(t =ᵇ s) && !(t =ᵇ r)) :=
  have hsr : ¬s = r := of_decide_eq_false (Bool.eq.to_eq h)
  Bool.eq.of_eq <| match hts : t =ᵇ s, htr : t =ᵇ r with
    | true,  true  => absurd ((of_decide_eq_true hts).symm.trans (of_decide_eq_true htr)) hsr
    | true,  false | false, true | false, false => rfl

theorem eq_ite_lift {c : Bool} {t s r : α} :
    ((bif c then t else s) =ᵇ r) =ᵇ (bif c then t =ᵇ r else s =ᵇ r) :=
  Bool.eq.of_eq <| match c with
    | true | false => rfl

end

end Smt.Reconstruct.Bool
