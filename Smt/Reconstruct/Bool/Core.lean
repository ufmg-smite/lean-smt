/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Prop.Core

@[expose] public section

/-!
# Booleans as the target of proof reconstruction

SMT-LIB's `Bool` sort is reconstructed as Lean's `Bool`, and a proof of an SMT formula `φ` is a
proof of `⟦φ⟧ = true`. SMT-LIB's operators are reconstructed as Lean's computable Boolean functions,
so that closed formulas evaluate unless they involve reals, quantifiers, or undecidable atoms:

| SMT-LIB                     | Lean                            |
|-----------------------------|---------------------------------|
| `true`, `false`             | `true`, `false`                 |
| `not`, `and`, `or`, `xor`   | `!`, `&&`, `\|\|`, `^^`         |
| `=>`                        | `Bool.imp`                      |
| `=`, `distinct`             | `Bool.eq a b`, `Bool.ne a b`    |
| `<`, `<=`, `>`, `>=`        | `x.blt y`, `x.ble y`, `x.bgt y`, `x.bge y` |
| `ite`                       | `bif c then x else y`           |
| `forall`, `exists`          | `Bool.forall`, `Bool.exists`    |
| other atoms                 | `decide p`                      |

`Bool.eq a b` and `Bool.ne a b` use the `DecidableEq` instance of SMT-LIB's builtin sorts, a
classical one for functions, and otherwise a synthesized or classical one. The comparisons are
`Int.blt` and friends on integers, rationals, reals, and strings, and `BitVec.ult` and friends on
bit-vectors. `decide p` uses a synthesized instance of `Decidable p`, or a classical one.

The theorems of proof reconstruction are stated over these Boolean formulas: a proof of a formula
`b` is a proof of `b = true`. In particular, a proof of an equality `(= t s)`, e.g., of a rewrite,
is a proof of `Bool.eq t s = true`, which the theorems write `t =ᵇ s`.
-/

universe u v

/-- `true` iff `p x` holds for all `x`: SMT-LIB's `forall` over one variable.
`(forall ((x T) (y U)) F)` is `Bool.forall fun x => Bool.forall fun y => F`. -/
noncomputable def Bool.forall {α : Sort u} (p : α → Bool) : Bool :=
  @decide (∀ x, p x = true) (Classical.propDecidable _)

/-- `true` iff `p x` holds for some `x`: SMT-LIB's `exists` over one variable. -/
noncomputable def Bool.exists {α : Sort u} (p : α → Bool) : Bool :=
  @decide (∃ x, p x = true) (Classical.propDecidable _)

section

variable {α : Sort u} {f : α → Bool}

@[simp] theorem Bool.forall_eq_true : (Bool.forall f = true) = ∀ x, f x = true :=
  @decide_eq_true_eq _ (Classical.propDecidable _)
@[simp] theorem Bool.exists_eq_true : (Bool.exists f = true) = ∃ x, f x = true :=
  @decide_eq_true_eq _ (Classical.propDecidable _)
@[simp] theorem Bool.forall_eq_false : (Bool.forall f = false) = ¬∀ x, f x = true :=
  propext (@decide_eq_false_iff_not _ (Classical.propDecidable _))
@[simp] theorem Bool.exists_eq_false : (Bool.exists f = false) = ¬∃ x, f x = true :=
  propext (@decide_eq_false_iff_not _ (Classical.propDecidable _))

end

namespace Bool

/-- Boolean implication, the reconstruction of SMT-LIB's `=>`. -/
def imp (a b : Bool) : Bool := !a || b

/-- `true` iff `a = b`: the reconstruction of SMT-LIB's `(= a b)`. A proof of `(= a b)` is a proof
of `Bool.eq a b`, i.e., of `Bool.eq a b = true`. The theorems of proof reconstruction about
equalities are stated with it (see `Bool.eq.trans` and friends), so that proofs of equalities need
no conversions. It is reducible, so that `simp` sees `decide (a = b)` through it. -/
abbrev eq {α : Sort u} [DecidableEq α] (a b : α) : Bool := decide (a = b)

/-- `true` iff `a ≠ b`: the reconstruction of SMT-LIB's `(distinct a b)`. It is `!Bool.eq a b`, the
reconstruction of `(not (= a b))`, by definition, but keeps disequalities `a ≠ b` apart, so that
they are translated to `distinct`. -/
def ne {α : Sort u} [DecidableEq α] (a b : α) : Bool := !eq a b

/-- n-ary conjunction. Like cvc5's n-ary `and`, it has no trailing `true`: `andN [a] = a` and
`andN [a, b, c] = a && (b && c)`. -/
def andN : List Bool → Bool
  | []      => true
  | b :: [] => b
  | b :: bs => b && andN bs

/-- n-ary disjunction. Like cvc5's n-ary `or`, it has no trailing `false`: `orN [a] = a` and
`orN [a, b, c] = a || (b || c)`. -/
def orN : List Bool → Bool
  | []      => false
  | b :: [] => b
  | b :: bs => b || orN bs

/-- `impliesN [b₁, …, bₙ] q` is `b₁ = true → ⋯ → bₙ = true → q`. -/
def impliesN : List Bool → Prop → Prop
  | [],      q => q
  | b :: bs, q => b = true → impliesN bs q

@[simp] theorem imp_eq_true {a b : Bool} : (a.imp b = true) = (a = true → b = true) := by
  cases a <;> cases b <;> simp [imp]

/-- Congruence of `b.imp q`, where `q` may use `b = true`. -/
theorem imp_congr_ctx {b b' q q' : Bool} (hb : b = b') (h : b' = true → q = q') :
    b.imp q = b'.imp q' :=
  match b, b', hb, h with
  | _, true, rfl, h => congrArg (imp true) (h rfl)
  | _, false, rfl, _ => rfl

/-- `(a && b) ⇒ c` from `a = true ∧ b = true → c = true`. -/
theorem imp_and_of {a b c : Bool} (h : a = true ∧ b = true → c = true) : ((a && b).imp c) = true :=
  Eq.mpr imp_eq_true fun hab => h (Eq.mp (Bool.and_eq_true a b) hab)

/-- `(decide p && decide q) ⇒ decide r` from `p ∧ q → r`. -/
theorem decide_imp_and_of {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p ∧ q → r) : ((decide p && decide q).imp (decide r)) = true :=
  imp_and_of fun ⟨hp, hq⟩ =>
    _root_.decide_eq_true (h ⟨_root_.of_decide_eq_true hp, _root_.of_decide_eq_true hq⟩)

theorem not_decide_eq_true_iff {p : Prop} [Decidable p] : ((!decide p) = true) ↔ ¬p :=
  (Bool.not_eq_true' _).to_iff.trans decide_eq_false_iff_not

@[simp] theorem andN_cons_append : andN (b :: bs) = (b && andN bs) := by
  cases bs <;> simp [andN]

@[simp] theorem andN_append : andN (bs₁ ++ bs₂) = (andN bs₁ && andN bs₂) := by
  induction bs₁ with
  | nil => simp [andN]
  | cons b bs₁ ih => simp [ih, Bool.and_assoc]

@[simp] theorem orN_cons_append : orN (b :: bs) = (b || orN bs) := by
  cases bs <;> simp [orN]

@[simp] theorem orN_append : orN (bs₁ ++ bs₂) = (orN bs₁ || orN bs₂) := by
  induction bs₁ with
  | nil => simp [orN]
  | cons b bs₁ ih => simp [ih, Bool.or_assoc]

theorem andN_eq_true {bs : List Bool} : (andN bs = true) = ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [andN]
  | cons b bs ih => simp [ih]

theorem orN_eq_true {bs : List Bool} : (orN bs = true) = ∃ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [orN]
  | cons b bs ih => simp [ih]

end Bool

namespace Smt

/-- `a =ᵇ b` is `Bool.eq a b`, the reconstruction of SMT-LIB's `(= a b)`. As a proposition, it is
`Bool.eq a b = true`, the type of the proofs of `(= a b)`. -/
scoped notation:50 a:51 " =ᵇ " b:51 => Bool.eq a b

end Smt

namespace Bool.eq

variable {α : Sort u} {β : Sort v} [DecidableEq α] [DecidableEq β] {a b c : α}

theorem of_eq (h : a = b) : Bool.eq a b := _root_.decide_eq_true h

theorem to_eq (h : Bool.eq a b) : a = b := _root_.of_decide_eq_true h

theorem refl (a : α) : Bool.eq a a := of_eq rfl

theorem symm (h : Bool.eq a b) : Bool.eq b a := of_eq (to_eq h).symm

theorem trans (h₁ : Bool.eq a b) (h₂ : Bool.eq b c) : Bool.eq a c :=
  of_eq ((to_eq h₁).trans (to_eq h₂))

theorem of_iff {a b : Bool} (h : a = true ↔ b = true) : Bool.eq a b :=
  of_eq (Bool.eq_iff_iff.mpr h)

theorem congrArg (f : α → β) (h : Bool.eq a b) : Bool.eq (f a) (f b) :=
  of_eq (_root_.congrArg f (to_eq h))

theorem congr [DecidableEq (α → β)] {f g : α → β} (hf : Bool.eq f g) (h : Bool.eq a b) :
    Bool.eq (f a) (g b) :=
  of_eq (_root_.congr (to_eq hf) (to_eq h))

/-- Congruence of other atoms `decide (p a)`, the applications of Lean predicates `p`, e.g., of
constants `p : α → Prop`. Predicates are compared like other functions. -/
theorem decide_congr [DecidableEq (α → Prop)] {p q : α → Prop} {hp : Decidable (p a)}
    {hq : Decidable (q b)} (hpq : Bool.eq p q) (h : Bool.eq a b) :
    Bool.eq (@decide (p a) hp) (@decide (q b) hq) :=
  of_eq (_root_.decide_eq_decide.mpr (to_eq hpq ▸ to_eq h ▸ Iff.rfl))

/-! Equalities of decided propositions, from their equivalence. -/

theorem of_decide_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    Bool.eq (decide p) (decide q) :=
  of_eq (_root_.decide_eq_decide.mpr h)

theorem of_decide_iff_not {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬q) :
    Bool.eq (decide p) (!decide q) :=
  of_eq ((_root_.decide_eq_decide.mpr h).trans _root_.decide_not)

theorem of_not_decide_iff {p q : Prop} [Decidable p] [Decidable q] (h : ¬p ↔ q) :
    Bool.eq (!decide p) (decide q) :=
  of_eq (_root_.decide_not.symm.trans (_root_.decide_eq_decide.mpr h))

theorem of_decide_iff_and {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p ↔ q ∧ r) : Bool.eq (decide p) (decide q && decide r) :=
  of_eq ((_root_.decide_eq_decide.mpr h).trans (Bool.decide_and _ _))

theorem of_decide_iff_or {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p ↔ q ∨ r) : Bool.eq (decide p) (decide q || decide r) :=
  of_eq ((_root_.decide_eq_decide.mpr h).trans (Bool.decide_or _ _))

theorem of_decide_iff_or_and {p q r s t : Prop} [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] [Decidable t] (h : p ↔ q ∧ r ∨ s ∧ t) :
    Bool.eq (decide p) (decide q && decide r || decide s && decide t) :=
  of_eq ((_root_.decide_eq_decide.mpr h).trans ((Bool.decide_or _ _).trans
    (_root_.congr (_root_.congrArg _ (Bool.decide_and _ _)) (Bool.decide_and _ _))))

end Bool.eq

namespace Smt.Reconstruct.Bool

/-! ### Boolean formulas as propositions -/

theorem not_eq_true_eq_not {b : Bool} : ((!b) = true) = ¬(b = true) := by
  cases b <;> simp

theorem decide_bool_eq_eq {a b : Bool} {h : Decidable (a = b)} :
    (@decide (a = b) h = true) = ((a = true) = (b = true)) := by
  cases a <;> cases b <;> simp

end Smt.Reconstruct.Bool
