/-
Copyright (c) 2021-2023 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Gomes Mascarenhas
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Prop.Core

@[expose] public section

namespace Smt.Reconstruct.Quant

/-! ### Quantifiers over Boolean formulas -/

theorem forall_elim {α : Sort u} {p : α → Bool} (h : Bool.forall p) (x : α) : p x :=
  (Bool.forall_eq_true ▸ h) x

theorem forall_intro {α : Sort u} {p : α → Bool} (h : ∀ x, p x) : Bool.forall p :=
  Bool.forall_eq_true ▸ h

theorem forall_congr_bool {α : Sort u} {p q : α → Bool} (h : ∀ x, (p x) =ᵇ (q x)) :
    (Bool.forall p) =ᵇ (Bool.forall q) :=
  Bool.eq.of_eq (congrArg Bool.forall (funext fun x => (Bool.eq.to_eq (h x))))

theorem exists_congr_bool {α : Sort u} {p q : α → Bool} (h : ∀ x, (p x) =ᵇ (q x)) :
    (Bool.exists p) =ᵇ (Bool.exists q) :=
  Bool.eq.of_eq (congrArg Bool.exists (funext fun x => (Bool.eq.to_eq (h x))))

theorem bool_eq_of_imp {a b : Bool} (h₁ : a → b) (h₂ : b → a) :
    a =ᵇ b :=
  Bool.eq.of_eq (Bool.eq_iff_iff.mpr ⟨h₁, h₂⟩)

theorem exists_eq_not_forall {α : Sort u} {p q : α → Bool} (h : ∀ x, (p x) =ᵇ (!q x)) :
    (Bool.exists p) =ᵇ (!Bool.forall q) := by
  apply Bool.eq.of_eq
  apply Bool.eq_iff_iff.mpr
  simp [Bool.exists_eq_true, Bool.forall_eq_false, fun x => (Bool.eq.to_eq (h x))]

theorem forall_const_bool (α : Sort u) [Nonempty α] {b c : Bool} (h : b =ᵇ c) :
    (Bool.forall (fun _ : α => b)) =ᵇ c :=
  Bool.eq.of_eq <|
    (Bool.eq_iff_iff.mpr ((Eq.to_iff Bool.forall_eq_true).trans (forall_const α))).trans
      (Bool.eq.to_eq h)

/-- A list in any universe: `List (α → Bool)` needs `α : Type u`, but the variables of quantifiers
may be in `Sort u`. Mainly for `miniscope_andN`. -/
inductive PList (α : Sort u) where
  | nil : PList α
  | cons (head : α) (tail : PList α) : PList α

def PList.map {α : Sort u} {β : Sort v} (f : α → β) : PList α → PList β
  | .nil      => .nil
  | .cons h t => .cons (f h) (map f t)

def PList.toList {α : Type u} : PList α → List α
  | .nil      => []
  | .cons h t => h :: toList t

theorem miniscope_and {α : Sort u} {p q : α → Bool} :
    Bool.forall (fun x => p x && q x) = (Bool.forall p && Bool.forall q) :=
  Bool.eq_iff_iff.mpr ⟨fun h =>
      have h := Eq.mp Bool.forall_eq_true h
      Eq.mpr (Bool.and_eq_true _ _)
        ⟨Eq.mpr Bool.forall_eq_true fun x => (Eq.mp (Bool.and_eq_true _ _) (h x)).1,
         Eq.mpr Bool.forall_eq_true fun x => (Eq.mp (Bool.and_eq_true _ _) (h x)).2⟩,
    fun h =>
      have h := Eq.mp (Bool.and_eq_true _ _) h
      Eq.mpr Bool.forall_eq_true fun x => Eq.mpr (Bool.and_eq_true _ _)
        ⟨Eq.mp Bool.forall_eq_true h.1 x, Eq.mp Bool.forall_eq_true h.2 x⟩⟩

theorem miniscope_andN {α : Sort u} {ps : PList (α → Bool)} :
    Bool.eq (Bool.forall (fun x => Bool.andN (ps.map (· x)).toList))
      (Bool.andN (ps.map Bool.forall).toList) :=
  match ps with
  | .nil                  => Bool.eq.of_eq (Eq.mpr Bool.forall_eq_true fun _ => rfl)
  | .cons _ .nil          => Bool.eq.refl _
  | .cons p (.cons p₂ ps) => Bool.eq.of_eq <|
    miniscope_and.trans
      (congrArg (Bool.forall p && ·) (Bool.eq.to_eq (@miniscope_andN α (.cons p₂ ps))))

theorem miniscope_or_left {α : Sort u} {p : α → Bool} {b : Bool} :
    Bool.forall (fun x => p x || b) = (Bool.forall p || b) :=
  match b with
  | true  => (congrArg Bool.forall (funext fun x => Bool.or_true (p x))).trans
      ((Eq.mpr Bool.forall_eq_true fun _ => rfl).trans (Bool.or_true _).symm)
  | false => (congrArg Bool.forall (funext fun x => Bool.or_false (p x))).trans
      (Bool.or_false _).symm

theorem miniscope_or_right {α : Sort u} {b : Bool} {q : α → Bool} :
    Bool.forall (fun x => b || q x) = (b || Bool.forall q) :=
  (congrArg Bool.forall (funext fun x => Bool.or_comm b (q x))).trans
    (miniscope_or_left.trans (Bool.or_comm _ b))

theorem miniscope_orN {α : Sort u} {ps : List Bool} {q : α → Bool} {rs : List Bool} :
    Bool.eq (Bool.forall (fun x => Bool.orN (ps ++ q x :: rs)))
      (Bool.orN (ps ++ Bool.forall q :: rs)) :=
  match ps with
  | [] => match rs with
    | []     => Bool.eq.refl _
    | _ :: _ => Bool.eq.of_eq miniscope_or_left
  | [p] => Bool.eq.of_eq <|
    miniscope_or_right.trans (congrArg (p || ·) (Bool.eq.to_eq (@miniscope_orN α [] q rs)))
  | p₁ :: p₂ :: ps => Bool.eq.of_eq <|
    miniscope_or_right.trans (congrArg (p₁ || ·) (Bool.eq.to_eq (@miniscope_orN α (p₂ :: ps) q rs)))

theorem forall_skolem {α : Sort u} [h : Nonempty α] {p : α → Bool} (hp : !Bool.forall p) :
    !p (@Classical.epsilon α h (fun x => ¬p x)) := by
  have hp : ¬∀ x, p x = true := fun h' => by simp [Eq.mpr Bool.forall_eq_true h'] at hp
  have hx : ∃ x, ¬p x = true := Classical.not_forall.mp hp
  simpa using Classical.epsilon_spec hx

theorem var_elim_eq_bool {α : Sort u} [DecidableEq α] {t : α} :
    (Bool.forall (fun x => !(x =ᵇ t))) =ᵇ false :=
  Bool.eq.of_eq <| Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (Eq.mp (congrArg (fun z => (!z) = true) (Bool.eq.refl t)) (forall_elim h t))

theorem var_elim_eq_or_bool {α : Sort u} [DecidableEq α] {t : α} {b : α → Bool} :
    (Bool.forall (fun x => !(x =ᵇ t) || b x)) =ᵇ (b t) :=
  Bool.eq.of_iff ⟨fun h => Eq.mp (congrArg (fun z => (!z || b t) = true) (Bool.eq.refl t))
      (forall_elim h t),
    fun hbt => forall_intro fun x => if hx : x = t then
        Eq.mpr (congrArg (fun y => (!(y =ᵇ t) || b y) = true) hx)
          (Eq.mpr (congrArg (fun z => (!z || b t) = true) (Bool.eq.refl t)) hbt)
      else Eq.mpr (congrArg (fun z => (!z || b x) = true) (decide_eq_false hx)) rfl⟩

end Smt.Reconstruct.Quant
