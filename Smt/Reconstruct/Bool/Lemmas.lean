/-
Copyright (c) 2021-2024 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.Bool.Core
public import Smt.Reconstruct.Prop.Core

@[expose] public section

namespace Smt.Reconstruct.Bool

universe u

/-! ### Proof rules of propositional logic over `Bool`

The proof of an SMT formula `φ` is a proof of `⟦φ⟧ = true`. The n-ary formulas below match cvc5's
n-ary terms definitionally, e.g., `Bool.andN [a, b, c]` is `a && (b && c)`. -/

theorem orN_eq_true_iff_mem {bs : List Bool} : Bool.orN bs = true ↔ true ∈ bs := by
  simp [Bool.orN_eq_true]

theorem andN_eq_true_iff {bs : List Bool} : Bool.andN bs = true ↔ ∀ b ∈ bs, b = true := by
  simp [Bool.andN_eq_true]

theorem orN_eq_false_iff {bs : List Bool} : Bool.orN bs = false ↔ ∀ b ∈ bs, b = false := by
  induction bs with
  | nil => simp [Bool.orN]
  | cons b bs ih => simp [ih]

theorem andN_eq_false_iff_mem {bs : List Bool} : Bool.andN bs = false ↔ false ∈ bs := by
  induction bs with
  | nil => simp [Bool.andN]
  | cons b bs ih => cases b <;> simp [ih]

theorem eq_resolve {p q : Bool} (hp : p) (hpq : p =ᵇ q) : q :=
  (Bool.eq.to_eq hpq) ▸ hp

theorem eq_resolve' {p q : Bool} (hp : p) (hpq : p = q) : q := hpq ▸ hp

theorem modus_ponens {p q : Bool} (hp : p) (hpq : p.imp q) : q :=
  Eq.mp Bool.imp_eq_true hpq hp

theorem not_not_elim {p : Bool} (h : !!p) : p := by simpa using h

theorem contradiction {p : Bool} (hp : p) (hnp : !p) : false :=
  Eq.mp (congrArg (fun b => (!b) = true) hp) hnp

theorem and_intro {p q : Bool} (hp : p) (hq : q) : p && q := by
  simp [hp, hq]

theorem and_elim {ps : List Bool} (hps : Bool.andN ps) (i : Nat) (hi : i < ps.length) :
    ps[i] :=
  andN_eq_true_iff.mp hps _ (List.getElem_mem hi)

theorem not_or_elim {ps : List Bool} (hps : !Bool.orN ps) (i : Nat) (hi : i < ps.length) :
    !ps[i] :=
  Eq.mpr (Bool.not_eq_true' _)
    (orN_eq_false_iff.mp (Eq.mp (Bool.not_eq_true' _) hps) _ (List.getElem_mem hi))

theorem implies_elim {p q : Bool} (h : p.imp q) : !p || q := h

theorem not_implies_elim1 {p q : Bool} (h : !p.imp q) : p := by
  cases p <;> cases q <;> simp_all [Bool.imp]

theorem not_implies_elim2 {p q : Bool} (h : !p.imp q) : !q := by
  cases p <;> cases q <;> simp_all [Bool.imp]

theorem equiv_elim1 {p q : Bool} (h : p =ᵇ q) : !p || q :=
  Eq.mpr (congrArg (fun x => (!p || x) = true) (Bool.eq.to_eq h).symm) (Bool.not_or_self p)

theorem equiv_elim2 {p q : Bool} (h : p =ᵇ q) : p || !q :=
  Eq.mpr (congrArg (fun x => (p || !x) = true) (Bool.eq.to_eq h).symm) (Bool.or_not_self p)

theorem not_equiv_elim1 {p q : Bool} (h : !(p =ᵇ q)) :
    p || q := by
  cases p <;> cases q <;> simp_all

theorem not_equiv_elim2 {p q : Bool} (h : !(p =ᵇ q)) :
    !p || !q := by
  cases p <;> cases q <;> simp_all

theorem xor_elim1 {p q : Bool} (h : xor p q) : p || q :=
  match p, q, h with
  | true, _, _ | false, true, _ => rfl

theorem xor_elim2 {p q : Bool} (h : xor p q) : !p || !q :=
  match p, q, h with
  | true, false, _ | false, true, _ => rfl

theorem not_xor_elim1 {p q : Bool} (h : !xor p q) : p || !q :=
  match p, q, h with
  | true, true, _ | false, false, _ => rfl

theorem not_xor_elim2 {p q : Bool} (h : !xor p q) : !p || q :=
  match p, q, h with
  | true, true, _ | false, false, _ => rfl

theorem not_and {ps : List Bool} (h : !Bool.andN ps) : Bool.orN (ps.map not) := by
  have h' : Bool.andN ps = false := by simpa using h
  rw [andN_eq_false_iff_mem] at h'
  rw [orN_eq_true_iff_mem, List.mem_map]
  exact ⟨false, h', rfl⟩

theorem cnf_and_pos (ps : List Bool) (i : Nat) : !Bool.andN ps || ps.getD i true := by
  cases h : Bool.andN ps
  · rfl
  · simp only [Bool.not_true, Bool.false_or, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge i ps.length with hi | hi
    · rw [List.getElem?_eq_getElem hi]
      exact andN_eq_true_iff.mp h _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none hi]; rfl

theorem cnf_and_neg (ps : List Bool) : Bool.orN (Bool.andN ps :: ps.map not) := by
  rw [orN_eq_true_iff_mem]
  cases h : Bool.andN ps
  · rw [andN_eq_false_iff_mem] at h
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨false, h, rfl⟩)
  · exact List.mem_cons_self

theorem cnf_or_pos (ps : List Bool) : Bool.orN ((!Bool.orN ps) :: ps) := by
  rw [orN_eq_true_iff_mem]
  cases h : Bool.orN ps
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (orN_eq_true_iff_mem.mp h)

theorem cnf_or_neg (ps : List Bool) (i : Nat) : Bool.orN ps || !ps.getD i false := by
  cases h : Bool.orN ps
  · simp only [Bool.false_or, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge i ps.length with hi | hi
    · rw [List.getElem?_eq_getElem hi]
      simp [orN_eq_false_iff.mp h _ (List.getElem_mem hi)]
    · rw [List.getElem?_eq_none hi]; rfl
  · rfl

theorem cnf_implies_pos (p q : Bool) : !p.imp q || (!p || q) := by
  cases p <;> cases q <;> rfl
theorem cnf_implies_neg1 (p q : Bool) : p.imp q || p := by
  cases p <;> cases q <;> rfl
theorem cnf_implies_neg2 (p q : Bool) : p.imp q || !q := by
  cases p <;> cases q <;> rfl

theorem cnf_equiv_pos1 (p q : Bool) : !(p =ᵇ q) || (!p || q) := by
  cases p <;> cases q <;> rfl
theorem cnf_equiv_pos2 (p q : Bool) : !(p =ᵇ q) || (p || !q) := by
  cases p <;> cases q <;> rfl
theorem cnf_equiv_neg1 (p q : Bool) : (p =ᵇ q) || (p || q) := by
  cases p <;> cases q <;> rfl
theorem cnf_equiv_neg2 (p q : Bool) : (p =ᵇ q) || (!p || !q) := by
  cases p <;> cases q <;> rfl

theorem cnf_xor_pos1 (p q : Bool) : !xor p q || (p || q) :=
  match p, q with | true, true | true, false | false, true | false, false => rfl
theorem cnf_xor_pos2 (p q : Bool) : !xor p q || (!p || !q) :=
  match p, q with | true, true | true, false | false, true | false, false => rfl
theorem cnf_xor_neg1 (p q : Bool) : xor p q || (!p || q) :=
  match p, q with | true, true | true, false | false, true | false, false => rfl
theorem cnf_xor_neg2 (p q : Bool) : xor p q || (p || !q) :=
  match p, q with | true, true | true, false | false, true | false, false => rfl

theorem true_intro {p : Bool} (h : p) : p =ᵇ true := Bool.eq.of_eq h
theorem true_elim {p : Bool} (h : p =ᵇ true) : p := (Bool.eq.to_eq h)
theorem false_intro {p : Bool} (h : !p) : p =ᵇ false :=
  Bool.eq.of_eq (Eq.mp (Bool.not_eq_true' p) h)
theorem false_elim {p : Bool} (h : p =ᵇ false) : !p :=
  Eq.mpr (Bool.not_eq_true' p) (Bool.eq.to_eq h)

theorem orN_append_left {ps qs : List Bool} (hps : Bool.orN ps) :
    Bool.orN (ps ++ qs) := by
  simp [hps]

theorem orN_resolution {ps qs : List Bool} {i j : Nat} (hps : Bool.orN ps)
    (hqs : Bool.orN qs) (hi : i < ps.length) (hj : j < qs.length) (hij : ps[i] = !qs[j]) :
    Bool.orN (ps.eraseIdx i ++ qs.eraseIdx j) := by
  rw [orN_eq_true_iff_mem, List.mem_append]
  rw [orN_eq_true_iff_mem, List.mem_iff_getElem] at hps hqs
  cases h : ps[i]
  · obtain ⟨k, hk, hpk⟩ := hps
    refine .inl (List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, fun hki => ?_, hpk⟩)
    subst hki; simp_all
  · obtain ⟨k, hk, hqk⟩ := hqs
    refine .inr (List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, fun hkj => ?_, hqk⟩)
    subst hkj; simp_all

/-! ### Scopes and the final contradiction -/

theorem scopes {ps : List Bool} {q : Bool} (h : Bool.impliesN ps (q = true)) :
    (Bool.andN ps).imp q := by
  induction ps with
  | nil => simpa [Bool.impliesN, Bool.andN] using h
  | cons p ps ih =>
    simp only [Bool.impliesN] at h
    simp only [Bool.andN_cons_append, Bool.imp_eq_true, Bool.and_eq_true, and_imp]
    intro hp hps
    simpa [hps] using ih (h hp)

theorem scopes_false {ps : List Bool} (h : Bool.impliesN ps (false = true)) :
    !Bool.andN ps := by
  simpa [Bool.imp] using scopes h

theorem implies_false_of_not_and {ps : List Bool} (h : !Bool.andN ps) :
    Bool.impliesN ps False := by
  induction ps with
  | nil => simp [Bool.andN] at h
  | cons p ps ih =>
    intro hp
    cases ps with
    | nil => simp_all [Bool.andN]
    | cons q qs => exact ih (by simpa [hp] using h)

/-! ### `ite` over `Bool` conditions, reconstructed as `bif` -/

theorem ite_eq {α : Sort u} [DecidableEq α] (c : Bool) (x y : α) :
    (bif c then (bif c then x else y) =ᵇ x else (bif c then x else y) =ᵇ y) = true := by
  cases c <;> simp

theorem ite_elim1 {c p q : Bool} (h : (bif c then p else q) = true) : !c || p := by
  cases c <;> simp_all
theorem ite_elim2 {c p q : Bool} (h : (bif c then p else q) = true) : c || q := by
  cases c <;> simp_all
theorem not_ite_elim1 {c p q : Bool} (h : !(bif c then p else q)) : !c || !p := by
  cases c <;> simp_all
theorem not_ite_elim2 {c p q : Bool} (h : !(bif c then p else q)) : c || !q := by
  cases c <;> simp_all

theorem cnf_ite_pos1 (c p q : Bool) : !(bif c then p else q) || (!c || p) := by
  cases c <;> cases p <;> cases q <;> rfl
theorem cnf_ite_pos2 (c p q : Bool) : !(bif c then p else q) || (c || q) := by
  cases c <;> cases p <;> cases q <;> rfl
theorem cnf_ite_pos3 (c p q : Bool) : !(bif c then p else q) || (p || q) := by
  cases c <;> cases p <;> cases q <;> rfl
theorem cnf_ite_neg1 (c p q : Bool) : (bif c then p else q) || (!c || !p) := by
  cases c <;> cases p <;> cases q <;> rfl
theorem cnf_ite_neg2 (c p q : Bool) : (bif c then p else q) || (c || !q) := by
  cases c <;> cases p <;> cases q <;> rfl
theorem cnf_ite_neg3 (c p q : Bool) : (bif c then p else q) || (!p || !q) := by
  cases c <;> cases p <;> cases q <;> rfl

/-! ### Equality -/

theorem not_decide_eq_symm {α : Sort u} [DecidableEq α] {a b : α} (h : !(a =ᵇ b)) :
    !(b =ᵇ a) := by
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h ⊢
  exact Ne.symm h

theorem decide_eq_false_of_ne {α : Sort u} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (a =ᵇ b) =ᵇ false :=
  Bool.eq.of_eq (_root_.decide_eq_false h)

theorem not_decide_eq_of_ne {α : Sort u} [DecidableEq α] {a b : α} (h : a ≠ b) :
    !(a =ᵇ b) := by
  simp [h]

end Smt.Reconstruct.Bool
