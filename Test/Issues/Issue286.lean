import Smt

set_option linter.unusedVariables false

namespace Issue286

def q : Prop := True
def p : Prop := False
def f : Int → Int := fun x => x + 1
def k : Int := 0

-- Bound variable must not capture global constant `Issue286.q`.
example : (∃ q : Prop, ¬ Issue286.q) ∨ True := by
  fail_if_success (left; smt +trust)
  right
  trivial

theorem bound_shadows_const (hq : Issue286.q) : ∃ q : Prop, q ∧ Issue286.q := by
  smt [hq]

theorem nested_bound_shadows_const (hq : Issue286.q) :
    ∃ q : Prop, (∃ q : Prop, q ∧ Issue286.q) ∧ q := by
  smt [hq]

-- Free variable must not collide with global constant `Issue286.p`.
example (p : Prop) (h : p) : Issue286.p ∨ True := by
  fail_if_success (left; smt +trust [h])
  right
  trivial

theorem fvar_shadows_const (p : Prop) (h₁ : p) (h₂ : p → Issue286.p) : Issue286.p := by
  smt [h₁, h₂]

theorem fvar_fn_shadows_const (f : Int → Int) (h : f 0 = Issue286.f 0) : Issue286.f 0 = f 0 := by
  smt [h]

-- Bound variable must not capture a renamed free variable.
example (p : Prop) (h : p) (hp : Issue286.p) : (∃ p_1 : Prop, ¬ p ∧ Issue286.p) ∨ True := by
  fail_if_success (left; smt +trust [h, hp])
  right
  trivial

theorem bound_shadows_renamed_fvar (p : Prop) (h : p) (hp : Issue286.p) :
    ∃ p_1 : Prop, p_1 ∧ p ∧ Issue286.p := by
  smt [h, hp]

-- Universal binder must not capture global constant `Issue286.k`.
example : (∀ k : Int, k = Issue286.k) ∨ True := by
  fail_if_success (left; smt +trust)
  right
  trivial

theorem forall_shadows_const : ∀ k : Int, k = Issue286.k → Issue286.k = k := by
  smt

end Issue286

-- Top-level (root namespace) constant names also collide directly with short binder/fvar names.
def issue286Q : Prop := True
def issue286P : Prop := False

example : (∃ issue286Q : Prop, ¬ _root_.issue286Q) ∨ True := by
  fail_if_success (left; smt +trust)
  right
  trivial

theorem root_bound_shadows_const (hq : _root_.issue286Q) :
    ∃ issue286Q : Prop, issue286Q ∧ _root_.issue286Q := by
  smt [hq]

example (issue286P : Prop) (h : issue286P) : _root_.issue286P ∨ True := by
  fail_if_success (left; smt +trust [h])
  right
  trivial

theorem root_fvar_shadows_const (issue286P : Prop) (h₁ : issue286P)
    (h₂ : issue286P → _root_.issue286P) : _root_.issue286P := by
  smt [h₁, h₂]

example (issue286P : Prop) (h : issue286P) (hp : _root_.issue286P) :
    (∃ issue286P_1 : Prop, ¬ issue286P ∧ _root_.issue286P) ∨ True := by
  fail_if_success (left; smt +trust [h, hp])
  right
  trivial

theorem root_bound_shadows_renamed_fvar (issue286P : Prop) (h : issue286P) (hp : _root_.issue286P) :
    ∃ issue286P_1 : Prop, issue286P_1 ∧ issue286P ∧ _root_.issue286P := by
  smt [h, hp]
