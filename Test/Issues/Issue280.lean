import Smt

theorem inst_bool_quant (a b : Int) (f : Bool → Int)
    (h : ∀ x : Bool, (if x then a else b) = f x) :
    (if true then a else b) = f true := by
  smt [h]

section ClassicalIte

attribute [local instance] Classical.propDecidable

theorem inst_true (a b : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if x then a else b) = f x) :
    (if True then a else b) = f True := by
  smt [h]

theorem inst_false (a b : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if x then a else b) = f x) :
    (if False then a else b) = f False := by
  smt [h]

theorem inst_eq_true (a b c : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if c = x then a else b) = f x) :
    (if c = True then a else b) = f True := by
  smt [h]

theorem inst_eq_false (a b c : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if c = x then a else b) = f x) :
    (if c = False then a else b) = f False := by
  smt [h]

theorem inst_int (a b : Int) (f : Prop → Int)
    (h : ∀ x : Prop, (if x then a else b) = f x) :
    (if True then a else b) = f True := by
  smt [h]

theorem inst_uninterpreted {α : Type} [Nonempty α] (a b : α) (f : Prop → α)
    (h : ∀ x : Prop, (if x then a else b) = f x) :
    (if True then a else b) = f True := by
  smt [h]

theorem inst_compound_and (a b : Prop) (f : Prop → Prop → Prop)
    (h : ∀ x y : Prop, (if x ∧ y then a else b) = f x y) :
    (if True ∧ False then a else b) = f True False := by
  smt [h]

theorem inst_nested_branch (a b c : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if x then (if ¬x then a else b) else c) = f x) :
    (if True then (if ¬True then a else b) else c) = f True := by
  smt [h]

theorem inst_nested_cond (p q a b : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if (if x then p else q) then a else b) = f x) :
    (if (if True then p else q) then a else b) = f True := by
  smt [h]

theorem inst_int_pred (a b : Int) (f : Prop → Int) (n : Int)
    (h : ∀ x : Prop, (if x then a else b) = f x) :
    (if n ≤ 0 then a else b) = f (n ≤ 0) := by
  smt [h]

theorem inst_nested_forall (a b : Int) (f : Prop → Int → Int)
    (h : ∀ x : Prop, ∀ n : Int, (if x ∧ n = 0 then a else b) = f x n) :
    ∀ n : Int, (if True ∧ n = 0 then a else b) = f True n := by
  smt [h]

theorem inst_nested_exists (a b : Int) (f : Prop → Int → Int)
    (h : ∀ x : Prop, ∃ n : Int, (if x ∧ n = 0 then a else b) = f x n) :
    ∃ n : Int, (if True ∧ n = 0 then a else b) = f True n := by
  smt [h]

theorem inst_implies (a b : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, (if x then a else b) → f x)
    (ha : a) :
    f True := by
  smt [h, ha]

theorem inst_var_elim_or (a b : Prop) (f : Prop → Prop)
    (h : ∀ x : Prop, x ≠ True ∨ (if x then a else b) = f x) :
    a = f True := by
  smt [h]

theorem inst_both_true_false (a b : Int) (f : Prop → Int)
    (h : ∀ x : Prop, (if x then a else b) = f x) :
    f True + f False = a + b := by
  smt [h]

end ClassicalIte
