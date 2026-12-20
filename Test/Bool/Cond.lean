import Smt

theorem bif_true_eq_true (b : Bool) (h : b = true) :
    (bif b then true else false) = true := by
  smt [h]

theorem if_true_eq_true (b : Bool) (h : b = true) :
    (if b then true else false) = true := by
  smt [h]

theorem bif_bool_vars_true (b x y : Bool) (h : b = true) :
    (bif b then x else y) = x := by
  smt [h]

theorem bif_bool_vars_false (b x y : Bool) (h : b = false) :
    (bif b then x else y) = y := by
  smt [h]

theorem bif_bool_vars_eq_true (b x y : Bool) (h1 : b = true) (h2 : x = true) :
    (bif b then x else y) = true := by
  smt [h1, h2]

theorem if_bool_vars_eq_true (b x y : Bool) (h1 : b = true) (h2 : x = true) :
    (if b then x else y) = true := by
  smt [h1, h2]

theorem bif_ne_true (b : Bool) (h : b = false) :
    (bif b then true else false) ≠ true := by
  smt [h]

theorem bif_ne_false (b : Bool) (h : b = true) :
    (bif b then true else false) ≠ false := by
  smt [h]

theorem bif_hyp_ne_true (b : Bool) (h : (bif b then true else false) ≠ true) :
    b = false := by
  smt [h]

theorem if_hyp_ne_true (b : Bool) (h : (if b then true else false) ≠ true) :
    b = false := by
  smt [h]

theorem bif_nested_branches (b c : Bool) (h : b = true) :
    (bif b then (bif c then true else false) else false) = c := by
  smt [h]

theorem bif_nested_cond_int (a b c : Bool) (x y : Int) (ha : a = true) (hb : b = true) :
    (bif (bif a then b else c) then x else y) = x := by
  smt [ha, hb]

theorem bif_fn_arg (f : Bool → Int) (b : Bool) (h : b = true) :
    f (bif b then true else false) = f true := by
  smt [h]

theorem bif_eq_if (b x y : Bool) :
    (bif b then x else y) = (if b then x else y) := by
  smt

theorem forall_bif_id :
    ∀ b : Bool, (bif b then true else false) = b := by
  smt
