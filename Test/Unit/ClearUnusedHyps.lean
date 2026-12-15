import Smt

-- Hints may mention hypotheses that are not hints, which are then kept.
example (x : Int) (h : x > 0) (f : ∀ y : Int, y > 0 → y ≥ 1) : x ≥ 1 := by
  smt [f x h]

example (x : Nat) (h : x > 0) (f : ∀ y : Nat, y > 0 → y ≥ 1) : x ≥ 1 := by
  smt [f x h]

-- Instances are kept.
example {α : Type} [Nonempty α] (f : α → Int) (h : ∀ a, f a > 0) : ∃ a, f a > 0 := by
  smt [h]

-- The other hypotheses are cleared, so the proof does not refer to them and the linter reports them
-- as unused. `hg` is cleared before `h`, which it depends on (`h` counts as used by the type of `hg`).
example (x : Int) (h : x > 0) (g : x > 0 → Prop) (hg : g h) (hx : x ≥ 1) : x ≥ 1 := by
  smt [hx]

example (x y : Int) (h : x < y) (h' : y < x) : y < x + 1 := by
  smt [h']
