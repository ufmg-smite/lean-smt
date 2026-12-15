/-
Copyright (c) 2021-2026 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

@[expose] public section

namespace String

/-! Boolean comparisons, the reconstructions of SMT-LIB's `str.<` and `str.<=` on strings. SMT-LIB
has no `str.>` and `str.>=`, so `String.bgt` and `String.bge` swap the arguments of `String.blt` and
`String.ble`. -/

/-- Boolean `<` on strings. -/
def blt (a b : String) : Bool := decide (a < b)

/-- Boolean `≤` on strings. -/
def ble (a b : String) : Bool := decide (a ≤ b)

/-- Boolean `>` on strings. -/
def bgt (a b : String) : Bool := b.blt a

/-- Boolean `≥` on strings. -/
def bge (a b : String) : Bool := b.ble a

end String
