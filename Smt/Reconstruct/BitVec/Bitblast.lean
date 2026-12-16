/-
Copyright (c) 2021-2024 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

module

public import Smt.Reconstruct.BitVec.Core

@[expose] public section

/-!
# Lemmas for cvc5's bit-blasting steps

cvc5 bit-blasts a bit-vector `x` of width `n` into the bit-vector `(bbT x₀ … xₙ₋₁)` of its bits,
from the least significant one, where each bit `xᵢ` is a Boolean formula. A step `BV_BITBLAST_STEP`
bit-blasts a term `t = f(x, …)` whose arguments are already bit-blasted: it proves
`f(⟦x⟧, …) = ⟦t⟧`, where `⟦t⟧` is computed from the bits of `⟦x⟧, …` by the circuit for `f` (see
cvc5's `src/theory/bv/bitblast/bitblast_strategies_template.h`).

These steps are proved by definitional unfolding instead of rewriting. A vector `xs : Vector Bool n`
holds the bits of a bit-vector from the least significant one, and `(bbT x₀ … xₙ₋₁)` is
reconstructed as `toBitVec ⟨⟨[x₀, …, xₙ₋₁]⟩, rfl⟩`. Each circuit is a function on vectors that
builds the same formulas as cvc5, and a theorem states its correctness, e.g.,
`toBitVec xs + toBitVec ys = toBitVec (add xs ys)`. A step is an instance of such a theorem, and the
kernel checks that it proves the step by comparing the vector `add xs ys` with the vector of the
bits of `⟦t⟧`. The circuits recurse structurally on the lists of bits of the vectors, which the
kernel unfolds lazily, and each bit of the result is unfolded once. The circuits avoid looking up
bits by position, which takes time linear in the position.
-/

open scoped Smt

namespace Smt.Reconstruct.BitVec.Bitblast

/-! ### Lists of bits

The circuits work on the lists of bits of vectors, from the least significant bit. -/

/-- Bit `i` of the bits `bs`, or `false` if `bs.length ≤ i`. -/
def bit : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => bit bs i

/-- The bits `[f 0, …, f (n - 1)]`. -/
def ofFn (n : Nat) (f : Nat → Bool) : List Bool :=
  (List.range n).map f

theorem length_ofFn : (ofFn n f).length = n := by
  rw [ofFn, List.length_map, List.length_range]

/-- The value of the bits `bs`. -/
def val : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

/-! ### Vectors of bits -/

/-- Bit `i` of `xs`, or `false` if `n ≤ i`. -/
def getLsb (xs : Vector Bool n) (i : Nat) : Bool :=
  bit xs.toList i

/-- The bit-vector `cons xs[n - 1] (… (cons xs[0] nil))` with the bits `xs`. -/
def toBitVec (xs : Vector Bool n) : BitVec n :=
  go n
where
  go : (i : Nat) → BitVec i
    | 0 => .nil
    | i + 1 => .cons (getLsb xs i) (go i)

/-- The bits `x.getLsbD 0, …, x.getLsbD (n - 1)` that cvc5 introduces for a variable `x`. -/
def ofBitVec (x : BitVec n) : Vector Bool n :=
  ⟨⟨ofFn n x.getLsbD⟩, length_ofFn⟩

/-- The bits of the literal `BitVec.ofNat n v`. -/
def ofNat (n v : Nat) : Vector Bool n :=
  ⟨⟨ofFn n v.testBit⟩, length_ofFn⟩

/-- The vector `#v[b]`. -/
def single (b : Bool) : Vector Bool 1 :=
  ⟨⟨[b]⟩, rfl⟩

/-! ### Circuits

The circuits mirror those of cvc5, including the order of the arguments of each connective. -/

/-- `bvnot`. -/
def not (xs : Vector Bool n) : Vector Bool n :=
  ⟨⟨xs.toList.map (!·)⟩, by simp⟩

/-- `bvand`. -/
def and (xs ys : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (· && ·) xs.toList ys.toList⟩, by simp⟩

/-- `bvor`. -/
def or (xs ys : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (· || ·) xs.toList ys.toList⟩, by simp⟩

/-- `bvxor`. -/
def xor (xs ys : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (· ^^ ·) xs.toList ys.toList⟩, by simp⟩

/-- `(a₀ =ᵇ b₀) && (… && (aₙ₋₁ =ᵇ bₙ₋₁))` for the bits `as` and `bs`. -/
def eqAux : List Bool → List Bool → Bool
  | a :: as, b :: bs =>
    match as with
    | [] => a =ᵇ b
    | _ :: _ => (a =ᵇ b) && eqAux as bs
  | _, _ => true

/-- `=`. -/
def eq (xs ys : Vector Bool n) : Bool :=
  eqAux xs.toList ys.toList

/-- cvc5's `uLessThanBB` for the bits `as` and `bs`, given the comparison `r` of the bits below. -/
def ultAux : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, r => ultAux as bs (((a =ᵇ b) && r) || (!a && b))
  | _, _, r => r

/-- `bvult` (cvc5's `uLessThanBB`). -/
def ult (xs ys : Vector Bool n) : Bool :=
  match xs.toList, ys.toList with
  | a :: as, b :: bs => ultAux as bs (!a && b)
  | _, _ => false

/-- cvc5's `sLessThanBB` for the bits `as` and `bs`, given the unsigned comparison `r` of the bits
below. -/
def sltAux : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, r =>
    match as with
    | [] => ((a =ᵇ b) && r) || (a && !b)
    | _ :: _ => sltAux as bs (((a =ᵇ b) && r) || (!a && b))
  | _, _, r => r

/-- `bvslt` (cvc5's `sLessThanBB`). -/
def slt (xs ys : Vector Bool n) : Bool :=
  match xs.toList, ys.toList with
  | [a], [b] => a && !b
  | a :: as, b :: bs => sltAux as bs (!a && b)
  | _, _ => false

/-- A ripple-carry adder (cvc5's `rippleCarryAdder`): the sum of the bits `as`, `bs`, and the carry
`c`, and the carry out. -/
def adc : List Bool → List Bool → Bool → List Bool × Bool
  | a :: as, b :: bs, c =>
    let r := adc as bs ((a && b) || ((a ^^ b) && c))
    (((a ^^ b) ^^ c) :: r.1, r.2)
  | _, _, c => ([], c)

theorem length_adc : ∀ {as bs : List Bool} (c : Bool), as.length = bs.length →
    (adc as bs c).1.length = as.length
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _, h => congrArg (· + 1) (length_adc _ (Nat.succ.inj h))

/-- `bvadd`. -/
def add (xs ys : Vector Bool n) : Vector Bool n :=
  ⟨⟨(adc xs.toList ys.toList false).1⟩, by
    simp only [List.size_toArray]
    rw [length_adc _ (by simp), Vector.length_toList]⟩

/-- `bvneg`. -/
def neg (xs : Vector Bool n) : Vector Bool n :=
  ⟨⟨(adc (xs.toList.map (!·)) (List.replicate n false) true).1⟩, by
    simp only [List.size_toArray]
    rw [length_adc _ (by simp), List.length_map, Vector.length_toList]⟩

/-- The stages `k, k + 1, …` of cvc5's shift-and-add multiplier (`shiftAddMultiplier`) with the
multiplier bits `bs`, for `m` bits from bit `k` on: `hi` holds the bits of the partial product from
bit `k` on, and `as` the lower bits of the multiplicand, which stage `k` adds to `hi` if `bs[k]`.
Returns the bits of the product from bit `k` on. -/
def mulAux (bs : List Bool) : Nat → Nat → List Bool → List Bool → List Bool
  | 0, _, _, _ => []
  | m + 1, k, hi, as =>
    let s := (adc hi (as.map (bit bs k && ·)) false).1
    s.headD false :: mulAux bs m (k + 1) s.tail as.dropLast

theorem length_mulAux (bs : List Bool) : ∀ (m k : Nat) (hi as : List Bool),
    (mulAux bs m k hi as).length = m
  | 0, _, _, _ => rfl
  | m + 1, _, _, _ => congrArg (· + 1) (length_mulAux bs m _ _ _)

/-- `bvmul`. -/
def mul (xs ys : Vector Bool n) : Vector Bool n :=
  match n, xs, ys with
  | 0, _, _ => ⟨⟨[]⟩, rfl⟩
  | m + 1, xs, ys =>
    let p := xs.toList.map (bit ys.toList 0 && ·)
    ⟨⟨p.headD false :: mulAux ys.toList m 1 p.tail xs.toList.dropLast⟩, by
      simp only [List.size_toArray, List.length_cons, length_mulAux]⟩

/-- `xs >>> 1`. -/
def shr1 : List Bool → List Bool
  | [] => []
  | _ :: bs => bs.concat false

/-- `xs <<< 1`. -/
def shl1 : List Bool → List Bool
  | [] => []
  | b :: bs => false :: (b :: bs).dropLast

/-- Replace the least significant bit with `b`. -/
def setLsb : List Bool → Bool → List Bool
  | [], _ => []
  | _ :: bs, b => b :: bs

theorem length_shr1 : ∀ bs : List Bool, (shr1 bs).length = bs.length
  | [] => rfl
  | _ :: _ => List.length_concat

theorem length_shl1 : ∀ bs : List Bool, (shl1 bs).length = bs.length
  | [] => rfl
  | _ :: _ => by rw [shl1, List.length_cons, List.length_dropLast, List.length_cons, Nat.add_sub_cancel]

theorem length_setLsb : ∀ (bs : List Bool) (b : Bool), (setLsb bs b).length = bs.length
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- cvc5's restoring division `uDivModRec` of the bits `as` by the bits `bs` of width `n`, with
recursion depth `d`: the quotient and the remainder if `bs ≠ 0` and `as < 2 ^ d`. cvc5 stops the
recursion as soon as the bits of the dividend are all `false`. -/
def divRem (n : Nat) (bs : List Bool) : Nat → List Bool → List Bool × List Bool
  | 0, _ => (List.replicate n false, List.replicate n false)
  | d + 1, as =>
    let r := divRem n bs d (shr1 as)
    let q := shl1 r.1
    let odd := bif bit as 0 =ᵇ true then true else false
    let rem := (adc (shl1 r.2) (List.replicate n false) odd).1
    let sub := adc rem (bs.map (!·)) true
    let q := setLsb q (bif !sub.2 then bit q 0 else true)
    let rem := List.zipWith (fun a b => bif !sub.2 then a else b) rem sub.1
    let lt := !(adc as (bs.map (!·)) true).2
    (q.map (fun a => bif lt then false else a), List.zipWith (fun a b => bif lt then a else b) as rem)

theorem length_divRem (n : Nat) (bs : List Bool) (hb : bs.length = n) : ∀ (d : Nat) (as : List Bool),
    as.length = n → (divRem n bs d as).1.length = n ∧ (divRem n bs d as).2.length = n
  | 0, _, _ => ⟨List.length_replicate, List.length_replicate⟩
  | d + 1, as, ha => by
    have ih := length_divRem n bs hb d (shr1 as) (by rw [length_shr1, ha])
    have hn : (bs.map (!·)).length = n := by rw [List.length_map, hb]
    have hrem : (adc (shl1 (divRem n bs d (shr1 as)).2) (List.replicate n false)
        (bif bit as 0 =ᵇ true then true else false)).1.length = n := by
      rw [length_adc _ (by rw [length_shl1, ih.2, List.length_replicate]), length_shl1, ih.2]
    refine ⟨?_, ?_⟩
    · simp only [divRem, List.length_map, length_setLsb, length_shl1, ih.1]
    · simp only [divRem, List.length_zipWith, hrem, length_adc _ (hrem.trans hn.symm), ha,
        Nat.min_self]

/-- `bvudiv`: `divRem` with the special case of division by zero. -/
def udiv (d : Nat) (xs ys : Vector Bool n) : Vector Bool n :=
  let z := eqAux ys.toList (List.replicate n false)
  ⟨⟨(divRem n ys.toList d xs.toList).1.map fun q => bif z then true else q⟩, by
    rw [List.size_toArray, List.length_map,
      (length_divRem n _ Vector.length_toList d _ Vector.length_toList).1]⟩

/-- `bvurem`: `divRem` with the special case of division by zero. -/
def urem (d : Nat) (xs ys : Vector Bool n) : Vector Bool n :=
  let z := eqAux ys.toList (List.replicate n false)
  ⟨⟨List.zipWith (fun a r => bif z then a else r) xs.toList (divRem n ys.toList d xs.toList).2⟩, by
    rw [List.size_toArray, List.length_zipWith, Vector.length_toList,
      (length_divRem n _ Vector.length_toList d _ Vector.length_toList).2, Nat.min_self]⟩

/-- Whether the bits `bs` from position `d` on are all `false`. -/
def highFalse : Nat → List Bool → Bool
  | _, [] => true
  | 0, b :: bs => !b && highFalse 0 bs
  | d + 1, _ :: bs => highFalse d bs

/-- The number `⌈log₂ n⌉` of stages of the barrel shifters, i.e., the least `s` with `n ≤ 2 ^ s`. -/
def clog2 (n : Nat) : Nat :=
  go n 0
where
  go : Nat → Nat → Nat
    | 0, s => s
    | fuel + 1, s => if n ≤ 2 ^ s then s else go fuel (s + 1)

/-- Stage `s` of the barrel shifter for `bvshl`: shift `xs` by `2 ^ s` if `b`. Bit `i` is
`bif b then xs[i - 2 ^ s] else xs[i]`, where `xs[i - 2 ^ s]` is `false` if `i < 2 ^ s`. -/
def shlStage (s : Nat) (b : Bool) (xs : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (fun x y => bif b then y else x) xs.toList
    (List.replicate (2 ^ s) false ++ xs.toList)⟩, by simp⟩

/-- The stages `s, s + 1, …` of the barrel shifter for `bvshl` by `ys`. -/
def shlAux (ys : Vector Bool n) : Nat → Nat → Vector Bool n → Vector Bool n
  | _, 0, xs => xs
  | s, fuel + 1, xs => shlAux ys (s + 1) fuel (shlStage s (getLsb ys s) xs)

/-- `bvshl`. -/
def shl (xs ys : Vector Bool n) : Vector Bool n :=
  let c := ult ys (ofNat n n)
  ⟨⟨(shlAux ys 0 (clog2 n) xs).toList.map fun x => bif c then x else false⟩, by simp⟩

/-- Stage `s` of the barrel shifter for `bvlshr`: shift `xs` by `2 ^ s` if `b`. Bit `i` is
`bif !b then xs[i] else xs[i + 2 ^ s]` if `i + 2 ^ s < n`, and `bif b then false else xs[i]`
otherwise. -/
def lshrStage (s : Nat) (b : Bool) (xs : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (fun x y => bif !b then x else y) (xs.toList.take (n - 2 ^ s))
      (xs.toList.drop (2 ^ s)) ++
    (xs.toList.drop (n - 2 ^ s)).map (fun x => bif b then false else x)⟩, by simp⟩

/-- The stages `s, s + 1, …` of the barrel shifter for `bvlshr` by `ys`. -/
def lshrAux (ys : Vector Bool n) : Nat → Nat → Vector Bool n → Vector Bool n
  | _, 0, xs => xs
  | s, fuel + 1, xs => lshrAux ys (s + 1) fuel (lshrStage s (getLsb ys s) xs)

/-- `bvlshr`. -/
def lshr (xs ys : Vector Bool n) : Vector Bool n :=
  let c := ult ys (ofNat n n)
  ⟨⟨(lshrAux ys 0 (clog2 n) xs).toList.map fun x => bif c then x else false⟩, by simp⟩

/-- Stage `s` of the barrel shifter for `bvashr` with sign bit `m`: shift `xs` by `2 ^ s` if `b`.
Bit `i` is `bif !b then xs[i] else xs[i + 2 ^ s]` if `i + 2 ^ s < n`, and `bif b then m else xs[i]`
otherwise. -/
def ashrStage (m : Bool) (s : Nat) (b : Bool) (xs : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (fun x y => bif !b then x else y) (xs.toList.take (n - 2 ^ s))
      (xs.toList.drop (2 ^ s)) ++
    (xs.toList.drop (n - 2 ^ s)).map (fun x => bif b then m else x)⟩, by simp⟩

/-- The stages `s, s + 1, …` of the barrel shifter for `bvashr` by `ys`, with sign bit `m`. -/
def ashrAux (m : Bool) (ys : Vector Bool n) : Nat → Nat → Vector Bool n → Vector Bool n
  | _, 0, xs => xs
  | s, fuel + 1, xs => ashrAux m ys (s + 1) fuel (ashrStage m s (getLsb ys s) xs)

/-- `bvashr`. -/
def ashr (xs ys : Vector Bool n) : Vector Bool n :=
  let m := getLsb xs (n - 1)
  let c := ult ys (ofNat n n)
  ⟨⟨(ashrAux m ys 0 (clog2 n) xs).toList.map fun x => bif c then x else m⟩, by simp⟩

/-- `concat`. -/
def append (xs : Vector Bool n) (ys : Vector Bool m) : Vector Bool (n + m) :=
  ⟨⟨ys.toList ++ xs.toList⟩, by simp [Nat.add_comm]⟩

/-- The first `k` bits of `bs`, padded with `false`. -/
def takeF : Nat → List Bool → List Bool
  | 0, _ => []
  | k + 1, [] => false :: takeF k []
  | k + 1, b :: bs => b :: takeF k bs

theorem length_takeF : ∀ (k : Nat) (bs : List Bool), (takeF k bs).length = k
  | 0, _ => rfl
  | k + 1, [] => congrArg (· + 1) (length_takeF k [])
  | k + 1, _ :: bs => congrArg (· + 1) (length_takeF k bs)

/-- `(_ extract hi lo)`. -/
def extract (hi lo : Nat) (xs : Vector Bool n) : Vector Bool (hi - lo + 1) :=
  ⟨⟨takeF (hi - lo + 1) (xs.toList.drop lo)⟩, length_takeF _ _⟩

/-- `(_ sign_extend k)`. -/
def signExtend (k : Nat) (xs : Vector Bool n) : Vector Bool (n + k) :=
  ⟨⟨xs.toList ++ List.replicate k (getLsb xs (n - 1))⟩, by simp⟩

/-- `bvite` with the condition `single c`. -/
def ite (c : Bool) (xs ys : Vector Bool n) : Vector Bool n :=
  ⟨⟨List.zipWith (fun t e => (!c || t) && (c || e)) xs.toList ys.toList⟩, by simp⟩

/-! ### Correctness of the circuits

Each circuit is proved correct for all bits: bitwise circuits by comparing the bits of both sides,
and arithmetic circuits by comparing the values of their bits. -/

/-! #### Bits and positions -/

theorem bit_eq_getElem : ∀ {bs : List Bool} {i : Nat} (h : i < bs.length), bit bs i = bs[i]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: bs, _ + 1, h => bit_eq_getElem (bs := bs) (Nat.lt_of_succ_lt_succ h)

theorem bit_of_le : ∀ {bs : List Bool} {i : Nat}, bs.length ≤ i → bit bs i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: bs, _ + 1, h => bit_of_le (bs := bs) (Nat.le_of_succ_le_succ h)

theorem bit_map (f : Bool → Bool) {bs : List Bool} (h : i < bs.length) :
    bit (bs.map f) i = f (bit bs i) := by
  rw [bit_eq_getElem (by rwa [List.length_map]), bit_eq_getElem h, List.getElem_map]

theorem bit_zipWith (f : Bool → Bool → Bool) {as bs : List Bool} (ha : i < as.length)
    (hb : i < bs.length) : bit (List.zipWith f as bs) i = f (bit as i) (bit bs i) := by
  rw [bit_eq_getElem (by rw [List.length_zipWith]; omega), bit_eq_getElem ha, bit_eq_getElem hb,
    List.getElem_zipWith]

theorem bit_ofFn (h : i < n) : bit (ofFn n f) i = f i := by
  unfold ofFn
  rw [bit_eq_getElem (by rwa [List.length_map, List.length_range]), List.getElem_map,
    List.getElem_range]

theorem bit_append : ∀ (as bs : List Bool) (i : Nat),
    bit (as ++ bs) i = if i < as.length then bit as i else bit bs (i - as.length)
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: as, bs, i + 1 => by
    rw [List.cons_append, bit, bit_append as bs i, List.length_cons, bit]
    by_cases h : i < as.length
    · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_succ_lt_succ h')), Nat.add_sub_add_right]

theorem bit_replicate {k i : Nat} (b : Bool) (h : i < k) : bit (List.replicate k b) i = b := by
  rw [bit_eq_getElem (by simpa using h), List.getElem_replicate]

theorem bit_take : ∀ (k : Nat) (bs : List Bool) {i : Nat}, i < k → bit (bs.take k) i = bit bs i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | k + 1, _ :: bs, _ + 1, h => bit_take k bs (Nat.lt_of_succ_lt_succ h)

theorem bit_drop : ∀ (k : Nat) (bs : List Bool) (i : Nat), bit (bs.drop k) i = bit bs (k + i)
  | 0, bs, i => by rw [List.drop_zero, Nat.zero_add]
  | _ + 1, [], _ => rfl
  | k + 1, _ :: bs, i => by
    rw [List.drop_succ_cons, bit_drop k bs i, show k + 1 + i = k + i + 1 by omega]
    rfl

theorem bit_takeF : ∀ {k i : Nat} (bs : List Bool), i < k → bit (takeF k bs) i = bit bs i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, [], _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | k + 1, _ + 1, [], h => bit_takeF (k := k) [] (Nat.lt_of_succ_lt_succ h)
  | k + 1, _ + 1, _ :: bs, h => bit_takeF (k := k) bs (Nat.lt_of_succ_lt_succ h)

theorem getLsb_of_le (xs : Vector Bool n) (h : n ≤ i) : getLsb xs i = false :=
  bit_of_le (by rwa [Vector.length_toList])

theorem getLsbD_toBitVec (xs : Vector Bool n) (i : Nat) :
    (toBitVec xs).getLsbD i = getLsb xs i := by
  have : ∀ k, (toBitVec.go xs k).getLsbD i = (decide (i < k) && getLsb xs i) := by
    intro k
    induction k with
    | zero => rw [toBitVec.go, BitVec.getLsbD_of_ge _ _ (Nat.zero_le i)]; simp
    | succ k ih =>
      rw [toBitVec.go, BitVec.getLsbD_cons, ih]
      by_cases h : i = k
      · subst h; simp
      · have : i < k ↔ i < k + 1 := by omega
        simp [h, this]
  rw [toBitVec, this]
  by_cases h : i < n
  · rw [decide_eq_true h, Bool.true_and]
  · rw [decide_eq_false h, Bool.false_and, getLsb_of_le xs (by omega)]

theorem toBitVec_eq_of_getLsb {xs ys : Vector Bool n} (h : ∀ i < n, getLsb xs i = getLsb ys i) :
    toBitVec xs = toBitVec ys :=
  BitVec.eq_of_getLsbD_eq fun i hi => by rw [getLsbD_toBitVec, getLsbD_toBitVec, h i hi]

theorem eq_toBitVec_of_getLsb {x : BitVec n} {xs : Vector Bool n}
    (h : ∀ i < n, x.getLsbD i = getLsb xs i) : x = toBitVec xs :=
  BitVec.eq_of_getLsbD_eq fun i hi => by rw [getLsbD_toBitVec, h i hi]

theorem toList_eq_of_toBitVec_eq {xs ys : Vector Bool n} (h : toBitVec xs = toBitVec ys) :
    xs.toList = ys.toList :=
  List.ext_getElem (by rw [Vector.length_toList, Vector.length_toList]) fun i h₁ h₂ => by
    rw [← bit_eq_getElem h₁, ← bit_eq_getElem h₂]
    have := congrArg (·.getLsbD i) h
    simp only [getLsbD_toBitVec] at this
    exact this

/-! #### Bitwise operations -/

theorem eq_ofBitVec (x : BitVec n) : x = toBitVec (ofBitVec x) :=
  eq_toBitVec_of_getLsb fun _ hi => (bit_ofFn hi).symm

theorem ofNat_eq (n v : Nat) : BitVec.ofNat n v = toBitVec (ofNat n v) :=
  eq_toBitVec_of_getLsb fun _ hi => by
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    exact (bit_ofFn hi).symm

theorem not_eq (xs : Vector Bool n) : ~~~toBitVec xs = toBitVec (not xs) :=
  eq_toBitVec_of_getLsb fun i hi => by
    rw [BitVec.getLsbD_not, getLsbD_toBitVec, decide_eq_true hi, Bool.true_and]
    exact (bit_map _ (by rwa [Vector.length_toList])).symm

theorem and_eq {x : BitVec n} {xs : Vector Bool n} (hx : x = toBitVec xs) (ys : Vector Bool n) :
    x &&& toBitVec ys = toBitVec (and xs ys) := by
  subst hx
  exact eq_toBitVec_of_getLsb fun i hi => by
    rw [BitVec.getLsbD_and, getLsbD_toBitVec, getLsbD_toBitVec]
    exact (bit_zipWith _ (by rwa [Vector.length_toList]) (by rwa [Vector.length_toList])).symm

theorem or_eq {x : BitVec n} {xs : Vector Bool n} (hx : x = toBitVec xs) (ys : Vector Bool n) :
    x ||| toBitVec ys = toBitVec (or xs ys) := by
  subst hx
  exact eq_toBitVec_of_getLsb fun i hi => by
    rw [BitVec.getLsbD_or, getLsbD_toBitVec, getLsbD_toBitVec]
    exact (bit_zipWith _ (by rwa [Vector.length_toList]) (by rwa [Vector.length_toList])).symm

theorem xor_eq {x : BitVec n} {xs : Vector Bool n} (hx : x = toBitVec xs) (ys : Vector Bool n) :
    x ^^^ toBitVec ys = toBitVec (xor xs ys) := by
  subst hx
  exact eq_toBitVec_of_getLsb fun i hi => by
    rw [BitVec.getLsbD_xor, getLsbD_toBitVec, getLsbD_toBitVec]
    exact (bit_zipWith _ (by rwa [Vector.length_toList]) (by rwa [Vector.length_toList])).symm

theorem append_eq {x : BitVec n} {xs : Vector Bool n} (hx : x = toBitVec xs) (ys : Vector Bool m) :
    x ++ toBitVec ys = toBitVec (append xs ys) := by
  subst hx
  exact eq_toBitVec_of_getLsb fun i _ => by
    rw [BitVec.getLsbD_append, getLsbD_toBitVec, getLsbD_toBitVec]
    show _ = bit (ys.toList ++ xs.toList) i
    rw [bit_append, Vector.length_toList]
    rfl

theorem extractLsb_eq (hi lo : Nat) (xs : Vector Bool n) :
    (toBitVec xs).extractLsb hi lo = toBitVec (extract hi lo xs) :=
  eq_toBitVec_of_getLsb fun i h => by
    rw [BitVec.getLsbD_extractLsb, decide_eq_true h, Bool.true_and, getLsbD_toBitVec]
    show _ = bit (takeF (hi - lo + 1) (xs.toList.drop lo)) i
    rw [bit_takeF _ h, bit_drop]
    rfl

theorem signExtend_eq (k : Nat) (xs : Vector Bool n) :
    (toBitVec xs).signExtend (n + k) = toBitVec (signExtend k xs) :=
  eq_toBitVec_of_getLsb fun i h => by
    rw [BitVec.getLsbD_signExtend, decide_eq_true h, Bool.true_and, BitVec.msb_eq_getLsbD_last,
      getLsbD_toBitVec, getLsbD_toBitVec]
    show _ = bit (xs.toList ++ List.replicate k (getLsb xs (n - 1))) i
    rw [bit_append, Vector.length_toList]
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left hi]
      rfl
    · rw [ite_eq_right hi, ite_eq_right hi, bit_replicate _ (by omega)]

theorem smtIte_eq (c : Bool) (xs ys : Vector Bool n) :
    BitVec.smtIte (toBitVec (single c)) (toBitVec xs) (toBitVec ys) = toBitVec (ite c xs ys) := by
  cases c
  · rw [BitVec.smtIte, ite_eq_right (by decide)]
    exact toBitVec_eq_of_getLsb fun i h => by
      show _ = bit (List.zipWith _ xs.toList ys.toList) i
      rw [bit_zipWith _ (by rwa [Vector.length_toList]) (by rwa [Vector.length_toList])]
      simp only [Bool.not_false, Bool.true_or, Bool.false_or, Bool.true_and]
      rfl
  · rw [BitVec.smtIte, ite_eq_left (by decide)]
    exact toBitVec_eq_of_getLsb fun i h => by
      show _ = bit (List.zipWith _ xs.toList ys.toList) i
      rw [bit_zipWith _ (by rwa [Vector.length_toList]) (by rwa [Vector.length_toList])]
      simp only [Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_true]
      rfl

/-! #### Comparisons -/

theorem eqAux_eq : ∀ {as bs : List Bool}, as.length = bs.length → eqAux as bs = decide (as = bs)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | [a], [b], _ => by simp [eqAux, Bool.eq]
  | [_], _ :: _ :: _, h => absurd h (by simp)
  | a :: a' :: as, b :: bs, h => by
    match bs, h with
    | b' :: bs, h =>
      rw [eqAux, eqAux_eq (as := a' :: as) (bs := b' :: bs) (Nat.succ.inj h)]
      simp only [Bool.eq, List.cons.injEq, Bool.decide_and]

theorem toBitVec_inj {xs ys : Vector Bool n} : toBitVec xs = toBitVec ys ↔ xs.toList = ys.toList :=
  ⟨toList_eq_of_toBitVec_eq, fun h => toBitVec_eq_of_getLsb fun i _ => by
    show bit xs.toList i = bit ys.toList i
    rw [h]⟩

theorem beq_eq (xs ys : Vector Bool n) : (toBitVec xs =ᵇ toBitVec ys) = eq xs ys := by
  rw [eq, eqAux_eq (by rw [Vector.length_toList, Vector.length_toList]), Bool.eq]
  exact decide_eq_decide.mpr toBitVec_inj

theorem smtComp_eq (xs ys : Vector Bool n) :
    (toBitVec xs).smtComp (toBitVec ys) = toBitVec (single (eq xs ys)) := by
  rw [BitVec.smtComp, ← beq_eq, Bool.eq]
  by_cases h : toBitVec xs = toBitVec ys
  · rw [ite_eq_left h, decide_eq_true h]
    decide
  · rw [ite_eq_right h, decide_eq_false h]
    decide

/-! #### Values -/

theorem testBit_val : ∀ (bs : List Bool) (i : Nat), (val bs).testBit i = bit bs i
  | [], i => Nat.zero_testBit i
  | b :: bs, 0 => by
    rw [val, Nat.testBit_zero]
    cases b <;> simp [bit] <;> omega
  | b :: bs, i + 1 => by
    rw [val, Nat.testBit_succ, show (b.toNat + 2 * val bs) / 2 = val bs by cases b <;> simp <;> omega]
    exact testBit_val bs i

theorem toNat_toBitVec (xs : Vector Bool n) : (toBitVec xs).toNat = val xs.toList :=
  Nat.eq_of_testBit_eq fun i => by
    rw [BitVec.testBit_toNat, getLsbD_toBitVec, testBit_val]
    rfl

theorem val_lt : ∀ bs : List Bool, val bs < 2 ^ bs.length
  | [] => Nat.one_pos
  | b :: bs => by
    have := val_lt bs
    rw [val, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem val_lt_of_length (xs : Vector Bool n) : val xs.toList < 2 ^ n := by
  have := val_lt xs.toList
  rwa [Vector.length_toList] at this

theorem toNat_bit (bs : List Bool) (i : Nat) : (bit bs i).toNat = val bs / 2 ^ i % 2 := by
  rw [← testBit_val, Nat.toNat_testBit]

theorem toNat_getLsb (xs : Vector Bool n) (i : Nat) :
    (getLsb xs i).toNat = (toBitVec xs).toNat / 2 ^ i % 2 := by
  rw [toNat_toBitVec]
  exact toNat_bit _ _

theorem val_replicate_false : ∀ n, val (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, val, val_replicate_false n]; rfl

theorem val_not : ∀ bs : List Bool, val (bs.map (!·)) = 2 ^ bs.length - 1 - val bs
  | [] => rfl
  | b :: bs => by
    have := val_lt bs
    rw [List.map_cons, val, val_not bs, val, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem val_map_and (b : Bool) : ∀ bs : List Bool, val (bs.map (b && ·)) = b.toNat * val bs
  | [] => by rw [List.map_nil, val, Nat.mul_zero]
  | a :: bs => by
    rw [List.map_cons, val, val_map_and b bs, val]
    cases a <;> cases b <;> simp

theorem val_append : ∀ (as bs : List Bool), val (as ++ bs) = val as + 2 ^ as.length * val bs
  | [], bs => by rw [List.nil_append, val, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | a :: as, bs => by
    rw [List.cons_append, val, val_append as bs, val, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ as.length), Nat.add_assoc]

theorem val_dropLast (bs : List Bool) : val bs.dropLast = val bs % 2 ^ (bs.length - 1) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    have h := val_append (b :: bs).dropLast [(b :: bs).getLast hne]
    rw [List.dropLast_concat_getLast hne] at h
    have hl : (b :: bs).dropLast.length = (b :: bs).length - 1 := List.length_dropLast
    have hlt := val_lt (b :: bs).dropLast
    rw [hl] at hlt
    rw [h, hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem val_cons_tail : ∀ {bs : List Bool}, bs ≠ [] →
    val bs = (bs.headD false).toNat + 2 * val bs.tail
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-! #### Comparisons by value -/

theorem ultAux_eq : ∀ {as bs : List Bool} (r : Bool), as.length = bs.length →
    ultAux as bs r = decide (val as < val bs ∨ (val as = val bs ∧ r = true))
  | [], [], r, _ => by cases r <;> simp [ultAux, val]
  | [], _ :: _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | a :: as, b :: bs, r, h => by
    rw [ultAux, ultAux_eq _ (Nat.succ.inj h), val, val]
    apply decide_eq_decide.mpr
    cases a <;> cases b <;> cases r <;> simp [Bool.eq] <;> omega

theorem ult_eq (xs ys : Vector Bool n) : (toBitVec xs).ult (toBitVec ys) = ult xs ys := by
  rw [BitVec.ult_eq_decide, toNat_toBitVec, toNat_toBitVec, ult]
  have h : xs.toList.length = ys.toList.length := by rw [Vector.length_toList, Vector.length_toList]
  generalize xs.toList = as, ys.toList = bs at h ⊢
  match as, bs, h with
  | [], [], _ => rfl
  | a :: as, b :: bs, h =>
    simp only
    rw [ultAux_eq _ (Nat.succ.inj h), val, val]
    apply decide_eq_decide.mpr
    cases a <;> cases b <;> simp <;> omega

theorem sltAux_eq : ∀ {as bs : List Bool} (r : Bool), as.length = bs.length → as ≠ [] →
    sltAux as bs r = ((bit as (as.length - 1) != bit bs (bs.length - 1)) ^^ ultAux as bs r)
  | [], _, _, _, h => absurd rfl h
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | [a], [b], r, _, _ => by
    cases a <;> cases b <;> cases r <;> rfl
  | [_], _ :: _ :: _, _, h, _ => absurd h (by simp)
  | a :: a' :: as, b :: bs, r, h, _ => by
    match bs, h with
    | b' :: bs, h =>
      rw [sltAux, sltAux_eq _ (Nat.succ.inj h) (List.cons_ne_nil _ _)]
      rfl

theorem slt_eq (xs ys : Vector Bool n) : (toBitVec xs).slt (toBitVec ys) = slt xs ys := by
  rw [BitVec.slt_eq_ult, ult_eq, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    getLsbD_toBitVec, getLsbD_toBitVec, slt, ult]
  unfold getLsb
  have hx := xs.length_toList
  have hy := ys.length_toList
  generalize xs.toList = as, ys.toList = bs at hx hy ⊢
  subst hx
  match as, bs, hy with
  | [], [], _ => rfl
  | [a], [b], _ => cases a <;> cases b <;> rfl
  | a :: a' :: as, b :: b' :: bs, h =>
    simp only
    rw [sltAux_eq _ (by simpa using h.symm) (List.cons_ne_nil _ _)]
    simp only [List.length_cons, Nat.add_sub_cancel, bit]
    rw [show bs.length = as.length by simpa using h]

/-! #### Arithmetic -/

theorem adc_spec : ∀ {as bs : List Bool} (c : Bool), as.length = bs.length →
    val (adc as bs c).1 + (adc as bs c).2.toNat * 2 ^ as.length = val as + val bs + c.toNat
  | [], [], c, _ => by simp [adc, val]
  | [], _ :: _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | a :: as, b :: bs, c, h => by
    have ih := adc_spec (as := as) (bs := bs) ((a && b) || ((a ^^ b) && c)) (Nat.succ.inj h)
    simp only [adc, val, List.length_cons, Nat.pow_succ]
    generalize adc as bs ((a && b) || ((a ^^ b) && c)) = r at ih ⊢
    obtain ⟨s, co⟩ := r
    cases a <;> cases b <;> cases c <;> cases co <;> simp at ih ⊢ <;> omega

theorem val_adc {as bs : List Bool} (c : Bool) (h : as.length = bs.length) :
    val (adc as bs c).1 = (val as + val bs + c.toNat) % 2 ^ as.length := by
  have hlt := val_lt (adc as bs c).1
  rw [length_adc c h] at hlt
  rw [← adc_spec c h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem carry_adc {as bs : List Bool} (c : Bool) (h : as.length = bs.length) :
    (adc as bs c).2 = decide (2 ^ as.length ≤ val as + val bs + c.toNat) := by
  have h₁ := adc_spec c h
  have h₂ := val_lt (adc as bs c).1
  rw [length_adc c h] at h₂
  generalize adc as bs c = r at h₁ h₂ ⊢
  obtain ⟨s, co⟩ := r
  cases co <;> simp at h₁ h₂ ⊢ <;> omega

theorem add_eq {x : BitVec n} {xs : Vector Bool n} (hx : x = toBitVec xs) (ys : Vector Bool n) :
    x + toBitVec ys = toBitVec (add xs ys) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_toBitVec, toNat_toBitVec, toNat_toBitVec]
  show _ = val (adc xs.toList ys.toList false).1
  rw [val_adc _ (by rw [Vector.length_toList, Vector.length_toList]), Vector.length_toList,
    Bool.toNat_false, Nat.add_zero]

theorem neg_eq (xs : Vector Bool n) : -toBitVec xs = toBitVec (neg xs) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, toNat_toBitVec, toNat_toBitVec]
  show _ = val (adc (xs.toList.map (!·)) (List.replicate n false) true).1
  rw [val_adc _ (by rw [List.length_map, Vector.length_toList, List.length_replicate]), val_not,
    val_replicate_false, List.length_map, Vector.length_toList, Bool.toNat_true]
  have := val_lt_of_length xs
  have := Nat.two_pow_pos n
  congr 1
  omega

/-- `2 * (a % p) + b = (2 * a + b) % (2 * p)` if `b < 2`. -/
theorem two_mul_mod_add {a p b : Nat} (hp : 0 < p) (hb : b < 2) :
    2 * (a % p) + b = (2 * a + b) % (2 * p) := by
  have h₁ := Nat.mod_lt a hp
  have h₂ : 2 * a + b = (2 * (a % p) + b) + 2 * p * (a / p) := by
    have := Nat.mod_add_div a p
    rw [Nat.mul_assoc]
    omega
  have h₃ : 2 * (a % p) + b < 2 * p := by omega
  rw [h₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₃]

/-- One stage of the shift-and-add multiplier: adding `2 * x * ⌊z / 2⌋` to the partial sum
`s = h + (z % 2) * x` computes `h + x * z`. -/
theorem mul_step {S H X Z P : Nat} (hP : 0 < P) (hS : S = (H + Z % 2 * X) % (2 * P)) :
    2 * ((S / 2 + X % P * (Z / 2)) % P) + S % 2 = (H + X * Z) % (2 * P) := by
  rw [two_mul_mod_add hP (Nat.mod_lt S (by decide))]
  have e₁ : 2 * (S / 2 + X % P * (Z / 2)) + S % 2 = S + 2 * (X % P * (Z / 2)) := by omega
  have e₂ : S + 2 * (X * (Z / 2)) = S + 2 * (X % P * (Z / 2)) + 2 * P * (X / P * (Z / 2)) := by
    have h := Nat.mod_add_div X P
    have : X * (Z / 2) = X % P * (Z / 2) + P * (X / P * (Z / 2)) := by
      conv => lhs; rw [← h]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [this, Nat.mul_assoc 2 P]
    omega
  have e₃ : H + X * Z = H + Z % 2 * X + 2 * (X * (Z / 2)) := by
    have h := Nat.mod_add_div Z 2
    conv => lhs; rw [← h]
    rw [Nat.mul_add, Nat.mul_comm X (Z % 2), Nat.mul_left_comm X 2]
    omega
  rw [e₁, ← Nat.add_mul_mod_self_left (S + 2 * (X % P * (Z / 2))) (2 * P) (X / P * (Z / 2)), ← e₂,
    hS, Nat.mod_add_mod, e₃]

theorem mulAux_spec (bs : List Bool) : ∀ (m k : Nat) (hi as : List Bool), hi.length = m →
    as.length = m →
    val (mulAux bs m k hi as) = (val hi + val as * (val bs / 2 ^ k)) % 2 ^ m
  | 0, k, hi, as, _, _ => by rw [mulAux, val, Nat.pow_zero, Nat.mod_one]
  | m + 1, k, hi, as, hh, ha => by
    have hl : hi.length = (as.map (bit bs k && ·)).length := by rw [List.length_map, hh, ha]
    have hs : (adc hi (as.map (bit bs k && ·)) false).1.length = m + 1 := by
      rw [length_adc _ hl, hh]
    have hS := val_adc false hl
    rw [val_map_and, toNat_bit, Bool.toNat_false, Nat.add_zero, hh] at hS
    simp only [mulAux]
    generalize (adc hi (as.map (bit bs k && ·)) false).1 = s at hs hS ⊢
    have hne : s ≠ [] := by intro h; rw [h] at hs; cases hs
    rw [val, mulAux_spec bs m (k + 1) s.tail as.dropLast (by rw [List.length_tail, hs]; rfl)
      (by rw [List.length_dropLast, ha]; rfl), val_dropLast, ha, Nat.add_sub_cancel]
    have hst : val s.tail = val s / 2 := by rw [val_cons_tail hne]; cases s.headD false <;> simp <;> omega
    have hsh : (s.headD false).toNat = val s % 2 := by
      rw [val_cons_tail hne]; cases s.headD false <;> simp <;> omega
    rw [hst, hsh, Nat.pow_succ 2 k, ← Nat.div_div_eq_div_mul, Nat.pow_succ 2 m,
      Nat.mul_comm (2 ^ m) 2, Nat.add_comm (val s % 2)]
    exact mul_step (Nat.two_pow_pos m) (by rw [hS, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2])

theorem mul_eq {x : BitVec n} {xs : Vector Bool n} (hx : x = toBitVec xs) (ys : Vector Bool n) :
    x * toBitVec ys = toBitVec (mul xs ys) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_toBitVec, toNat_toBitVec, toNat_toBitVec]
  match n, xs, ys with
  | 0, _, _ => rw [Nat.mod_one]; rfl
  | m + 1, xs, ys =>
    show _ = val ((xs.toList.map (bit ys.toList 0 && ·)).headD false ::
      mulAux ys.toList m 1 (xs.toList.map (bit ys.toList 0 && ·)).tail xs.toList.dropLast)
    have hx := xs.length_toList
    have hX := val_lt_of_length xs
    generalize xs.toList = as at hx hX ⊢
    generalize ys.toList = bs
    have hp : (as.map (bit bs 0 && ·)).length = m + 1 := by rw [List.length_map, hx]
    have hne : as.map (bit bs 0 && ·) ≠ [] := by intro h; rw [h] at hp; cases hp
    have hP := val_map_and (bit bs 0) as
    rw [toNat_bit, Nat.pow_zero, Nat.div_one] at hP
    generalize as.map (bit bs 0 && ·) = p at hp hne hP ⊢
    rw [val, mulAux_spec bs m 1 p.tail as.dropLast (by rw [List.length_tail, hp]; rfl)
      (by rw [List.length_dropLast, hx]; rfl), val_dropLast, hx, Nat.add_sub_cancel, Nat.pow_one]
    have hpt : val p.tail = val p / 2 := by rw [val_cons_tail hne]; cases p.headD false <;> simp <;> omega
    have hph : (p.headD false).toNat = val p % 2 := by
      rw [val_cons_tail hne]; cases p.headD false <;> simp <;> omega
    rw [hpt, hph, Nat.add_comm (val p % 2)]
    have h := mul_step (S := val p) (H := 0) (X := val as) (Z := val bs) (Nat.two_pow_pos m) (by
      have h₁ : val bs % 2 * val as ≤ 1 * val as := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2] at hX
      rw [hP, Nat.zero_add, Nat.mod_eq_of_lt (a := val bs % 2 * val as) (by omega)])
    rw [Nat.zero_add] at h
    rw [h, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]

/-! #### Division -/

theorem val_shr1 : ∀ bs : List Bool, val (shr1 bs) = val bs / 2
  | [] => rfl
  | b :: bs => by
    rw [shr1, List.concat_eq_append, val_append, val, val, val, Nat.mul_zero, Nat.add_zero]
    cases b <;> simp <;> omega

theorem val_shl1 : ∀ bs : List Bool, val (shl1 bs) = 2 * val bs % 2 ^ bs.length
  | [] => rfl
  | b :: bs => by
    rw [shl1, val, val_dropLast, List.length_cons, Nat.add_sub_cancel, Bool.toNat_false,
      Nat.zero_add, Nat.pow_succ, Nat.mul_comm (2 ^ bs.length) 2]
    have := two_mul_mod_add (a := val (b :: bs)) (b := 0) (Nat.two_pow_pos bs.length) (by decide)
    rw [Nat.add_zero, Nat.add_zero] at this
    exact this

theorem val_setLsb : ∀ (bs : List Bool) (b : Bool), bs ≠ [] →
    val (setLsb bs b) = 2 * (val bs / 2) + b.toNat
  | [], _, h => absurd rfl h
  | a :: bs, b, _ => by
    rw [setLsb, val, val]
    cases a <;> cases b <;> simp <;> omega

theorem val_zipWith_cond (c : Bool) : ∀ {as bs : List Bool}, as.length = bs.length →
    val (List.zipWith (fun a b => bif c then a else b) as bs) = if c = true then val as else val bs
  | [], [], _ => by cases c <;> rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | a :: as, b :: bs, h => by
    rw [List.zipWith_cons_cons, val, val_zipWith_cond c (Nat.succ.inj h), val, val]
    cases c <;> rfl

theorem val_map_cond_false (c : Bool) : ∀ bs : List Bool,
    val (bs.map fun a => bif c then false else a) = if c = true then 0 else val bs
  | [] => by cases c <;> rfl
  | a :: bs => by
    rw [List.map_cons, val, val_map_cond_false c bs, val]
    cases c <;> simp

theorem cond_eq_true (b : Bool) : (bif b =ᵇ true then true else false) = b := by
  cases b <;> rfl

theorem not_carry_sub {as bs : List Bool} (h : as.length = bs.length) :
    (!(adc as (bs.map (!·)) true).2) = decide (val as < val bs) := by
  rw [carry_adc _ (by rw [List.length_map, h]), val_not, Bool.toNat_true, ← h]
  have := val_lt as
  have := val_lt bs
  rw [← h] at this
  by_cases h' : val as < val bs
  · rw [decide_eq_true h', decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_false h', decide_eq_true (by omega)]
    rfl

theorem highFalse_spec : ∀ (d : Nat) (bs : List Bool), highFalse d bs = true → val bs < 2 ^ d
  | d, [], _ => Nat.two_pow_pos d
  | 0, b :: bs, h => by
    rw [highFalse, Bool.and_eq_true, Bool.not_eq_true'] at h
    have := highFalse_spec 0 bs h.2
    rw [Nat.pow_zero] at this ⊢
    rw [val, h.1]
    simp
    omega
  | d + 1, b :: bs, h => by
    rw [highFalse] at h
    have := highFalse_spec d bs h
    rw [val, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem divRem_spec (n : Nat) (bs : List Bool) (hb : bs.length = n) (hy : 0 < val bs) :
    ∀ (d : Nat) (as : List Bool), as.length = n → val as < 2 ^ d →
      val (divRem n bs d as).1 = val as / val bs ∧ val (divRem n bs d as).2 = val as % val bs
  | 0, as, _, h => by
    have : val as = 0 := by rw [Nat.pow_zero] at h; omega
    rw [divRem, val_replicate_false, this, Nat.zero_div, Nat.zero_mod]
    exact ⟨rfl, rfl⟩
  | d + 1, as, ha, h => by
    have hs : (shr1 as).length = n := by rw [length_shr1, ha]
    have hl := length_divRem n bs hb d (shr1 as) hs
    obtain ⟨hq, hr⟩ := divRem_spec n bs hb hy d (shr1 as) hs (by
      rw [val_shr1]; rw [Nat.pow_succ] at h; omega)
    rw [val_shr1] at hq hr
    simp only [divRem]
    generalize divRem n bs d (shr1 as) = r at hq hr hl
    obtain ⟨q', r'⟩ := r
    simp only at hq hr hl ⊢
    obtain ⟨hql, hrl⟩ := hl
    have hn : (bs.map (!·)).length = n := by rw [List.length_map, hb]
    rw [cond_eq_true]
    have hrem₀ : (adc (shl1 r') (List.replicate n false) (bit as 0)).1.length = n := by
      rw [length_adc _ (by rw [length_shl1, hrl, List.length_replicate]), length_shl1, hrl]
    rw [val_map_cond_false, val_zipWith_cond _ (by rw [ha, List.length_zipWith, hrem₀,
      length_adc _ (hrem₀.trans hn.symm), hrem₀, Nat.min_self]), not_carry_sub (ha.trans hb.symm),
      val_zipWith_cond _ (by rw [length_adc _ (hrem₀.trans hn.symm), hrem₀])]
    cases n with
    | zero =>
      have := val_lt bs
      rw [hb, Nat.pow_zero] at this
      omega
    | succ m =>
    have hq₀ : shl1 q' ≠ [] := by
      intro h'
      have := length_shl1 q'
      rw [h', hql] at this
      cases this
    rw [val_setLsb _ _ hq₀]
    have hA := val_lt as
    have hY := val_lt bs
    rw [ha] at hA
    rw [hb] at hY
    have hdm : val bs * val q' + val r' = val as / 2 := by
      rw [hq, hr]
      exact Nat.div_add_mod _ _
    have hml : val r' < val bs := by
      rw [hr]
      exact Nat.mod_lt _ hy
    have hmle : val r' ≤ val as / 2 := by
      rw [hr]
      exact Nat.mod_le _ _
    have hdle : val q' ≤ val as / 2 := by
      rw [hq]
      exact Nat.div_le_self _ _
    clear hq hr
    have h2r : 2 * val r' % 2 ^ (m + 1) = 2 * val r' := Nat.mod_eq_of_lt (by omega)
    have h2q : 2 * val q' % 2 ^ (m + 1) = 2 * val q' := Nat.mod_eq_of_lt (by omega)
    have hR : val (adc (shl1 r') (List.replicate (m + 1) false) (bit as 0)).1 =
        2 * val r' + val as % 2 := by
      rw [val_adc _ (by rw [length_shl1, hrl, List.length_replicate]), val_shl1, hrl, h2r,
        val_replicate_false, Nat.add_zero, length_shl1, hrl, toNat_bit, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt (by omega)
    generalize (adc (shl1 r') (List.replicate (m + 1) false) (bit as 0)).1 = rem₀ at hR hrem₀ ⊢
    have hc : (adc rem₀ (bs.map (!·)) true).2 = decide (val bs ≤ val rem₀) := by
      rw [carry_adc _ (hrem₀.trans hn.symm), val_not, Bool.toNat_true, hrem₀, hb]
      have := val_lt rem₀
      rw [hrem₀] at this
      by_cases h' : val bs ≤ val rem₀
      · rw [decide_eq_true h', decide_eq_true (by omega)]
      · rw [decide_eq_false h', decide_eq_false (by omega)]
    have hsub : val (adc rem₀ (bs.map (!·)) true).1 =
        (val rem₀ + (2 ^ (m + 1) - 1 - val bs) + 1) % 2 ^ (m + 1) := by
      rw [val_adc _ (hrem₀.trans hn.symm), val_not, Bool.toNat_true, hrem₀, hb]
    rw [hc, hsub, val_shl1, hql, h2q, hR]
    have hlsb : bit (shl1 q') 0 = false := by
      cases q' with
      | nil => rfl
      | cons _ _ => rfl
    rw [hlsb]
    generalize val as = a at *
    generalize val bs = y at *
    generalize val q' = Q at *
    generalize val r' = R at *
    by_cases hlt : a < y
    · rw [decide_eq_true hlt, ite_eq_left rfl, ite_eq_left rfl, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      exact ⟨rfl, rfl⟩
    · rw [decide_eq_false hlt, ite_eq_right (by decide), ite_eq_right (by decide)]
      by_cases hge : y ≤ 2 * R + a % 2
      · rw [decide_eq_true hge, Bool.not_true, Bool.cond_false, Bool.toNat_true, ite_eq_right (by decide)]
        have hmod : (2 * R + a % 2 + (2 ^ (m + 1) - 1 - y) + 1) % 2 ^ (m + 1) = 2 * R + a % 2 - y := by
          rw [show 2 * R + a % 2 + (2 ^ (m + 1) - 1 - y) + 1 = (2 * R + a % 2 - y) + 2 ^ (m + 1) * 1
            by omega, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have e : (2 * R + a % 2 - y) + y * (2 * (2 * Q / 2) + 1) = a := by
          rw [Nat.mul_div_cancel_left Q (by decide), Nat.mul_add, Nat.mul_left_comm, Nat.mul_one]
          omega
        exact ((Nat.div_mod_unique hy).mpr ⟨e, by omega⟩).imp Eq.symm Eq.symm
      · rw [decide_eq_false hge, Bool.not_false, Bool.cond_true, Bool.toNat_false, Nat.add_zero,
          ite_eq_left rfl]
        have e : (2 * R + a % 2) + y * (2 * (2 * Q / 2)) = a := by
          rw [Nat.mul_div_cancel_left Q (by decide), Nat.mul_left_comm]
          omega
        exact ((Nat.div_mod_unique hy).mpr ⟨e, by omega⟩).imp Eq.symm Eq.symm

theorem eqAux_zeros (ys : Vector Bool n) :
    eqAux ys.toList (List.replicate n false) = decide (toBitVec ys = 0#n) := by
  rw [eqAux_eq (by rw [Vector.length_toList, List.length_replicate])]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_toBitVec, h, val_replicate_false, BitVec.toNat_zero]
  · apply List.ext_getElem (by rw [Vector.length_toList, List.length_replicate]) fun i h₁ h₂ => ?_
    rw [← bit_eq_getElem h₁, List.getElem_replicate, ← getLsb, ← getLsbD_toBitVec, h,
      BitVec.getLsbD_zero]

theorem toNat_pos_of_ne {x : BitVec n} (h : ¬x = 0#n) : 0 < x.toNat := by
  rcases Nat.eq_zero_or_pos x.toNat with h₀ | h₀
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [h₀, BitVec.toNat_zero])) h
  · exact h₀

theorem smtUDiv_eq (d : Nat) (xs ys : Vector Bool n) (h : highFalse d xs.toList = true) :
    (toBitVec xs).smtUDiv (toBitVec ys) = toBitVec (udiv d xs ys) := by
  have hl := length_divRem n ys.toList ys.length_toList d xs.toList xs.length_toList
  rw [BitVec.smtUDiv_eq]
  by_cases hy : toBitVec ys = 0#n
  · rw [ite_eq_left hy]
    exact eq_toBitVec_of_getLsb fun i hi => by
      rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
      show _ = bit (List.map _ _) i
      rw [bit_map _ (by rw [hl.1]; exact hi), eqAux_zeros, decide_eq_true hy]
      rfl
  · rw [ite_eq_right hy]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, toNat_toBitVec, toNat_toBitVec, toNat_toBitVec]
    have hy' := toNat_pos_of_ne hy
    rw [toNat_toBitVec] at hy'
    rw [← (divRem_spec n ys.toList ys.length_toList hy' d xs.toList xs.length_toList
      (highFalse_spec d xs.toList h)).1]
    show _ = val (List.map _ _)
    rw [eqAux_zeros, decide_eq_false hy]
    congr 1
    simp only [Bool.cond_false, List.map_id']

theorem umod_eq (d : Nat) (xs ys : Vector Bool n) (h : highFalse d xs.toList = true) :
    toBitVec xs % toBitVec ys = toBitVec (urem d xs ys) := by
  have hl := length_divRem n ys.toList ys.length_toList d xs.toList xs.length_toList
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, toNat_toBitVec, toNat_toBitVec, toNat_toBitVec]
  show _ = val (List.zipWith _ _ _)
  rw [val_zipWith_cond _ (by rw [hl.2, Vector.length_toList]), eqAux_zeros]
  by_cases hy : toBitVec ys = 0#n
  · rw [decide_eq_true hy, ite_eq_left rfl]
    have := congrArg BitVec.toNat hy
    rw [toNat_toBitVec, BitVec.toNat_zero] at this
    rw [this, Nat.mod_zero]
  · rw [decide_eq_false hy, ite_eq_right (by decide)]
    have hy' := toNat_pos_of_ne hy
    rw [toNat_toBitVec] at hy'
    exact (divRem_spec n ys.toList ys.length_toList hy' d xs.toList xs.length_toList
      (highFalse_spec d xs.toList h)).2.symm

/-! #### Shifts -/

theorem le_two_pow_clog2 (n : Nat) : n ≤ 2 ^ clog2 n := by
  have : ∀ fuel s, n ≤ 2 ^ (s + fuel) → n ≤ 2 ^ clog2.go n fuel s := by
    intro fuel
    induction fuel with
    | zero => intro s h; rw [clog2.go]; exact h
    | succ fuel ih =>
      intro s h
      rw [clog2.go]
      split
      · assumption
      · exact ih (s + 1) (by rwa [show s + 1 + fuel = s + (fuel + 1) by omega])
  exact this n 0 (by rw [Nat.zero_add]; exact Nat.le_of_lt Nat.lt_two_pow_self)

theorem ult_ofNat_self (ys : Vector Bool n) :
    ult ys (ofNat n n) = decide ((toBitVec ys).toNat < n) := by
  rw [← ult_eq, ← ofNat_eq, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt Nat.lt_two_pow_self]

/-- The shift amount of the stages `s, …, s + fuel - 1` of a barrel shifter. -/
theorem shift_amount (y s fuel : Nat) :
    (y / 2 ^ s % 2) * 2 ^ s + (y % 2 ^ (s + 1 + fuel) - y % 2 ^ (s + 1)) =
      y % 2 ^ (s + (fuel + 1)) - y % 2 ^ s := by
  have h₁ : y % 2 ^ (s + 1) = y % 2 ^ s + 2 ^ s * (y / 2 ^ s % 2) := Nat.mod_pow_succ
  have h₂ : y % 2 ^ (s + 1) ≤ y % 2 ^ (s + 1 + fuel) := by
    rw [← Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (Nat.le_add_right (s + 1) fuel))]
    exact Nat.mod_le _ _
  rw [show s + (fuel + 1) = s + 1 + fuel by omega, Nat.mul_comm (y / 2 ^ s % 2)]
  omega

/-- The bits of the result of a shifter: `bif c then x else m` for each bit `x` of `xs`. -/
theorem toBitVec_map_cond (c m : Bool) (xs : Vector Bool n) :
    toBitVec (⟨⟨xs.toList.map fun x => bif c then x else m⟩, by simp⟩ : Vector Bool n) =
      bif c then toBitVec xs else toBitVec (⟨⟨List.replicate n m⟩, by simp⟩ : Vector Bool n) := by
  cases c
  · refine toBitVec_eq_of_getLsb fun i hi => ?_
    show bit (List.map _ _) i = bit (List.replicate n m) i
    rw [bit_map _ (by rwa [Vector.length_toList]),
      bit_eq_getElem (bs := List.replicate n m) (by simpa using hi), List.getElem_replicate]
    rfl
  · refine toBitVec_eq_of_getLsb fun i hi => ?_
    show bit (List.map _ _) i = bit _ i
    rw [bit_map _ (by rwa [Vector.length_toList])]
    rfl

theorem toBitVec_replicate_false :
    toBitVec (⟨⟨List.replicate n false⟩, by simp⟩ : Vector Bool n) = 0#n :=
  (eq_toBitVec_of_getLsb fun i hi => by
    rw [BitVec.getLsbD_zero]
    show _ = bit (List.replicate n false) i
    rw [bit_eq_getElem (by simpa using hi), List.getElem_replicate]).symm

theorem getLsb_shlStage (s : Nat) (b : Bool) (xs : Vector Bool n) (h : i < n) :
    getLsb (shlStage s b xs) i =
      if i < 2 ^ s then bif b then false else getLsb xs i
      else bif b then getLsb xs (i - 2 ^ s) else getLsb xs i := by
  show bit (List.zipWith _ xs.toList (List.replicate (2 ^ s) false ++ xs.toList)) i = _
  rw [bit_zipWith _ (by rwa [Vector.length_toList]) (by
      rw [List.length_append, List.length_replicate, Vector.length_toList]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)), bit_append, List.length_replicate]
  by_cases hs : i < 2 ^ s
  · rw [ite_eq_left hs, ite_eq_left hs, bit_replicate _ hs]
    rfl
  · rw [ite_eq_right hs, ite_eq_right hs]
    rfl

theorem toBitVec_shlStage (s : Nat) (b : Bool) (xs : Vector Bool n) :
    toBitVec (shlStage s b xs) = toBitVec xs <<< (b.toNat * 2 ^ s) := by
  refine (eq_toBitVec_of_getLsb fun i h => ?_).symm
  rw [BitVec.getLsbD_shiftLeft, getLsbD_toBitVec, decide_eq_true h, Bool.true_and,
    getLsb_shlStage s b xs h]
  cases b
  · simp
  · by_cases hs : i < 2 ^ s <;> simp [hs]

theorem shlAux_spec (ys : Vector Bool n) : ∀ (fuel s : Nat) (xs : Vector Bool n),
    toBitVec (shlAux ys s fuel xs) =
      toBitVec xs <<< ((toBitVec ys).toNat % 2 ^ (s + fuel) - (toBitVec ys).toNat % 2 ^ s)
  | 0, s, xs => by rw [shlAux, Nat.add_zero, Nat.sub_self, BitVec.shiftLeft_zero]
  | fuel + 1, s, xs => by
    rw [shlAux, shlAux_spec ys fuel (s + 1), toBitVec_shlStage, ← BitVec.shiftLeft_add,
      toNat_getLsb, shift_amount]

theorem shiftLeft_eq (xs ys : Vector Bool n) :
    toBitVec xs <<< toBitVec ys = toBitVec (shl xs ys) := by
  show _ = toBitVec ⟨⟨(shlAux ys 0 (clog2 n) xs).toList.map fun x =>
    bif ult ys (ofNat n n) then x else false⟩, by simp⟩
  rw [toBitVec_map_cond, ult_ofNat_self, BitVec.shiftLeft_eq']
  by_cases h : (toBitVec ys).toNat < n
  · rw [decide_eq_true h, Bool.cond_true, shlAux_spec, Nat.zero_add, Nat.pow_zero, Nat.mod_one,
      Nat.sub_zero, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (le_two_pow_clog2 n))]
  · rw [decide_eq_false h, Bool.cond_false, toBitVec_replicate_false,
      BitVec.shiftLeft_eq_zero (by omega)]

theorem ushiftRight_add (x : BitVec n) (a b : Nat) : x >>> (a + b) = x >>> a >>> b :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      Nat.add_assoc]

/-- Bit `i` of the shifted bits `zipWith f (take (n - k) as) (drop k as) ++ map g (drop (n - k) as)`
of stage `k = 2 ^ s` of a right shifter. -/
theorem bit_shr_stage (f : Bool → Bool → Bool) (g : Bool → Bool) (k : Nat) (as : List Bool)
    (ha : as.length = n) (h : i < n) :
    bit (List.zipWith f (as.take (n - k)) (as.drop k) ++ (as.drop (n - k)).map g) i =
      if n ≤ i + k then g (bit as i) else f (bit as i) (bit as (i + k)) := by
  have hz : (List.zipWith f (as.take (n - k)) (as.drop k)).length = n - k := by
    simp only [List.length_zipWith, List.length_take, List.length_drop, ha]
    omega
  rw [bit_append, hz]
  by_cases hs : n ≤ i + k
  · rw [ite_eq_right (by omega), ite_eq_left hs, bit_map _ (by simp; omega), bit_drop,
      show n - k + (i - (n - k)) = i by omega]
  · rw [ite_eq_left (by omega), ite_eq_right hs,
      bit_zipWith _ (by simp; omega) (by simp; omega), bit_take _ _ (by omega), bit_drop, Nat.add_comm k]

theorem getLsb_lshrStage (s : Nat) (b : Bool) (xs : Vector Bool n) (h : i < n) :
    getLsb (lshrStage s b xs) i =
      if n ≤ i + 2 ^ s then bif b then false else getLsb xs i
      else bif !b then getLsb xs i else getLsb xs (i + 2 ^ s) :=
  bit_shr_stage _ _ _ _ Vector.length_toList h

theorem toBitVec_lshrStage (s : Nat) (b : Bool) (xs : Vector Bool n) :
    toBitVec (lshrStage s b xs) = toBitVec xs >>> (b.toNat * 2 ^ s) := by
  refine (eq_toBitVec_of_getLsb fun i h => ?_).symm
  rw [BitVec.getLsbD_ushiftRight, getLsbD_toBitVec, getLsb_lshrStage s b xs h]
  cases b
  · simp
  · by_cases hs : n ≤ i + 2 ^ s
    · simp [hs, getLsb_of_le xs (show n ≤ 2 ^ s + i by omega)]
    · simp [hs, Nat.add_comm]

theorem lshrAux_spec (ys : Vector Bool n) : ∀ (fuel s : Nat) (xs : Vector Bool n),
    toBitVec (lshrAux ys s fuel xs) =
      toBitVec xs >>> ((toBitVec ys).toNat % 2 ^ (s + fuel) - (toBitVec ys).toNat % 2 ^ s)
  | 0, s, xs => by rw [lshrAux, Nat.add_zero, Nat.sub_self, BitVec.ushiftRight_zero]
  | fuel + 1, s, xs => by
    rw [lshrAux, lshrAux_spec ys fuel (s + 1), toBitVec_lshrStage, ← ushiftRight_add,
      toNat_getLsb, shift_amount]

theorem ushiftRight_eq (xs ys : Vector Bool n) :
    toBitVec xs >>> toBitVec ys = toBitVec (lshr xs ys) := by
  show _ = toBitVec ⟨⟨(lshrAux ys 0 (clog2 n) xs).toList.map fun x =>
    bif ult ys (ofNat n n) then x else false⟩, by simp⟩
  rw [toBitVec_map_cond, ult_ofNat_self, BitVec.ushiftRight_eq']
  by_cases h : (toBitVec ys).toNat < n
  · rw [decide_eq_true h, Bool.cond_true, lshrAux_spec, Nat.zero_add, Nat.pow_zero, Nat.mod_one,
      Nat.sub_zero, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (le_two_pow_clog2 n))]
  · rw [decide_eq_false h, Bool.cond_false, toBitVec_replicate_false,
      BitVec.ushiftRight_eq_zero (by omega)]

theorem getLsb_ashrStage (m : Bool) (s : Nat) (b : Bool) (xs : Vector Bool n) (h : i < n) :
    getLsb (ashrStage m s b xs) i =
      if n ≤ i + 2 ^ s then bif b then m else getLsb xs i
      else bif !b then getLsb xs i else getLsb xs (i + 2 ^ s) :=
  bit_shr_stage _ _ _ _ Vector.length_toList h

theorem toBitVec_ashrStage (m : Bool) (s : Nat) (b : Bool) (xs : Vector Bool n)
    (hm : (toBitVec xs).msb = m) :
    toBitVec (ashrStage m s b xs) = (toBitVec xs).sshiftRight (b.toNat * 2 ^ s) := by
  refine (eq_toBitVec_of_getLsb fun i h => ?_).symm
  rw [BitVec.getLsbD_sshiftRight, getLsbD_toBitVec, hm, decide_eq_false (Nat.not_le_of_lt h),
    Bool.not_false, Bool.true_and, getLsb_ashrStage m s b xs h]
  cases b
  · simp [h]
  · by_cases hs : n ≤ i + 2 ^ s
    · simp [hs, show ¬(2 ^ s + i < n) by omega]
    · simp [hs, Nat.add_comm]

theorem ashrAux_spec (m : Bool) (ys : Vector Bool n) : ∀ (fuel s : Nat) (xs : Vector Bool n),
    (toBitVec xs).msb = m → toBitVec (ashrAux m ys s fuel xs) =
      (toBitVec xs).sshiftRight ((toBitVec ys).toNat % 2 ^ (s + fuel) - (toBitVec ys).toNat % 2 ^ s)
  | 0, s, xs, _ => by rw [ashrAux, Nat.add_zero, Nat.sub_self, BitVec.sshiftRight_zero]
  | fuel + 1, s, xs, hm => by
    rw [ashrAux, ashrAux_spec m ys fuel (s + 1) _ (by
        rw [toBitVec_ashrStage m s _ xs hm, BitVec.msb_sshiftRight, hm]),
      toBitVec_ashrStage m s _ xs hm, ← BitVec.sshiftRight_add, toNat_getLsb, shift_amount]

theorem sshiftRight'_eq (xs ys : Vector Bool n) :
    (toBitVec xs).sshiftRight' (toBitVec ys) = toBitVec (ashr xs ys) := by
  have hm : (toBitVec xs).msb = getLsb xs (n - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, getLsbD_toBitVec]
  show _ = toBitVec ⟨⟨(ashrAux (getLsb xs (n - 1)) ys 0 (clog2 n) xs).toList.map fun x =>
    bif ult ys (ofNat n n) then x else getLsb xs (n - 1)⟩, by simp⟩
  rw [toBitVec_map_cond, ult_ofNat_self, BitVec.sshiftRight_eq']
  by_cases h : (toBitVec ys).toNat < n
  · rw [decide_eq_true h, Bool.cond_true, ashrAux_spec _ _ _ _ _ hm, Nat.zero_add, Nat.pow_zero,
      Nat.mod_one, Nat.sub_zero, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (le_two_pow_clog2 n))]
  · rw [decide_eq_false h, Bool.cond_false]
    exact eq_toBitVec_of_getLsb fun i hi => by
      rw [BitVec.getLsbD_sshiftRight, hm, decide_eq_false (Nat.not_le_of_lt hi), Bool.not_false,
        Bool.true_and, ite_eq_right (by omega)]
      show _ = bit (List.replicate n (getLsb xs (n - 1))) i
      rw [bit_eq_getElem (by simpa using hi), List.getElem_replicate]

end Smt.Reconstruct.BitVec.Bitblast
