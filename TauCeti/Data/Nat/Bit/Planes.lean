/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.ModEq
public import TauCeti.Data.Nat.Bit.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting with bit planes

Let $`xs` be a list of natural numbers used as bit masks. For every position $`i`, some of the masks
have bit $`i` set; this file counts them for all the positions at once. The counts are kept in _bit
planes_: a list $`ps` of bit masks stands for the function sending a position $`i` to the number
whose binary digits are the bits $`i` of the entries of $`ps`, the first entry holding the lowest
digit ({forward}`Nat.bitPlanesValue`). Adding a mask to all these numbers together is a ripple-carry
addition on the planes, two bitwise operations for each plane ({forward}`Nat.addBitPlanes`), so the
sum of a list of masks costs a number of operations independent of the number of positions
({forward}`Nat.sumBitPlanes`).

The planes of the sum of $`xs` are themselves bit masks: bit $`i` of plane $`j` is the binary digit
$`j` of the number of the entries of $`xs` with bit $`i` set, reduced modulo $`2^k` for $`k` planes
({forward}`Nat.testBit_getD_sumBitPlanes`). In particular a plane has the same bit at two positions
where these numbers agree ({forward}`Nat.testBit_eq_of_mem_sumBitPlanes`), which is how a relation
that a permutation preserves gives bit masks that it preserves.

## Main definitions

* {forward}`Nat.bitPlanesValue`: the number held at a position by a list of bit planes, an
  abbreviation for {lean}`Nat.ofDigits 2` of the bits of the planes at that position.
* {forward}`Nat.addBitPlanes`: the bit planes with a bit mask added.
* {forward}`Nat.sumBitPlanes`: the sum of a list of bit masks in $`k` bit planes.
* {forward}`Nat.bitPlanesCell`: the positions of a bit mask at which every plane has the same bit as
  at a given position.

## Main results

* {forward}`Nat.bitPlanesValue_addBitPlanes`: adding a mask adds its bit to the number at each
  position, modulo $`2^k` for $`k` planes.
* {forward}`Nat.bitPlanesValue_sumBitPlanes`: the number at a position of the sum of a list of masks
  is the number of the masks with that bit set, modulo $`2^k`.
* {forward}`Nat.testBit_getD_sumBitPlanes`, {forward}`Nat.testBit_eq_of_mem_sumBitPlanes`: the bits
  of the planes of a sum.
* {forward}`Nat.testBit_bitPlanesCell`, {forward}`Nat.testBit_bitPlanesCell_eq_true_iff`: the bits
  of {forward}`Nat.bitPlanesCell`.
* {forward}`Nat.eq_of_bitPlanesCell_eq_two_pow`: a position is determined by its bits in the planes
  when its cell is a single position.
-/

public section

namespace Nat

/-- *The number held at the position {lean}`i` by the bit planes {lean}`ps`*: the number with the
binary digits {lean}`(fun p : ℕ ↦ (p.testBit i).toNat)` applied to $`p` for $`p` in {lean}`ps`, the
first entry of {lean}`ps` giving the lowest digit. Its binary digit $`j` is the bit {lean}`i` of the
entry $`j` of {lean}`ps` ({forward}`Nat.testBit_bitPlanesValue`). -/
abbrev bitPlanesValue (ps : List ℕ) (i : ℕ) : ℕ :=
  ofDigits 2 (ps.map fun p ↦ (p.testBit i).toNat)

/-- The binary digit {lean}`j` of the number held at the position {lean}`i` is the bit {lean}`i` of
plane {lean}`j`. -/
theorem testBit_bitPlanesValue (ps : List ℕ) (i j : ℕ) :
    (bitPlanesValue ps i).testBit j = (ps.getD j 0).testBit i := by
  induction ps generalizing j with
  | nil => simp [bitPlanesValue]
  | cons p ps ih =>
    have hp := Bool.toNat_le (p.testBit i)
    cases j with
    | zero =>
      rw [bitPlanesValue, List.map_cons, ofDigits_cons, testBit_zero, List.getD_cons_zero]
      cases p.testBit i <;> simp
    | succ j =>
      rw [bitPlanesValue, List.map_cons, ofDigits_cons, testBit_succ, List.getD_cons_succ, ← ih,
        bitPlanesValue]
      congr 1
      omega

/-! ### Adding a bit mask -/

/-- *The bit planes {lean}`ps` with the bit mask {lean}`c` added*: the number held at each position
grows by the bit of {lean}`c` at that position, modulo $`2^k` for $`k` planes
({forward}`Nat.bitPlanesValue_addBitPlanes`). The mask is added to the first plane by exclusive or,
and the carry, the conjunction of the two, is added to the remaining planes in the same way
({forward}`Nat.addBitPlanes_cons`). The right fold over the planes builds a loop, a function of the
carry into the planes still to be read and of the planes already written, last one first. The loop
passes each new plane and each carry through {name}`Nat.force` and returns only when it has read
every plane, so that the kernel evaluates the result completely before it is used. -/
@[expose]
def addBitPlanes (ps : List ℕ) (c : ℕ) : List ℕ :=
  ps.foldr
    (fun p loop c acc ↦
      force (Nat.xor p c) fun q ↦ force (Nat.land p c) fun c' ↦ loop c' (q :: acc))
    (fun _ acc ↦ acc.reverse) c []

/-- The loop of {name}`Nat.addBitPlanes`, started with the planes {lean}`acc` already written. -/
private theorem foldr_addBitPlanes (ps : List ℕ) (c : ℕ) (acc : List ℕ) :
    ps.foldr
        (fun p loop c acc ↦
          force (Nat.xor p c) fun q ↦ force (Nat.land p c) fun c' ↦ loop c' (q :: acc))
        (fun _ acc ↦ acc.reverse) c acc = acc.reverse ++ addBitPlanes ps c := by
  induction ps generalizing c acc with
  | nil => simp [addBitPlanes]
  | cons p ps ih =>
    rw [addBitPlanes, List.foldr_cons, force_eq, force_eq, force_eq, force_eq, ih, ih _ [_]]
    simp

@[simp]
theorem addBitPlanes_nil (c : ℕ) : addBitPlanes [] c = [] :=
  (rfl)

@[simp]
theorem addBitPlanes_cons (p : ℕ) (ps : List ℕ) (c : ℕ) :
    addBitPlanes (p :: ps) c = (p ^^^ c) :: addBitPlanes ps (p &&& c) := by
  rw [addBitPlanes, List.foldr_cons, force_eq, force_eq, foldr_addBitPlanes, xor_eq, land_eq,
    List.reverse_singleton, List.singleton_append]

@[simp]
theorem length_addBitPlanes (ps : List ℕ) (c : ℕ) : (addBitPlanes ps c).length = ps.length := by
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih => simp [ih]

/-- *Adding a bit mask to bit planes* adds the bit of the mask at each position to the number
held there, modulo $`2^k` for $`k` planes. -/
theorem bitPlanesValue_addBitPlanes (ps : List ℕ) (c i : ℕ) :
    bitPlanesValue (addBitPlanes ps c) i ≡ bitPlanesValue ps i + (c.testBit i).toNat
      [MOD 2 ^ ps.length] := by
  induction ps generalizing c with
  | nil => simp [bitPlanesValue, Nat.modEq_one]
  | cons p ps ih =>
    have h := (ih (p &&& c)).mul_left' 2
    rw [← pow_succ'] at h
    rw [addBitPlanes_cons, bitPlanesValue, bitPlanesValue, List.map_cons, ofDigits_cons,
      List.map_cons, ofDigits_cons, List.length_cons]
    have e (v : ℕ) : (p.testBit i).toNat + 2 * v + (c.testBit i).toNat =
        ((p ^^^ c).testBit i).toNat + 2 * (v + ((p &&& c).testBit i).toNat) := by
      rw [testBit_xor, testBit_and]
      cases p.testBit i <;> cases c.testBit i <;> simp <;> omega
    rw [e]
    exact h.add_left _

/-! ### The sum of a list of bit masks -/

/-- *The sum of the bit masks {lean}`xs` in {lean}`k` bit planes*: the number held at a position is
the number of the entries of {lean}`xs` that have the bit at that position set, modulo $`2^k`
({forward}`Nat.bitPlanesValue_sumBitPlanes`). The right fold over the masks builds a loop, a
function of the planes holding the sum of the masks already read. The loop adds the masks one at a
time ({forward}`Nat.sumBitPlanes_eq_foldl`) and inspects the planes after each addition, so that the
kernel evaluates them before it goes on. -/
@[expose]
def sumBitPlanes (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.foldr
    (fun x loop ps ↦
      match addBitPlanes ps x with
      | [] => []
      | q :: qs => loop (q :: qs))
    id (List.replicate k 0)

/-- The loop of {name}`Nat.sumBitPlanes`, started with the planes {lean}`ps`. -/
private theorem foldr_sumBitPlanes (xs ps : List ℕ) :
    xs.foldr
        (fun x loop ps ↦
          match addBitPlanes ps x with
          | [] => []
          | q :: qs => loop (q :: qs))
        id ps = xs.foldl addBitPlanes ps := by
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, List.foldl_cons]
    cases h : addBitPlanes ps x with
    | nil =>
      clear ih
      induction xs with
      | nil => rfl
      | cons y ys ih' => rw [List.foldl_cons, addBitPlanes_nil, ← ih']
    | cons q qs => exact ih _

/-- The sum of a list of bit masks is obtained by adding them one at a time to planes of zeros. -/
theorem sumBitPlanes_eq_foldl (k : ℕ) (xs : List ℕ) :
    sumBitPlanes k xs = xs.foldl addBitPlanes (List.replicate k 0) :=
  foldr_sumBitPlanes xs _

@[simp]
theorem length_sumBitPlanes (k : ℕ) (xs : List ℕ) : (sumBitPlanes k xs).length = k := by
  rw [sumBitPlanes_eq_foldl]
  generalize hps : List.replicate k 0 = ps
  have hk : ps.length = k := by simp [← hps]
  clear hps
  induction xs generalizing ps with
  | nil => exact hk
  | cons x _ ih => exact ih _ (by simpa using hk)

/-- *The number held at a position by the sum of a list of bit masks* is the number of the
masks with the bit at that position set, modulo $`2^k` for {lean}`k` planes. -/
theorem bitPlanesValue_sumBitPlanes (k : ℕ) (xs : List ℕ) (i : ℕ) :
    bitPlanesValue (sumBitPlanes k xs) i = xs.countP (fun x ↦ x.testBit i) % 2 ^ k := by
  have key : ∀ ps : List ℕ, ps.length = k →
      bitPlanesValue (xs.foldl addBitPlanes ps) i ≡
        bitPlanesValue ps i + xs.countP (fun x ↦ x.testBit i) [MOD 2 ^ k] := by
    induction xs with
    | nil => exact fun ps _ ↦ Nat.ModEq.refl _
    | cons x xs ih =>
      intro ps hps
      have h := bitPlanesValue_addBitPlanes ps x i
      rw [hps] at h
      have e : bitPlanesValue ps i + (x :: xs).countP (fun x ↦ x.testBit i) =
          bitPlanesValue ps i + (x.testBit i).toNat + xs.countP (fun x ↦ x.testBit i) := by
        rw [List.countP_cons]
        cases x.testBit i <;> simp
        omega
      rw [e]
      exact (ih _ (by simpa using hps)).trans (h.add_right _)
  have h0 : bitPlanesValue (List.replicate k 0) i = 0 := by
    rw [bitPlanesValue, List.map_replicate, zero_testBit, Bool.toNat_false,
      ofDigits_replicate_zero]
  have h := key _ (List.length_replicate (n := k) (a := 0))
  rw [h0, zero_add, ← sumBitPlanes_eq_foldl] at h
  have hlt : bitPlanesValue (sumBitPlanes k xs) i <
      2 ^ ((sumBitPlanes k xs).map fun p ↦ (p.testBit i).toNat).length :=
    ofDigits_lt_base_pow_length one_lt_two (by simp [Bool.toNat_lt])
  rw [List.length_map, length_sumBitPlanes] at hlt
  rw [← h, Nat.mod_eq_of_lt hlt]

/-- *The bits of the planes of a sum.* Bit {lean}`i` of plane {lean}`j` of the sum of the bit masks
{lean}`xs` in {lean}`k` planes is the binary digit {lean}`j` of the number of the entries of
{lean}`xs` with bit {lean}`i` set, reduced modulo $`2^k`. -/
theorem testBit_getD_sumBitPlanes (k : ℕ) (xs : List ℕ) (j i : ℕ) :
    ((sumBitPlanes k xs).getD j 0).testBit i =
      (xs.countP (fun x ↦ x.testBit i) % 2 ^ k).testBit j := by
  rw [← testBit_bitPlanesValue, bitPlanesValue_sumBitPlanes]

/-- A plane of the sum of a list of bit masks has the same bit at two positions for which the
same number of the masks have their bit set. -/
theorem testBit_eq_of_mem_sumBitPlanes {k : ℕ} {xs : List ℕ} {p : ℕ}
    (hp : p ∈ sumBitPlanes k xs) {i i' : ℕ}
    (h : xs.countP (fun x ↦ x.testBit i) = xs.countP (fun x ↦ x.testBit i')) :
    p.testBit i = p.testBit i' := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [← List.getD_eq_getElem _ 0 hj, testBit_getD_sumBitPlanes, testBit_getD_sumBitPlanes, h]

/-! ### The positions at which bit planes agree with a given position -/

/-- *The positions of the bit mask $`K` at which every plane of $`ps` has the same bit as at the
position $`z`* ({forward}`Nat.testBit_bitPlanesCell`): the part containing $`z` of the partition of
$`K` cut out by the planes. Each plane replaces the mask by its intersection with the plane or with
the complement of the plane, and the result passes through {name}`Nat.force`, so that the kernel
evaluates it before it reads the next plane. -/
@[expose]
def bitPlanesCell : List ℕ → ℕ → ℕ → ℕ
  | [], K, _ => K
  | p :: ps, K, z =>
    force (bif p.testBit z then Nat.land K p else Nat.xor K (Nat.land K p)) fun K' ↦
      bitPlanesCell ps K' z

@[simp]
theorem bitPlanesCell_nil (K z : ℕ) : bitPlanesCell [] K z = K := by
  rw [bitPlanesCell]

@[simp]
theorem bitPlanesCell_cons (p : ℕ) (ps : List ℕ) (K z : ℕ) :
    bitPlanesCell (p :: ps) K z =
      bitPlanesCell ps (bif p.testBit z then K &&& p else K ^^^ (K &&& p)) z := by
  rw [bitPlanesCell, force_eq, land_eq, xor_eq]

/-- A position {lean}`i` lies in {lean}`Nat.bitPlanesCell ps K z` exactly when it lies in {lean}`K`
and every plane of {lean}`ps` has the same bit at {lean}`i` as at {lean}`z`. -/
theorem testBit_bitPlanesCell (ps : List ℕ) (K z i : ℕ) :
    (bitPlanesCell ps K z).testBit i =
      (K.testBit i && ps.all fun p ↦ p.testBit i == p.testBit z) := by
  induction ps generalizing K with
  | nil => simp
  | cons p ps ih =>
    rw [bitPlanesCell_cons, ih, List.all_cons, ← Bool.and_assoc]
    congr 1
    cases hz : p.testBit z <;> cases hi : p.testBit i <;> simp [hi]

/-- A position lies in {lean}`Nat.bitPlanesCell ps K z` exactly when it lies in {lean}`K` and every
plane of {lean}`ps` has the same bit there as at {lean}`z`. -/
theorem testBit_bitPlanesCell_eq_true_iff {ps : List ℕ} {K z i : ℕ} :
    (bitPlanesCell ps K z).testBit i = true ↔
      K.testBit i = true ∧ ∀ p ∈ ps, p.testBit i = p.testBit z := by
  simp [testBit_bitPlanesCell]

/-- If the planes of {lean}`ps` tell the position {lean}`z` apart from all the other positions of
{lean}`K`, then a position of {lean}`K` at which every plane has the same bit as at {lean}`z` is
{lean}`z`. -/
theorem eq_of_bitPlanesCell_eq_two_pow {ps : List ℕ} {K z i : ℕ}
    (hz : bitPlanesCell ps K z = 2 ^ z) (hK : K.testBit i = true)
    (h : ∀ p ∈ ps, p.testBit i = p.testBit z) : i = z := by
  have hi := testBit_bitPlanesCell_eq_true_iff.mpr ⟨hK, h⟩
  rw [hz, testBit_two_pow, decide_eq_true_eq] at hi
  exact hi.symm

end Nat
