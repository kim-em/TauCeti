/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.SuccAbove
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic rotation of finite ordinal types

This file collects facts about the cyclic permutation {forward_lean}`finRotate n` of
{forward_lean}`Fin n`: its powers and iterates, its interaction with reversal, {name}`Fin.castSucc`
and {name}`Fin.succAbove`, and its action on consecutive blocks.

Through {name}`finProdFinEquiv`, the pair $`(b, i)` of {forward_lean}`Fin m × Fin n` is the position
$`i + n \cdot b` of {forward_lean}`Fin (m * n)`: the $`i`-th position of the $`b`-th of $`m`
consecutive blocks of length $`n`. The cyclic rotation {forward_lean}`finRotate (m * n)` moves to
the next position of the same block, except that it moves from the last position of a block to the
first position of the next block, and from the last position of the last block back to the first
position of the first block. Words of length $`m \cdot n` read cyclically are thereby the
concatenations of $`m` words of length $`n`, the last letter of each word followed by the first
letter of the next. The position of {forward_lean}`finProdFinEquiv (b, i)` within its block,
{name}`Fin.modNat`, is $`i`. Within a single block {forward_lean}`Fin (n + 1)`, away from the last
position, the rotation {forward_lean}`finRotate (n + 1)` is the successor {name}`Fin.succ` read back
through {name}`Fin.castSucc`. Accordingly the transposition of the two endpoints $`0` and
{forward_lean (ns := Fin)}`last n` of {forward_lean}`Fin (n + 1)` carries the successor of $`k < n`
to the rotation of $`k`, read through {name}`Fin.castSucc` ({forward}`Fin.swap_zero_last_succ`), and
{forward_lean}`Fin.castSucc k` to the successor of the inverse rotation of $`k`
({forward}`Fin.swap_zero_last_castSucc`).

## Main results

* {forward}`Fin.rev_finRotate_rev` and {forward}`Fin.rev_finRotate_symm`: reversal carries forward
  rotation to backward rotation and conversely.
* {forward}`Fin.finRotate_rev_finRotate_rev`: negation modulo $`n`, written as
  {forward_lean}`fun (i : Fin n) => finRotate n i.rev`, is an involution.
* {forward}`Fin.coe_finRotate_rev`: negation modulo $`n` fixes $`0` and sends $`i \ne 0` to
  $`n - i`.
* {forward}`Fin.finRotate_neg_finRotate`: negation modulo $`n` reverses the rotation,
  $`-(i + 1) + 1 = -i`.
* {forward}`Fin.coe_finRotate_pow`: a power of the rotation {forward_lean}`finRotate n` adds its
  exponent modulo $`n`; {forward}`Fin.coe_finRotate_of_add_one_lt` is the step away from the last
  index, where no wrapping occurs.
* {forward}`Fin.iterate_finRotate_apply`: the same for the iterates
  {forward_lean}`(finRotate n)^[k]`.
* {forward}`Fin.finRotate_pow_apply_zero`: the $`k`-th power of {forward_lean}`finRotate (n + 1)`
  sends $`0` to $`k`; so a function invariant under {forward_lean}`finRotate n` is constant
  ({forward}`Fin.apply_eq_apply_of_forall_apply_finRotate_eq`).
* {forward}`Fin.coe_finRotate_pow_rev_lt_iff`: reversal followed by rotation by $`n` keeps the first
  $`n` indices of {forward_lean}`Fin (n + m)` among themselves.
* {forward}`Fin.coe_finRotate_eq_ite`: the value of {forward_lean}`finRotate n` on any
  {forward_lean}`Fin n`, with wrap-around determined by whether the index plus one equals $`n`.
* {forward}`Fin.finCongr_finRotate`: transport along an equality of lengths commutes with rotation.
* {forward}`Fin.finRotate_ofNat`: reading natural times modulo $`k`, {forward_lean}`finRotate k`
  moves to the next time.
* {forward}`Fin.finRotate_succ_eq_succ_succAbove` and {forward}`Fin.finRotate_succ_succAbove_of_ne`:
  the cyclic successor of {forward_lean}`Fin (n + 1)` against the embeddings {name}`Fin.succ` and
  {forward_lean}`(i : Fin n).succ.succAbove` of {forward_lean}`Fin n`, as used when a new entry is
  inserted into a cyclic sequence.
* {forward}`Fin.finRotate_castSucc`: the cyclic successor of a non-last index
  {forward_lean}`(i : Fin n).castSucc` is {forward_lean}`(i : Fin n).succ`.
* {forward}`Fin.ite_even_comp_finRotate_symm`: rotating a tuple of even length alternating between
  two entries swaps the two entries.
* {forward}`Fin.succAbove_adjacent_cases`: the positions $`p` of {forward_lean}`Fin (n + 1)`
  cyclically adjacent to
  {forward_lean}`(p : Fin (n + 1)).succAbove i`.
* {forward}`Fin.castSucc_finRotate_of_ne_last`: away from the last position,
  {forward_lean}`finRotate (n + 1)` is the successor {name}`Fin.succ` read back through
  {name}`Fin.castSucc`.
* {forward}`Fin.modNat_finProdFinEquiv`: the position of {forward_lean}`finProdFinEquiv (b, i)`
  within its block is $`i`.
* {forward}`Fin.finRotate_finProdFinEquiv`: rotating the positions of $`m` consecutive blocks of
  length $`n` moves within a block, and from the end of a block to the start of the cyclically next
  one; {forward}`Fin.finRotate_finProdFinEquiv_of_ne_last` and
  {forward}`Fin.finRotate_finProdFinEquiv_last` are the two cases.
* {forward}`Fin.swap_zero_last_succ` and {forward}`Fin.swap_zero_last_castSucc`: the transposition
  of the endpoints $`0` and {forward_lean (ns := Fin)}`last n` of {forward_lean}`Fin (n + 1)`
  against {name}`Fin.succ`, {name}`Fin.castSucc` and the rotation.
-/

public section

namespace Fin

/-- Conjugating forward rotation of a finite ordinal by reversal gives backward rotation. -/
@[simp]
theorem rev_finRotate_rev {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (rev i + 1) = (finRotate n).symm i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    rw [finRotate_symm_apply, ← last_sub, ← last_sub]
    have hlast : last n = (-1 : Fin (n + 1)) := by
      apply Fin.ext
      simp
    simp [sub_eq_add_neg, hlast, add_comm, add_left_comm]

/-- Reversal carries backward rotation of a finite ordinal to forward rotation. -/
@[simp]
theorem rev_finRotate_symm {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (i - 1) = finRotate n (rev i) := by
  apply rev_injective
  simp only [rev_rev]
  simpa only [finRotate_apply, finRotate_symm_apply] using (rev_finRotate_rev i).symm

/-- The map {lean}`fun i : Fin n => finRotate n i.rev`, which is negation modulo {lean}`n`, is an
involution. -/
theorem finRotate_rev_finRotate_rev {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i.rev).rev = i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    have := i.isLt
    ext
    simp only [coe_finRotate, Fin.ext_iff, val_last, val_rev]
    split_ifs <;> omega

/-- Negation modulo {lean}`n` reverses the cyclic rotation: $`-(i + 1) + 1 = -i`. -/
theorem finRotate_neg_finRotate {n : ℕ} (i : Fin n) : finRotate n (-finRotate n i) = -i := by
  have := i.neZero
  rw [finRotate_apply, finRotate_apply, neg_add, neg_add_cancel_right]

/-- The value of a power of the cyclic permutation {lean}`finRotate n`: it adds {lean}`k` modulo
{lean}`n`. -/
theorem coe_finRotate_pow {n : ℕ} (k : ℕ) (c : Fin n) :
    ((finRotate n ^ k) c : ℕ) = (c + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt c.isLt]
  | succ k ih =>
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, val_add, ih, val_one',
      ← Nat.add_mod, ← add_assoc]

/-- Iterating the cyclic rotation {lean}`finRotate n` {lean}`k` times adds {lean}`k` modulo
{lean}`n`. -/
theorem iterate_finRotate_apply {n : ℕ} (k : ℕ) (c : Fin n) :
    (finRotate n)^[k] c = ⟨(c + k) % n, Nat.mod_lt _ c.pos⟩ :=
  Fin.ext (by rw [← Equiv.Perm.coe_pow, coe_finRotate_pow])

/-- The {lean}`k`-th power of the cyclic permutation {lean}`finRotate (n + 1)` sends $`0` to
{lean}`k`. -/
@[simp]
theorem finRotate_pow_apply_zero {n : ℕ} (k : Fin (n + 1)) :
    (finRotate (n + 1) ^ (k : ℕ)) 0 = k := by
  ext
  rw [coe_finRotate_pow, val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]

/-- A function on {lean}`Fin n` that is invariant under the cyclic rotation {lean}`finRotate n` is
constant. -/
theorem apply_eq_apply_of_forall_apply_finRotate_eq {α : Type*} {n : ℕ} {x : Fin n → α}
    (h : ∀ i, x (finRotate n i) = x i) (i j : Fin n) : x i = x j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hpow (k : ℕ) : x ((finRotate (n + 1) ^ k) 0) = x 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    rw [← finRotate_pow_apply_zero i, ← finRotate_pow_apply_zero j, hpow, hpow]

/-- Reversing {lean}`Fin (n + m)` and then rotating by {lean}`n` sends {lean}`a` to $`n - 1 - a`
modulo $`n + m`. This keeps the two blocks $`0, \ldots, n - 1` and $`n, \ldots, n + m - 1` in place.
-/
theorem coe_finRotate_pow_rev_lt_iff {n m : ℕ} (a : Fin (n + m)) :
    ((finRotate (n + m) ^ n) a.rev : ℕ) < n ↔ (a : ℕ) < n := by
  rw [coe_finRotate_pow, val_rev]
  have := a.isLt
  by_cases ha : (a : ℕ) < n
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Away from the last index, the cyclic permutation {lean}`finRotate n` adds one without wrapping
around. -/
theorem coe_finRotate_of_add_one_lt {n : ℕ} {i : Fin n} (h : (i : ℕ) + 1 < n) :
    (finRotate n i : ℕ) = i + 1 := by
  have := coe_finRotate_pow 1 i
  rwa [pow_one, Nat.mod_eq_of_lt h] at this

/-- The cyclic rotation {lean}`finRotate n` adds one to the value of an index, except that it sends
the last index $`n - 1` to $`0`. -/
theorem coe_finRotate_eq_ite {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    simp [Fin.ext_iff]

/-- The value of the negation {lean}`finRotate n i.rev` of {lean}`i` modulo {lean}`n`: it is $`0`
for $`i = 0` and $`n - i` otherwise. -/
theorem coe_finRotate_rev {n : ℕ} (i : Fin n) :
    (finRotate n i.rev : ℕ) = if (i : ℕ) = 0 then 0 else n - i := by
  rw [coe_finRotate_eq_ite, val_rev]
  have := i.isLt
  split_ifs <;> omega

/-- Transport along an equality of lengths commutes with cyclic rotation. -/
theorem finCongr_finRotate {m n : ℕ} (i : Fin m) (h : m = n) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst h
  rfl

/-- Reading the times $`i : \mathbb{N}` modulo {lean}`k`, the cyclic successor {lean}`finRotate k`
of the index at time {lean}`i` is the index at time $`i + 1`. -/
theorem finRotate_ofNat {k : ℕ} [NeZero k] (i : ℕ) :
    finRotate k (Fin.ofNat k i) = Fin.ofNat k (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  simp [finRotate_apply, Fin.ext_iff, Fin.val_add, Fin.ofNat_eq_cast, Nat.add_mod]

/-- The cyclic successor of {lean}`i.succ` in {lean}`Fin (n + 1)` is the cyclic successor of
{lean}`i` in {lean}`Fin n`, read through the embedding {lean}`i.succ.succAbove` that skips
{lean}`i.succ`. -/
theorem finRotate_succ_eq_succ_succAbove {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.succ = i.succ.succAbove (finRotate n i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have := i.isLt
  ext
  simp only [succAbove]
  split_ifs <;> simp only [lt_def, val_castSucc, val_succ, coe_finRotate, Fin.ext_iff,
    val_last] at * <;> split_ifs at * <;> omega

/-- Away from {lean}`i`, the embedding {lean}`i.succ.succAbove : Fin n → Fin (n + 1)`, which skips
{lean}`i.succ`, commutes with the cyclic successors. -/
theorem finRotate_succ_succAbove_of_ne {n : ℕ} {i k : Fin n} (hk : k ≠ i) :
    finRotate (n + 1) (i.succ.succAbove k) = i.succ.succAbove (finRotate n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Ne, Fin.ext_iff] at hk
  have := k.isLt
  have := i.isLt
  ext
  simp only [succAbove]
  split_ifs <;> simp only [lt_def, val_castSucc, val_succ, coe_finRotate, Fin.ext_iff,
    val_last] at * <;> split_ifs at * <;> omega

/-- The cyclic successor of a non-last index {lean}`i.castSucc` of {lean}`Fin (n + 1)` is
{lean}`i.succ`. -/
theorem finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

/-- The inverse cyclic rotation sends {lean}`k.succ` to {lean}`k.castSucc`. -/
theorem finRotate_symm_succ {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc :=
  (finRotate _).symm_apply_eq.mpr (finRotate_castSucc k).symm

/-- The inverse cyclic rotation sends $`0` to {lean}`Fin.last m`. -/
theorem finRotate_symm_zero {m : ℕ} : (finRotate (m + 1)).symm 0 = last m :=
  (finRotate _).symm_apply_eq.mpr finRotate_last.symm

/-- Rotating a tuple of even length alternating between two entries swaps the two entries. -/
theorem ite_even_comp_finRotate_symm {α : Type*} {n : ℕ} (hn : Even n) (x y : α) :
    (fun k : Fin n ↦ if Even (k : ℕ) then x else y) ∘ (finRotate n).symm =
      fun k : Fin n ↦ if Even (k : ℕ) then y else x := by
  funext k
  cases n with
  | zero => exact k.elim0
  | succ n =>
    cases k using cases with
    | zero =>
      rw [Function.comp_apply, finRotate_symm_zero]
      simp [Nat.even_add_one.1 hn]
    | succ k =>
      rw [Function.comp_apply, finRotate_symm_succ]
      by_cases hk : Even (k : ℕ) <;> simp [hk, Nat.even_add_one]

/-- A position {lean}`p` of {lean}`Fin (n + 1)` cyclically adjacent to {lean}`p.succAbove i` is
{lean}`i.castSucc` or {lean}`i.succ`, or wraps around: {lean}`p` is last and {lean}`p.succAbove i`
is $`0`, or {lean}`p` is $`0` and {lean}`p.succAbove i` is last. -/
theorem succAbove_adjacent_cases {n : ℕ} {p : Fin (n + 1)} {i : Fin n}
    (h : finRotate (n + 1) p = p.succAbove i ∨ finRotate (n + 1) (p.succAbove i) = p) :
    p = i.castSucc ∨ p = i.succ ∨ (p = last n ∧ i.castSucc = 0) ∨ (p = 0 ∧ i.succ = last n) := by
  have hv := val_succAbove p i
  have := i.isLt
  simp only [Fin.ext_iff, coe_finRotate, val_last, val_zero, val_castSucc, val_succ] at h hv ⊢
  split_ifs at h hv <;> omega

/-- Away from the last position, the cyclic rotation of {lean}`Fin (n + 1)` is the successor. -/
theorem castSucc_finRotate_of_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ last n) :
    (finRotate (n + 1) i).castSucc = i.succ :=
  Fin.ext (by rw [val_succ, val_castSucc, coe_finRotate_of_ne_last hi])

/-- The position within its block of the index {lean}`finProdFinEquiv (b, i)` is {lean}`i`. -/
@[simp]
theorem modNat_finProdFinEquiv {m n : ℕ} (b : Fin m) (i : Fin n) :
    (finProdFinEquiv (b, i)).modNat = i := by
  simpa only [finProdFinEquiv_symm_apply] using
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (b, i))

/-- Rotating the positions of {lean}`m` consecutive blocks of length {lean}`n` cyclically by one
moves to the next position within the same block, and from the last position of a block to the first
position of the cyclically next block. -/
theorem finRotate_finProdFinEquiv {m n : ℕ} (b : Fin m) (i : Fin n) :
    finRotate (m * n) (finProdFinEquiv (b, i)) =
      finProdFinEquiv (if (i : ℕ) + 1 = n then finRotate m b else b, finRotate n i) := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨i, hi⟩ := i
  ext
  simp only [finProdFinEquiv_apply_val, coe_finRotate_eq_ite, apply_ite Fin.val]
  -- The position `i + n * b` is the last one of `Fin (m * n)` exactly when `i` is the last
  -- position of the last block `b`.
  have hlast : i + n * b + 1 = m * n ↔ i + 1 = n ∧ b + 1 = m := by
    refine ⟨fun h ↦ ?_, fun ⟨hi, hb⟩ ↦ by subst hi hb; ring⟩
    have hn : i + 1 = n := by
      by_contra hn
      have : i + 1 < n := by omega
      nlinarith [Nat.mul_le_mul_left n (Nat.succ_le_of_lt hb)]
    refine ⟨hn, ?_⟩
    subst hn
    nlinarith [Nat.mul_le_mul_left (i + 1) (Nat.succ_le_of_lt hb)]
  split_ifs with h₁ h₂ h₃ h₂ h₃
  · simp
  · exact absurd (hlast.1 h₁).2 h₃
  · exact absurd (hlast.1 h₁).1 h₂
  · exact absurd (hlast.2 ⟨h₂, h₃⟩) h₁
  · rw [Nat.mul_succ]
    omega
  · omega

/-- Away from the last position of a block, rotating the positions of consecutive blocks moves to
the next position of the same block. -/
theorem finRotate_finProdFinEquiv_of_ne_last {m n : ℕ} (b : Fin m) {i : Fin (n + 1)}
    (hi : i ≠ last n) :
    finRotate (m * (n + 1)) (finProdFinEquiv (b, i)) = finProdFinEquiv (b, finRotate _ i) := by
  rw [finRotate_finProdFinEquiv, ite_eq_right fun h ↦ hi (Fin.ext (by simp only [val_last]; omega))]

/-- Rotating the positions of consecutive blocks moves from the last position of a block to the
first position of the cyclically next block. -/
theorem finRotate_finProdFinEquiv_last {m n : ℕ} (b : Fin m) :
    finRotate (m * (n + 1)) (finProdFinEquiv (b, last n)) = finProdFinEquiv (finRotate m b, 0) := by
  rw [finRotate_finProdFinEquiv, ite_eq_left (by simp), finRotate_last]

/-- The transposition of the endpoints $`0` and {lean}`last n` of {lean}`Fin (n + 1)` sends the
successor of $`k < n` to the rotation of {lean}`k`. -/
theorem swap_zero_last_succ {n : ℕ} (k : Fin n) :
    Equiv.swap 0 (last n) k.succ = (finRotate n k).castSucc := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    rcases eq_or_ne k (last m) with rfl | hk
    · rw [succ_last, Equiv.swap_apply_right, finRotate_last, castSucc_zero]
    · rw [Equiv.swap_apply_of_ne_of_ne k.succ_ne_zero (by rwa [Ne, ← succ_last, succ_inj]),
        castSucc_finRotate_of_ne_last hk]

/-- The transposition of the endpoints $`0` and {lean}`last n` of {lean}`Fin (n + 1)` sends $`k < n`
to the successor of the inverse rotation of {lean}`k`. -/
theorem swap_zero_last_castSucc {n : ℕ} (k : Fin n) :
    Equiv.swap 0 (last n) k.castSucc = ((finRotate n).symm k).succ := by
  rw [Equiv.swap_apply_eq_iff, swap_zero_last_succ, Equiv.apply_symm_apply]

end Fin
