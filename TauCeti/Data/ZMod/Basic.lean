/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about {name}`ZMod`

* {forward}`ZMod.zero_ne_one'`: the residues $`0` and $`1` modulo $`m + 2` are distinct, without a
  {forward_lean}`Fact (1 < m + 2)` instance in context. It names the pair of distinct indices
  $`0, 1` of {forward_lean}`ZMod (m + 2)` inside statements, such as the transvection $`x_{01}` of a
  matrix group indexed by {forward_lean}`ZMod (m + 2)`.
* {forward}`ZMod.sub_one_ne_add_one`: modulo $`n > 2` the two neighbours $`i - 1` and $`i + 1` of a
  residue are distinct, as needed for consecutive indices of a cycle of length at least three.
* {forward}`ZMod.val_sub_eq_ite`: the representative of a difference in terms of its two operands,
  accounting for wraparound at zero.
* {forward}`ZMod.sign_addRight_one`: the shift $`i \mapsto i + 1` of {forward_lean}`ZMod n` is a
  cycle of length $`n`, so its sign is $`(-1)^{n - 1}`. Mathlib computes this sign only for
  {forward_lean}`finRotate n` on {forward_lean}`Fin n` ({name}`sign_finRotate`); the proof
  transports that along {name}`ZMod.finEquiv`.
* {forward}`ZMod.sub_one_nsmul_eq_neg`: $`(n - 1) \cdot i = -i` in {forward_lean}`ZMod n` for
  $`n \ne 0`, the form in which inversion in a cyclic group of order $`n` is the $`(n - 1)`-st
  power.
* {forward}`ZMod.sum_eq_zero_of_forall_neg_mem`: for odd $`n`, a finite set of residues modulo $`n`
  that is stable under negation sums to zero, since its sum is its own negative and $`2` is
  invertible.
* {forward}`ZMod.val_add_cases`: the representative of $`a + b` in $`[0, n)` is
  $`\operatorname{val}(a) + \operatorname{val}(b)`, reduced once by $`n` when that sum reaches $`n`.
  It packages {name}`ZMod.val_add_of_lt` and {name}`ZMod.val_add_val_of_le` as one disjunction of
  linear facts, the form {tactic}`omega` uses for residues with a variable modulus.
* {forward}`ZMod.val_neg_of_val_ne_zero`, {forward}`ZMod.val_neg_one_eq_sub_one`: the representative
  of $`-a` is {forward_lean}`n - (a : ZMod n).val` when $`\operatorname{val}(a) \ne 0`, and that
  of $`-1` is $`n - 1`. They restate {name}`ZMod.val_neg_of_ne_zero` and {name}`ZMod.val_neg_one`
  with a hypothesis on the representative instead of a {forward_lean}`NeZero (a : ZMod n)`
  instance, and for any modulus $`n \ne 0` instead of one written {name}`Nat.succ` of $`m`.
* {forward}`ZMod.val_add_one_of_lt`: the representative of $`a + 1` is $`\operatorname{val}(a) + 1`
  below the modulus.
* {forward}`ZMod.natCast_sub_one_add_one`: {forward_lean}`((n - 1 : ℕ) : ZMod n) + 1 = 0` for
  $`0 < n`, the wraparound step from the last residue to $`0` with the last residue written as a
  cast from $`\mathbb{N}`.
-/

public section

namespace ZMod

/-- The residues $`0` and $`1` modulo $`m + 2` are distinct. -/
theorem zero_ne_one' (m : ℕ) : (0 : ZMod (m + 2)) ≠ 1 := by
  have : Fact (1 < m + 2) := ⟨by omega⟩
  exact zero_ne_one

/-- Modulo $`n > 2`, the two neighbours $`i - 1` and $`i + 1` of a residue are distinct. -/
theorem sub_one_ne_add_one {n : ℕ} [Fact (2 < n)] (i : ZMod n) : i - 1 ≠ i + 1 :=
  fun h => neg_one_ne_one (add_left_cancel (a := i) ((sub_eq_add_neg i 1).symm.trans h))

/-- The representative of subtraction wraps around exactly when the subtrahend's
representative is larger. -/
theorem val_sub_eq_ite {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    -- At a successor modulus, `ZMod` uses `Fin` subtraction and `val` is `Fin.val`.
    split_ifs with h
    · exact Fin.coe_sub_iff_le.mpr h
    · exact Fin.coe_sub_iff_lt.mpr (not_le.mp h)

/-- The shift $`i \mapsto i + 1` of {lean}`ZMod n` is a cycle of length {lean}`n`, so its sign is
$`(-1)^{n - 1}`. -/
theorem sign_addRight_one (n : ℕ) [NeZero n] :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1) ^ (n - 1) := by
  have h : (ZMod.finEquiv n).toEquiv.permCongr (finRotate n) = Equiv.addRight 1 := by
    ext i
    simp [Equiv.permCongr_apply, finRotate_apply]
  rw [← h, Equiv.Perm.sign_permCongr, sign_finRotate]

/-- $`(n - 1) \cdot i = -i` in {lean}`ZMod n` for $`n \ne 0`: negation is the $`(n - 1)`-st
multiple. -/
theorem sub_one_nsmul_eq_neg {n : ℕ} [NeZero n] (i : ZMod n) : (n - 1) • i = -i := by
  rw [nsmul_eq_mul, Nat.cast_sub NeZero.one_le, natCast_self, Nat.cast_one, zero_sub, neg_one_mul]

/-- For odd {lean}`n`, a finite set of residues modulo {lean}`n` that is stable under
$`x \mapsto -x` sums to zero: the sum is its own negative, and $`x + x = 0` forces $`x = 0` modulo
an odd number. -/
theorem sum_eq_zero_of_forall_neg_mem {n : ℕ} (hn : Odd n) {s : Finset (ZMod n)}
    (hs : ∀ x ∈ s, -x ∈ s) : ∑ x ∈ s, x = 0 := by
  have h : ∑ x ∈ s, x = ∑ x ∈ s, -x :=
    Finset.sum_nbij' (fun x ↦ -x) (fun x ↦ -x) hs hs (by simp) (by simp) (by simp)
  rw [Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero] at h
  exact (add_self_eq_zero_iff_eq_zero hn).1 h

/-- The representative of $`a + b` is {lean}`a.val + b.val`, reduced once by {lean}`n` when that sum
reaches {lean}`n`. -/
theorem val_add_cases {n : ℕ} [NeZero n] (a b : ZMod n) :
    ((a + b).val = a.val + b.val ∧ a.val + b.val < n) ∨
      ((a + b).val + n = a.val + b.val ∧ n ≤ a.val + b.val) := by
  rcases lt_or_ge (a.val + b.val) n with h | h
  · exact .inl ⟨val_add_of_lt h, h⟩
  · exact .inr ⟨(val_add_val_of_le h).symm, h⟩

/-- The representative of $`-a` is {lean}`n - a.val` when {lean}`a` has nonzero representative. -/
theorem val_neg_of_val_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a.val ≠ 0) :
    (-a).val = n - a.val :=
  have : NeZero a := ⟨fun h ↦ ha (by rw [h, val_zero])⟩
  val_neg_of_ne_zero a

/-- The representative of $`-1` is $`n - 1`. -/
theorem val_neg_one_eq_sub_one {n : ℕ} [NeZero n] : (-1 : ZMod n).val = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact val_neg_one m

/-- The representative of $`a + 1` is {lean}`a.val + 1` when this does not reach {lean}`n`; this is
the {name}`ZMod` form of {name}`Fin.val_add_one_of_lt'`. -/
theorem val_add_one_of_lt {n : ℕ} {a : ZMod n} (h : a.val + 1 < n) : (a + 1).val = a.val + 1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  rw [val_add_of_lt (by rwa [val_one]), val_one]

/-- For $`0 < n`, the cast of $`n - 1` into {lean}`ZMod n` is followed by $`0`. -/
theorem natCast_sub_one_add_one {n : ℕ} (hn : 0 < n) : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hn, natCast_self]

end ZMod
