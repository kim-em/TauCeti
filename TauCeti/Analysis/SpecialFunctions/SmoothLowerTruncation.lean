/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Order.Interval.Set.UnorderedInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth lower truncation

For $`a < b` the smooth lower truncation {forward_lean}`TauCeti.smoothLowerTruncation a b` is at
least $`a` everywhere and equal to $`s` for $`s \ge b`; it keeps denominators such as
$`\|\nabla \psi\|^2` away from zero without changing them where they are already large. It is built
from Mathlib's smooth transition {name}`Real.smoothTransition`, and a smooth transition
$`a + (b - a) \tau(x)` from $`a` to $`b` lies between them.

## Main declarations

* {forward}`TauCeti.add_sub_mul_smoothTransition_mem_uIcc`: $`a + (b - a) \tau(x)` lies between $`a`
  and $`b`.
* {forward}`TauCeti.smoothLowerTruncation`: a smooth substitute for the truncation
  $`s \mapsto \max s a`, equal to $`a` on $`(-\infty, a]`, to $`s` on $`[b, \infty)`, and below $`b`
  on $`(-\infty, b)`.
* {forward}`TauCeti.smoothLowerTruncation_mem_uIcc`,
  {forward}`TauCeti.smoothLowerTruncation_mem_uIcc_of_div_le_one`: it lies between $`a` and $`s`,
  and up to the threshold between $`a` and $`b`.
* {forward}`TauCeti.smoothLowerTruncation_lt_iff`, {forward}`TauCeti.smoothLowerTruncation_eq_iff`:
  above $`b` its sublevel sets and levels are those of the identity.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- A smooth transition from {lean}`a` to {lean}`b`, $`a + (b - a) \tau(x)`, lies between {lean}`a`
and {lean}`b`. -/
theorem add_sub_mul_smoothTransition_mem_uIcc (a b x : ℝ) :
    a + (b - a) * Real.smoothTransition x ∈ uIcc a b := by
  have h₀ := Real.smoothTransition.nonneg x
  have h₁ := Real.smoothTransition.le_one x
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- The *smooth lower truncation* $`a + \tau((s - a) / (b - a)) (s - a)` between the levels
{lean}`a` and {lean}`b`, for the smooth transition $`\tau` from $`0` to $`1`: a smooth substitute
for the truncation $`s \mapsto \max s a`. For $`a < b` it is the constant {lean}`a` on
$`(-\infty, a]` ({forward}`TauCeti.smoothLowerTruncation_of_le_left`), the identity on
$`[b, \infty)` ({forward}`TauCeti.smoothLowerTruncation_of_right_le`) and below {lean}`b` on
$`(-\infty, b)` ({forward}`TauCeti.smoothLowerTruncation_lt_of_lt`). It is at least {lean}`a`
everywhere ({forward}`TauCeti.le_smoothLowerTruncation`) and at most {lean}`s` on $`[a, \infty)`
({forward}`TauCeti.smoothLowerTruncation_le_self`). -/
def smoothLowerTruncation (a b s : ℝ) : ℝ :=
  a + Real.smoothTransition ((s - a) / (b - a)) * (s - a)

/-- Unfolding lemma for {name}`TauCeti.smoothLowerTruncation`. -/
theorem smoothLowerTruncation_def (a b s : ℝ) :
    smoothLowerTruncation a b s = a + Real.smoothTransition ((s - a) / (b - a)) * (s - a) :=
  (rfl)

/-- The smooth lower truncation is smooth. -/
theorem contDiff_smoothLowerTruncation (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothLowerTruncation a b) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

/-- The smooth lower truncation is the constant {lean}`a` where $`(s - a) / (b - a) \le 0`, that is
on the side of {lean}`a` away from {lean}`b`. -/
theorem smoothLowerTruncation_of_div_nonpos {a b s : ℝ} (h : (s - a) / (b - a) ≤ 0) :
    smoothLowerTruncation a b s = a := by
  rw [smoothLowerTruncation_def, Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]

/-- The smooth lower truncation is the identity where $`1 \le (s - a) / (b - a)`, that is beyond
{lean}`b` on the side away from {lean}`a`. -/
theorem smoothLowerTruncation_of_one_le_div {a b s : ℝ} (h : 1 ≤ (s - a) / (b - a)) :
    smoothLowerTruncation a b s = s := by
  rw [smoothLowerTruncation_def, Real.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]

/-- The smooth lower truncation is the constant {lean}`a` on $`(-\infty, a]`. -/
theorem smoothLowerTruncation_of_le_left {a b s : ℝ} (hab : a ≤ b) (hs : s ≤ a) :
    smoothLowerTruncation a b s = a :=
  smoothLowerTruncation_of_div_nonpos (div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩))

/-- The smooth lower truncation is the identity on $`[b, \infty)`. -/
theorem smoothLowerTruncation_of_right_le {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    smoothLowerTruncation a b s = s :=
  smoothLowerTruncation_of_one_le_div ((one_le_div (sub_pos.2 hab)).2 (by linarith))

/-- The smooth lower truncation lies between {lean}`a` and {lean}`s`. -/
theorem smoothLowerTruncation_mem_uIcc (a b s : ℝ) : smoothLowerTruncation a b s ∈ uIcc a s := by
  rw [smoothLowerTruncation_def, mul_comm]
  exact add_sub_mul_smoothTransition_mem_uIcc a s _

/-- Up to the threshold, where $`(s - a) / (b - a) \le 1`, the smooth lower truncation lies between
{lean}`a` and {lean}`b`. -/
theorem smoothLowerTruncation_mem_uIcc_of_div_le_one {a b s : ℝ} (h : (s - a) / (b - a) ≤ 1) :
    smoothLowerTruncation a b s ∈ uIcc a b := by
  set t := (s - a) / (b - a) with htdef
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothLowerTruncation_of_div_nonpos ht]
    exact left_mem_uIcc
  -- Here `s - a = (b - a) t` with `0 < t ≤ 1`, so `τ(t) t ∈ [0, 1]`.
  have hs : s - a = (b - a) * t := (mul_div_cancel₀ _ fun h0 ↦ by simp [t, h0] at ht).symm
  have h₀ := mul_nonneg (Real.smoothTransition.nonneg t) ht.le
  have h₁ := (mul_le_of_le_one_left ht.le (Real.smoothTransition.le_one t)).trans h
  rw [smoothLowerTruncation_def, ← htdef, hs]
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab]
    constructor <;> nlinarith
  · rw [uIcc_of_ge hab]
    constructor <;> nlinarith

/-- The smooth lower truncation is at least {lean}`a`. -/
theorem le_smoothLowerTruncation {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    a ≤ smoothLowerTruncation a b s := by
  rcases le_or_gt s a with hsa | hsa
  · rw [smoothLowerTruncation_of_le_left hab hsa]
  · rw [smoothLowerTruncation_def, le_add_iff_nonneg_right]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hsa.le)

/-- The smooth lower truncation is at most the identity on $`[a, \infty)`. -/
theorem smoothLowerTruncation_le_self {a b s : ℝ} (hs : a ≤ s) :
    smoothLowerTruncation a b s ≤ s := by
  have := mul_le_of_le_one_left (sub_nonneg.2 hs)
    (Real.smoothTransition.le_one ((s - a) / (b - a)))
  rw [smoothLowerTruncation_def]
  linarith

/-- The smooth lower truncation is below {lean}`b` on $`(-\infty, b)`. -/
theorem smoothLowerTruncation_lt_of_lt {a b s : ℝ} (hab : a < b) (hs : s < b) :
    smoothLowerTruncation a b s < b := by
  rcases le_or_gt s a with hsa | hsa
  · rw [smoothLowerTruncation_of_le_left hab.le hsa]
    exact hab
  · exact (smoothLowerTruncation_le_self hsa.le).trans_lt hs

/-- Above {lean}`b`, the sublevel sets of the smooth lower truncation are those of the identity. -/
theorem smoothLowerTruncation_lt_iff {a b c s : ℝ} (hab : a < b) (hc : b ≤ c) :
    smoothLowerTruncation a b s < c ↔ s < c := by
  rcases le_or_gt b s with hs | hs
  · rw [smoothLowerTruncation_of_right_le hab hs]
  · exact ⟨fun _ ↦ hs.trans_le hc, fun _ ↦ (smoothLowerTruncation_lt_of_lt hab hs).trans_le hc⟩

/-- Above {lean}`b`, the levels of the smooth lower truncation are those of the identity. -/
theorem smoothLowerTruncation_eq_iff {a b c s : ℝ} (hab : a < b) (hc : b ≤ c) :
    smoothLowerTruncation a b s = c ↔ s = c := by
  rcases le_or_gt b s with hs | hs
  · rw [smoothLowerTruncation_of_right_le hab hs]
  · exact ⟨fun h ↦ absurd h ((smoothLowerTruncation_lt_of_lt hab hs).trans_le hc).ne,
      fun h ↦ absurd h (hs.trans_le hc).ne⟩

end TauCeti
