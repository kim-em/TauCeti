/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dyadic nonnegative rationals and floor approximations

For each level $`n : \mathbb{N}`, the dyadic nonnegative rationals $`k / 2^n : \mathbb{Q}\ge0` form
a nested grid of mesh $`2^{-n}` on $`\mathbb{R}\ge0`. Every $`t : \mathbb{R}\ge0` is approximated
from below by {forward_lean (ns := TauCeti)}`approxDyadicNNRat n t = ⌊(t : ℝ) * 2 ^ n⌋₊ / 2 ^ n` and
strictly from above by {forward_lean (ns := TauCeti)}`dyadicNNRat n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1)`, each
within $`2^{-n}` of $`t`, and the downward approximants converge to $`t` as $`n \to \infty`.

## Main definitions and results

* {forward}`TauCeti.dyadicNNRat`: the $`k`-th level-$`n` dyadic nonnegative rational
  $`k / 2^n : \mathbb{Q}\ge0`, with {forward}`TauCeti.dyadicNNRat_strictMono` and
  {forward}`TauCeti.dyadicNNRat_add`.
* {forward}`TauCeti.strictMono_coe_dyadicNNRat`: the coerced level-$`n` dyadic grid
  $`k \mapsto (\operatorname{dyadicNNRat}(n, k) : \mathbb{R}\ge0)` is strictly increasing.
* {forward}`TauCeti.dyadicNNRat_double` and {forward}`TauCeti.dyadicNNRat_scale`: nesting identities
  across dyadic levels.
* {forward}`TauCeti.dist_dyadicNNRat_succ` and {forward}`TauCeti.edist_dyadicNNRat_succ`: adjacent
  dyadic grid points at level $`n` are at distance $`2^{-n}`.
* {forward}`TauCeti.approxDyadicNNRat`: downward level-$`n` dyadic floor approximation of
  $`t : \mathbb{R}\ge0` in $`\mathbb{Q}\ge0`.
* {forward}`TauCeti.coe_approxDyadicNNRat_le`, {forward}`TauCeti.lt_coe_dyadicNNRat_floor_add_one`,
  {forward}`TauCeti.coe_dyadicNNRat_floor_add_one_sub_le`,
  {forward}`TauCeti.dist_approxDyadicNNRat_le`, {forward}`TauCeti.edist_approxDyadicNNRat_le`,
  {forward}`TauCeti.tendsto_approxDyadicNNRat`, and
  {forward}`TauCeti.tendsto_approxDyadicNNRat_apply_of_continuousAt`: bracketing, error bounds, and
  convergence of {forward_lean (ns := TauCeti)}`approxDyadicNNRat n t` to $`t` and through functions
  continuous at $`t` on {forward_lean (ns := TauCeti)}`Set.Iic (T : NNReal)`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- The {lean}`k`-th dyadic nonnegative rational $`k / 2^n` at scale $`2^{-n}`. -/
def dyadicNNRat (n k : ℕ) : ℚ≥0 := (k : ℚ≥0) / 2 ^ n

/-- Definitional unfolding of {name}`dyadicNNRat`. -/
theorem dyadicNNRat_def (n k : ℕ) : dyadicNNRat n k = (k : ℚ≥0) / 2 ^ n := (rfl)

/-- The $`0`-th dyadic rational at any level is $`0`. -/
@[simp]
theorem dyadicNNRat_zero (n : ℕ) : dyadicNNRat n 0 = 0 := by
  simp [dyadicNNRat_def]

/-- Level-$`0` dyadic rationals are the natural numbers. -/
@[simp]
theorem dyadicNNRat_zero_left (k : ℕ) : dyadicNNRat 0 k = k := by
  simp [dyadicNNRat_def]

/-- At each level {lean}`n`, {lean}`dyadicNNRat n` is strictly increasing in its index. -/
theorem dyadicNNRat_strictMono (n : ℕ) : StrictMono (dyadicNNRat n) := fun _ _ hk ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) (by positivity)

/-- {lean}`dyadicNNRat n` is additive in the numerator index. -/
theorem dyadicNNRat_add (n k i : ℕ) :
    dyadicNNRat n (k + i) = dyadicNNRat n k + dyadicNNRat n i := by
  rw [dyadicNNRat_def, dyadicNNRat_def, dyadicNNRat_def, Nat.cast_add, add_div]

/-- Coercion of {lean}`dyadicNNRat n k` to $`\mathbb{R}\ge0`. -/
@[simp]
theorem coe_dyadicNNRat (n k : ℕ) : (dyadicNNRat n k : ℝ≥0) = (k : ℝ≥0) / 2 ^ n := by
  simp [dyadicNNRat_def]

/-- The coerced level-{lean}`n` dyadic grid {lean}`fun k ↦ (dyadicNNRat n k : ℝ≥0)` is strictly
increasing. -/
theorem strictMono_coe_dyadicNNRat (n : ℕ) :
    StrictMono (fun k ↦ (dyadicNNRat n k : ℝ≥0)) :=
  fun _ _ hij ↦ by
    simpa only [coe_dyadicNNRat] using
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

/-- A level-{lean}`n` dyadic rational lies in $`[0, N]` if and only if its numerator is at most
$`N \cdot 2^n`. -/
theorem coe_dyadicNNRat_le_natCast_iff {N n k : ℕ} :
    (dyadicNNRat n k : ℝ≥0) ≤ N ↔ k ≤ N * 2 ^ n := by
  rw [coe_dyadicNNRat, div_le_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n)]
  exact_mod_cast Iff.rfl

/-- Doubling the index and increasing the level by one preserves a dyadic rational. -/
theorem dyadicNNRat_double (n k : ℕ) :
    dyadicNNRat (n + 1) (2 * k) = dyadicNNRat n k := by
  rw [dyadicNNRat_def, dyadicNNRat_def]
  push_cast
  rw [pow_succ', mul_div_mul_left _ _ (two_ne_zero' ℚ≥0)]

/-- Refining a dyadic rational by {lean}`d` levels multiplies its index by $`2^d`. -/
theorem dyadicNNRat_scale (n d k : ℕ) :
    dyadicNNRat (n + d) (k * 2 ^ d) = dyadicNNRat n k := by
  rw [dyadicNNRat_def, dyadicNNRat_def]
  push_cast
  rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero d (two_ne_zero' ℚ≥0))]

/-- Adjacent level-{lean}`n` dyadic rationals are at distance $`2^{-n}`. -/
theorem dist_dyadicNNRat_succ (n k : ℕ) :
    dist (dyadicNNRat n k : ℝ≥0) (dyadicNNRat n (k + 1) : ℝ≥0) = (2 : ℝ)⁻¹ ^ n := by
  rw [NNReal.dist_eq, coe_dyadicNNRat, coe_dyadicNNRat, inv_pow]
  push_cast
  have hle : (k : ℝ) / 2 ^ n ≤ ((k : ℝ) + 1) / 2 ^ n := by gcongr; linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  ring

/-- Adjacent level-{lean}`n` dyadic rationals are at extended distance $`2^{-n}`. -/
theorem edist_dyadicNNRat_succ (n k : ℕ) :
    edist (dyadicNNRat n k : ℝ≥0) (dyadicNNRat n (k + 1) : ℝ≥0) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [edist_dist, dist_dyadicNNRat_succ, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- Downward floor approximation of $`t : \mathbb{R}\ge0` on the level-{lean}`n` dyadic grid in
$`\mathbb{Q}\ge0`. -/
noncomputable def approxDyadicNNRat (n : ℕ) (t : ℝ≥0) : ℚ≥0 :=
  dyadicNNRat n ⌊(t : ℝ) * 2 ^ n⌋₊

/-- Definitional unfolding of {name}`approxDyadicNNRat`. -/
theorem approxDyadicNNRat_def (n : ℕ) (t : ℝ≥0) :
    approxDyadicNNRat n t = dyadicNNRat n ⌊(t : ℝ) * 2 ^ n⌋₊ := (rfl)

/-- The downward dyadic floor approximation of {lean}`t` does not exceed {lean}`t`. -/
theorem coe_approxDyadicNNRat_le (n : ℕ) (t : ℝ≥0) :
    (approxDyadicNNRat n t : ℝ≥0) ≤ t := by
  rw [← NNReal.coe_le_coe, approxDyadicNNRat_def, coe_dyadicNNRat]
  push_cast
  exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))

/-- The successor of the floor index $`\lfloor(t : \mathbb{R}) \cdot 2^n\rfloor_+` gives a
level-{lean}`n` dyadic rational strictly above {lean}`t`. -/
theorem lt_coe_dyadicNNRat_floor_add_one (n : ℕ) (t : ℝ≥0) :
    t < (dyadicNNRat n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1) : ℝ≥0) := by
  rw [← NNReal.coe_lt_coe, coe_dyadicNNRat]
  push_cast
  exact (lt_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one _)

/-- The upper bracketing level-{lean}`n` dyadic rational
{lean}`dyadicNNRat n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1)` lies within $`2^{-n}` of {lean}`t`. -/
theorem coe_dyadicNNRat_floor_add_one_sub_le (n : ℕ) (t : ℝ≥0) :
    (dyadicNNRat n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1) : ℝ≥0) - t ≤ 2⁻¹ ^ n :=
  (tsub_le_tsub_left (coe_approxDyadicNNRat_le n t) _).trans_eq
    (by simp [approxDyadicNNRat_def, dyadicNNRat_add, inv_pow])

/-- The downward level-{lean}`n` dyadic floor approximation is within $`2^{-n}` of {lean}`t`. -/
theorem dist_approxDyadicNNRat_le (n : ℕ) (t : ℝ≥0) :
    dist (approxDyadicNNRat n t : ℝ≥0) t ≤ (2 : ℝ)⁻¹ ^ n := by
  rw [NNReal.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (coe_approxDyadicNNRat_le n t))),
    approxDyadicNNRat_def, coe_dyadicNNRat, inv_pow]
  push_cast
  have hdiv : (t : ℝ) < ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) + 1) / 2 ^ n :=
    (lt_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one _)
  linarith [add_div (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) 1 ((2 : ℝ) ^ n), one_div ((2 : ℝ) ^ n)]

/-- The downward level-{lean}`n` dyadic floor approximation is within extended distance $`2^{-n}` of
{lean}`t`. -/
theorem edist_approxDyadicNNRat_le (n : ℕ) (t : ℝ≥0) :
    edist (approxDyadicNNRat n t : ℝ≥0) t ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [edist_dist]
  calc ENNReal.ofReal (dist (approxDyadicNNRat n t : ℝ≥0) t)
      ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := ENNReal.ofReal_le_ofReal (dist_approxDyadicNNRat_le n t)
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]

/-- Downward dyadic floor approximations converge to every $`t : \mathbb{R}\ge0`. -/
theorem tendsto_approxDyadicNNRat (t : ℝ≥0) :
    Tendsto (fun n ↦ (approxDyadicNNRat n t : ℝ≥0)) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  convert (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) using 1
  ext n
  simp [approxDyadicNNRat_def]

/-- If {lean}`g : Iic T → E` is continuous at {lean}`t` and agrees with $`f : \mathbb{Q}\ge0 \to E`
on dyadic rationals in $`[0, T]`, then {lean}`fun n ↦ f (approxDyadicNNRat n t.1)` converges to
{lean}`g t`. -/
theorem tendsto_approxDyadicNNRat_apply_of_continuousAt {E : Type*} [TopologicalSpace E]
    {T : ℝ≥0} {f : ℚ≥0 → E} {g : Iic T → E} {t : Iic T} (hg : ContinuousAt g t)
    (hg_dyad : ∀ n k (hk : (dyadicNNRat n k : ℝ≥0) ≤ T),
      g ⟨(dyadicNNRat n k : ℝ≥0), hk⟩ = f (dyadicNNRat n k)) :
    Tendsto (fun n ↦ f (approxDyadicNNRat n t.val)) atTop (𝓝 (g t)) := by
  have hconv : Tendsto (fun n ↦ (⟨(approxDyadicNNRat n t.val : ℝ≥0),
      (coe_approxDyadicNNRat_le n t.val).trans t.property⟩ : Iic T)) atTop (𝓝 t) :=
    tendsto_subtype_rng.2 (tendsto_approxDyadicNNRat t.val)
  refine (hg.tendsto.comp hconv).congr fun n ↦ ?_
  simp only [Function.comp_apply, approxDyadicNNRat_def]
  exact hg_dyad n ⌊(t.val : ℝ) * 2 ^ n⌋₊ ((coe_approxDyadicNNRat_le n t.val).trans t.property)

end TauCeti
