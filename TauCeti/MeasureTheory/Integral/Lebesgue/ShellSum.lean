/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric and dyadic shell summation for Lebesgue integrals

When the support of a function $`f : \alpha \to \mathbb{R}\ge0\infty` is covered by a countable
family of shells $`S(i)` ($`i : \mathbb{N}`) on which the restricted Lebesgue integral decays
geometrically, the global integral is bounded by the geometric series times the common envelope:

* {forward}`TauCeti.mul_lintegral_le_of_shells`: if
  $`\operatorname{support}(f) \subseteq \bigcup_i S(i)` and
  $`c \cdot \int^-_{x \in S(i)} f(x)\,\partial\mu \le r^i \cdot B` for all $`i : \mathbb{N}`, then
  $`c \cdot \int^- f(x)\,\partial\mu \le (1 - r)^{-1} \cdot B`.
* {forward}`TauCeti.lintegral_le_of_shells`: the $`c = 1` case.
* {forward}`TauCeti.mul_lintegral_le_of_dyadic_shells`: the dyadic case $`r = 2^{-1}`, giving
  $`c \cdot \int^- f(x)\,\partial\mu \le 2 \cdot B`.
* {forward}`TauCeti.lintegral_le_of_dyadic_shells`: the $`c = 1`, dyadic case
  $`\int^- f(x)\,\partial\mu \le 2 \cdot B`.

## Provenance

Adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]), file
[src/New/Spanning/Frames/Shells.lean][Shells], declaration
the source's shell-summation lemma for gauges, abstracted from PlaceData/Gauge to an arbitrary
measure space $`(\alpha, \mu)` and arbitrary geometric ratio $`r : \mathbb{R}\ge0\infty`. The
statements and proofs are adapted from Tau Ceti PR #47747 by weiwensangsang.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Shells]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Shells.lean
-/

public section

namespace TauCeti

open MeasureTheory ENNReal

/-- If {lean}`f.support ⊆ ⋃ i, S i` and
$`c \cdot \int^-_{x \in S(i)} f(x)\,\partial\mu \le r^i \cdot B` for every $`i : \mathbb{N}`, then
{lean}`c * ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B`. -/
theorem mul_lintegral_le_of_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {c r B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, c * ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B) :
    c * ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B := by
  calc c * ∫⁻ x, f x ∂μ
      = c * ∫⁻ x in ⋃ i, S i, f x ∂μ := by
        rw [setLIntegral_eq_of_support_subset h_cover]
    _ ≤ c * ∑' i : ℕ, ∫⁻ x in S i, f x ∂μ :=
        mul_le_mul_right (lintegral_iUnion_le S f) c
    _ = ∑' i : ℕ, c * ∫⁻ x in S i, f x ∂μ := (ENNReal.tsum_mul_left).symm
    _ ≤ ∑' i : ℕ, r ^ i * B := tsum_le_tsum h_shell
    _ = (∑' i : ℕ, r ^ i) * B := ENNReal.tsum_mul_right
    _ = (1 - r)⁻¹ * B := by rw [ENNReal.tsum_geometric]

/-- If {lean}`f.support ⊆ ⋃ i, S i` and {lean}`∀ i, ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B` for every
$`i : \mathbb{N}`, then {lean}`∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B`. -/
theorem lintegral_le_of_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {r B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B) :
    ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B := by
  simpa using mul_lintegral_le_of_shells (c := 1) h_cover (by simpa using h_shell)

/-- Dyadic shell summation: if {lean}`f.support ⊆ ⋃ i, S i` and
{lean}`∀ i, c * ∫⁻ x in S i, f x ∂μ ≤ (2 ^ i)⁻¹ * B` for every $`i : \mathbb{N}`, then
{lean}`c * ∫⁻ x, f x ∂μ ≤ 2 * B`. -/
theorem mul_lintegral_le_of_dyadic_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {c B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, c * ∫⁻ x in S i, f x ∂μ ≤ ((2 : ℝ≥0∞) ^ i)⁻¹ * B) :
    c * ∫⁻ x, f x ∂μ ≤ 2 * B := by
  have h_inv : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by rw [ENNReal.one_sub_inv_two, inv_inv]
  rw [← h_inv]
  refine mul_lintegral_le_of_shells h_cover fun i ↦ ?_
  simpa [ENNReal.inv_pow] using h_shell i

/-- Dyadic shell summation: if {lean}`f.support ⊆ ⋃ i, S i` and
{lean}`∀ i, ∫⁻ x in S i, f x ∂μ ≤ (2 ^ i)⁻¹ * B` for every $`i : \mathbb{N}`, then
{lean}`∫⁻ x, f x ∂μ ≤ 2 * B`. -/
theorem lintegral_le_of_dyadic_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, ∫⁻ x in S i, f x ∂μ ≤ ((2 : ℝ≥0∞) ^ i)⁻¹ * B) :
    ∫⁻ x, f x ∂μ ≤ 2 * B := by
  simpa using mul_lintegral_le_of_dyadic_shells (c := 1) h_cover (by simpa using h_shell)

end TauCeti
