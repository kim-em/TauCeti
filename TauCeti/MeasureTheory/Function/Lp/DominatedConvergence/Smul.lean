/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded multipliers of $`L^p`-convergent sequences

For $`1 \le q < \infty`, let scalar functions $`c n`, almost everywhere bounded by a common
constant, converge almost everywhere to $`c_0`, and let $`f n \to f_0` in the $`L^p` seminorm with
$`f_0 \in L^p`. Then $`c n \cdot f n \to c_0 \cdot f_0` in the $`L^p` seminorm. The error splits as
$`c n \cdot (f n - f_0)`, which is small since the $`c n` are bounded, plus
$`(c n - c_0) \cdot f_0`, which tends to $`0` by dominated convergence
({name}`TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto`).

## Main results

* {forward}`TauCeti.tendsto_eLpNorm_smul_sub_smul_of_ae_tendsto`: $`c n \cdot f n \to c_0 \cdot f_0`
  in $`L^p`.
* {forward}`TauCeti.tendsto_eLpNorm_sum_smul_sub_smul_of_ae_tendsto`: the same for finite sums
  $`\sum_i c n i \cdot f n i`.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal Topology

variable {α 𝕜 F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {q : ℝ≥0∞}

/-- *Bounded multipliers of an $`L^p`-convergent sequence.* For $`1 \le q < \infty`, if the scalar
functions $`c n` are almost everywhere bounded by {lean}`C` and converge almost everywhere to
{lean}`c₀`, and $`f n \to f_0` in the $`L^p` seminorm with $`f_0 \in L^p`, then
$`c n \cdot f n \to c_0 \cdot f_0` in the $`L^p` seminorm. -/
theorem tendsto_eLpNorm_smul_sub_smul_of_ae_tendsto (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    {c : ℕ → α → 𝕜} {c₀ : α → 𝕜} (hc : ∀ n, AEStronglyMeasurable (c n) μ) {C : ℝ}
    (hcC : ∀ n, ∀ᵐ x ∂μ, ‖c n x‖ ≤ C) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n x) atTop (𝓝 (c₀ x)))
    {f : ℕ → α → F} {f₀ : α → F} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hf₀ : MemLp f₀ q μ)
    (hff₀ : Tendsto (fun n ↦ eLpNorm (f n - f₀) q μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ c n x • f n x) - fun x ↦ c₀ x • f₀ x) q μ) atTop
      (𝓝 0) := by
  -- `c n • (f n - f₀)` is at most `C` times `f n - f₀`
  have h₁ : Tendsto (fun n ↦ eLpNorm (fun x ↦ c n x • (f n x - f₀ x)) q μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hff₀ (Or.inr ENNReal.ofReal_ne_top))
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f n - f₀) (c := C)
        ((hc n).smul ((hf n).sub hf₀.aestronglyMeasurable)) ?_ q
    filter_upwards [hcC n] with x hx
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  -- `(c n - c₀) • f₀ → 0` by dominated convergence, with the bound `(C + C) ‖f₀‖`
  have h₂ : Tendsto (fun n ↦ eLpNorm ((fun x ↦ c n x • f₀ x) - fun x ↦ c₀ x • f₀ x) q μ) atTop
      (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto hq
      (.of_forall fun n ↦ (hc n).smul hf₀.aestronglyMeasurable) (hf₀.norm.const_mul (C + C))
      (C := 1) (.of_forall fun n ↦ ?_)
      (hlim.mono fun x hx ↦ hx.smul_const (f₀ x))
    filter_upwards [ae_norm_sub_le_of_ae_tendsto hcC hlim n] with x hx
    have h : ‖c n x • f₀ x - c₀ x • f₀ x‖ ≤ ‖(C + C) * ‖f₀ x‖‖ := by
      rw [← sub_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (Real.le_norm_self _)
    simpa using eNorm_le_iff_norm_le.2 h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h₁.add h₂) (fun _ ↦ zero_le) fun n ↦ ?_
  have hsplit : ((fun x ↦ c n x • f n x) - fun x ↦ c₀ x • f₀ x) =
      (fun x ↦ c n x • (f n x - f₀ x)) + ((fun x ↦ c n x • f₀ x) - fun x ↦ c₀ x • f₀ x) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, smul_sub]
    abel
  rw [hsplit]
  exact eLpNorm_add_le hq1

/-- *Finite sums with bounded multipliers.* For $`1 \le q < \infty`, if for each $`i \in s` the
scalar functions $`c n i` are almost everywhere bounded by {lean}`C` and converge almost everywhere
to $`c_0 i`, and $`f n i \to f_0 i` in the $`L^p` seminorm with $`f_0 i \in L^p`, then
$`\sum_i c n i \cdot f n i \to \sum_i c_0 i \cdot f_0 i` in the $`L^p` seminorm. -/
theorem tendsto_eLpNorm_sum_smul_sub_smul_of_ae_tendsto {ι : Type*} (s : Finset ι)
    (hq1 : 1 ≤ q) (hq : q ≠ ∞) {c : ℕ → ι → α → 𝕜} {c₀ : ι → α → 𝕜}
    (hc : ∀ n, ∀ i ∈ s, AEStronglyMeasurable (c n i) μ) {C : ℝ}
    (hcC : ∀ n, ∀ i ∈ s, ∀ᵐ x ∂μ, ‖c n i x‖ ≤ C)
    (hlim : ∀ i ∈ s, ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n i x) atTop (𝓝 (c₀ i x)))
    {f : ℕ → ι → α → F} {f₀ : ι → α → F} (hf : ∀ n, ∀ i ∈ s, AEStronglyMeasurable (f n i) μ)
    (hf₀ : ∀ i ∈ s, MemLp (f₀ i) q μ)
    (hff₀ : ∀ i ∈ s, Tendsto (fun n ↦ eLpNorm (f n i - f₀ i) q μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ ∑ i ∈ s, c n i x • f n i x) -
      fun x ↦ ∑ i ∈ s, c₀ i x • f₀ i x) q μ) atTop (𝓝 0) := by
  have hterm (i : ι) (hi : i ∈ s) : Tendsto (fun n ↦ eLpNorm ((fun x ↦ c n i x • f n i x) -
      fun x ↦ c₀ i x • f₀ i x) q μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_smul_sub_smul_of_ae_tendsto hq1 hq (fun n ↦ hc n i hi) (fun n ↦ hcC n i hi)
      (hlim i hi) (fun n ↦ hf n i hi) (hf₀ i hi) (hff₀ i hi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hterm)
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsum : ((fun x ↦ ∑ i ∈ s, c n i x • f n i x) - fun x ↦ ∑ i ∈ s, c₀ i x • f₀ i x) =
      ∑ i ∈ s, ((fun x ↦ c n i x • f n i x) - fun x ↦ c₀ i x • f₀ i x) := by
    funext x
    simp [Finset.sum_sub_distrib]
  rw [hsum]
  exact eLpNorm_sum_le hq1

end TauCeti
