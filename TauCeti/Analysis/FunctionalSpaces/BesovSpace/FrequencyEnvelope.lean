/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
public import TauCeti.Analysis.SpecificLimits.FrequencyEnvelope
import scripts.DocRoles

set_option doc.verso true

/-!
# Frequency envelopes in homogeneous Besov spaces

The weighted block sizes $`a_k = 2^{ks} \|P_k u\|_{L^p}`, $`k \in \mathbb{Z}`, of an element $`u` of
the homogeneous Besov space $`\dot B^s_{p,2}` form a square-summable sequence whose $`\mathcal{l}^2`
norm is $`\|u\|_{\dot B^s_{p,2}}`. The construction
{name}`TauCeti.exists_isFrequencyEnvelope_of_summable_sq` of admissible frequency envelopes for
$`\mathcal{l}^2` sequences therefore applies to them. For $`p = 2` this is the homogeneous Sobolev
space $`\dot H^s = \dot B^s_{2,2}`.

## Main results

* {forward}`TauCeti.HomogeneousBesovSpace.exists_isFrequencyEnvelope`: for every
  $`u \in \dot B^s_{p,2}` the weighted block sizes $`2^{ks} \|P_k u\|_{L^p}` have a frequency
  envelope $`c` that is $`(-\sigma_1, \sigma_2)`-admissible, with
  $`\|c\|_{\ell^2} \lesssim \|u\|_{\dot B^s_{p,2}}` and a constant independent of $`u`.

## References

* S.-J. Oh and D. Tataru, _The Yang–Mills heat flow and the caloric gauge_, Astérisque 436
  (2022), arXiv:1709.08599, Section 3 (frequency envelopes).
-/

public section

open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Admissible envelopes in $`\dot B^s_{p,2}`.* For rates $`\delta > 0`,
$`\sigma_1(1 - \varepsilon) > 0` and $`\sigma_2(1 - \varepsilon) > 0` there is a constant $`C` such
that the weighted block sizes $`2^{ks} \|P_k u\|_{L^p}` of every $`u \in \dot B^s_{p,2}` have a
frequency envelope $`c` with rate {lean}`δ` that is $`(-\sigma_1, \sigma_2)`-admissible and has
$`\|c\|_{\ell^2}^2 \le C \|u\|_{\dot B^s_{p,2}}^2`. For $`p = 2` this covers
$`\dot H^s = \dot B^s_{2,2}`. -/
theorem HomogeneousBesovSpace.exists_isFrequencyEnvelope {δ σ₁ σ₂ ε : ℝ} (hδ : 0 < δ)
    (h₁ : 0 < σ₁ * (1 - ε)) (h₂ : 0 < σ₂ * (1 - ε)) :
    ∃ C, ∀ u : HomogeneousBesovSpace F φ s p 2, ∃ c,
      IsFrequencyEnvelope δ (fun k ↦ 2 ^ (s * k) * ‖u.block k‖) c ∧
        IsAdmissibleEnvelope σ₁ σ₂ ε c ∧ Summable (fun k ↦ c k ^ 2) ∧
          ∑' k, c k ^ 2 ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_isFrequencyEnvelope_of_summable_sq hδ h₁ h₂
  refine ⟨C, fun u ↦ ?_⟩
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ∀ k : ℤ, (2 : ℝ) ^ (s * k) * ‖u.block k‖ = ‖u.weightedBlocks k‖ := fun k ↦
    (u.norm_weightedBlocks_apply k).symm
  have hsum := (lp.memℓp u.weightedBlocks).summable h2
  have hnorm := lp.norm_rpow_eq_tsum h2 u.weightedBlocks
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_weightedBlocks] at hsum hnorm
  simp only [hsq]
  rw [hnorm]
  exact hC _ hsum

end TauCeti
