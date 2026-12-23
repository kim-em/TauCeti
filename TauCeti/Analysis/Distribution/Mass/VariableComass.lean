/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local mass with a varying comass

The construction {name}`Distribution.localMassWithComass` and its basic API are defined in
{module}`TauCeti.Analysis.Distribution.Mass.Basic`. Here pointwise multiplicative comparisons of
comasses yield reverse multiplicative comparisons of their local masses. For alternating
forms, a change-of-frame bound for the pulled-back operator norm can supply the pointwise
comparison needed by {forward}`Distribution.localMassWithComass_le_mul`.

## References

* H. Federer, _Geometric Measure Theory_, §4.1.7 (mass and lower semicontinuity).
* L. Simon, _Introduction to Geometric Measure Theory_, Chapter 6, §2 (currents and their mass).
-/

public section
noncomputable section

open Filter Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

variable {p q : E → Seminorm ℝ F} {U : Set E}

/-- If the {lean}`q`-comass is at most {lean}`c` times the {lean}`p`-comass, the mass dual to
{lean}`p` is at most {lean}`c` times the mass dual to {lean}`q`. -/
theorem localMassWithComass_le_mul [NormedSpace ℝ V]
    {𝓕 : Type*} [FunLike 𝓕 Test V] [LinearMapClass 𝓕 ℝ Test V]
    {c : ℝ≥0} (hc : 0 < c) (L : 𝓕)
    (h : ∀ x ∈ U, ∀ v, q x v ≤ (c : ℝ) * p x v) :
    localMassWithComass p L U ≤ (c : ℝ≥0∞) * localMassWithComass q L U := by
  refine localMassWithComass_le_iff.2 fun φ hφ hφp ↦ ?_
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  let ψ := (c : ℝ)⁻¹ • φ
  have hψ : tsupport ψ ⊆ U :=
    (tsupport_smul_subset_right (fun _ : E ↦ (c : ℝ)⁻¹) (φ : E → F)).trans hφ
  have hψq (x : E) (hx : x ∈ U) : q x (ψ x) ≤ 1 := by
    simp only [ψ, smul_apply]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc'.le), inv_mul_le_iff₀ hc',
      mul_one]
    exact (h x hx _).trans (mul_le_of_le_one_right hc'.le (hφp x hx))
  have hs : (c : ℝ) • ψ = φ := by
    rw [smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]
  calc
    ‖L φ‖ₑ = (c : ℝ≥0∞) * ‖L ψ‖ₑ := by
      conv_lhs => rw [← hs]
      rw [map_smul, eNorm_smul, Real.eNorm_of_nonneg hc'.le]
      simp
    _ ≤ _ := by
      gcongr
      exact enorm_le_localMassWithComass hψ hψq

end Distribution
