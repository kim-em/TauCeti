/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Local $`L^p` classes under submersions

Let $`E_0` and $`E` be finite-dimensional real normed spaces with additive Haar measures,
$`\Omega \subseteq E`, and $`\theta : E_0 \to E` a $`C^1` map on an open set
$`\Omega_0 \subseteq E_0` with surjective derivative at every point of $`\Omega_0` and
$`\theta(\Omega_0) \subseteq \Omega`. Precomposition with $`\theta` maps the local $`L^p` class of
$`\Omega` into that of $`\Omega_0`
({forward}`TauCeti.MemLpLoc.comp_contDiffOn_of_surjective_fderiv`). A submersion need not be
injective or proper, and $`E_0` and $`E` may have different dimensions.

The proof first treats a surjective linear map $`A` ({forward}`TauCeti.MemLpLoc.comp_surjective`):
it is the first coordinate of the linear equivalence {name}`ContinuousLinearMap.linearCoord`, so the
claim follows from the first projection ({name}`TauCeti.MemLpLoc.comp_fst`) and a linear change of
variables ({name}`ContinuousLinearEquiv.memLpLoc_comp_right_iff`). Near each point a submersion is
$`A \circ \Psi` for a $`C^1` map $`\Psi` with invertible derivative
({name}`ContDiffOn.exists_straightening_of_surjective_fderiv`), which is a change of variables
({name}`TauCeti.MemLpLoc.comp_contDiffOn_diffeo`), and membership is local
({name}`TauCeti.memLpLoc_iff_locally`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {μ₀ : Measure E₀} [μ₀.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {u : E → F}

/-- *Local $`L^p` pullback along a surjective linear map.* If {lean}`u` is locally $`L^p` on
{lean}`Ω` and $`A : E_0 \to E` is a surjective linear map, then $`u \circ A` is locally $`L^p` on
$`A^{-1} \Omega`. -/
theorem MemLpLoc.comp_surjective {Ω : Set E} (hu : MemLpLoc p Ω u μ) {A : E₀ →L[ℝ] E}
    (hA : Function.Surjective A) : MemLpLoc p (A ⁻¹' Ω) (u ∘ A) μ₀ := by
  have hp := hu.comp_fst (ν := (Measure.addHaar : Measure (A : E₀ →ₗ[ℝ] E).ker))
  have h := ((A.linearCoord hA).memLpLoc_comp_right_iff μ₀
    (μ.prod (Measure.addHaar : Measure (A : E₀ →ₗ[ℝ] E).ker))).2 hp
  convert h using 1
  · ext x
    simp
  · ext x
    simp

/-- *Local $`L^p` pullback by a $`C^1` submersion.* If {lean}`u` is locally $`L^p` on {lean}`Ω` and
{lean}`θ` is $`C^1` on an open set {lean}`Ω₀`, with surjective derivative at every point of
{lean}`Ω₀`, and maps {lean}`Ω₀` into {lean}`Ω`, then $`u \circ \theta` is locally $`L^p` on
{lean}`Ω₀`. -/
theorem MemLpLoc.comp_contDiffOn_of_surjective_fderiv {Ω : Set E} {Ω₀ : Opens E₀} {θ : E₀ → E}
    (hu : MemLpLoc p Ω u μ) (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    MemLpLoc p (Ω₀ : Set E₀) (fun x ↦ u (θ x)) μ₀ := by
  refine memLpLoc_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hΩ₁o, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ :=
    hθ.exists_straightening_of_surjective_fderiv Ω₀.isOpen hx₀ (hsurj x₀ hx₀)
  refine ⟨Ω₁, mem_nhdsWithin_of_mem_nhds (hΩ₁o.mem_nhds hx₀₁), ?_⟩
  have hv := (hu.comp_surjective (μ₀ := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo hΩ₁o hΨ
    hdet subset_rfl fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  simpa only [Function.comp_apply, hAΨ] using hv

end TauCeti
