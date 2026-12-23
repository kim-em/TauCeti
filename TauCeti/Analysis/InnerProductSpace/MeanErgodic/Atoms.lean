/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.MeanErgodic.Basic
import TauCeti.MeasureTheory.Group.Circle.Wiener
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral atoms of a contraction

On a complex Hilbert space, let $`U` be a continuous linear map of norm at most $`1`, and let
$`\sigma` be a finite measure on the circle whose moments are the correlations of a vector $`f`,
$`\langle f, U^n f \rangle = \int z^n \, d\sigma(z)` for $`n : \mathbb{N}`; this is the spectral
measure of $`f` when $`U` is an isometry. Pairing the twisted averages
$`N^{-1} \sum_{n < N} a^{-n} U^n f` with $`f` and comparing the twisted mean ergodic theorem
({name}`ContinuousLinearMap.tendsto_twistedAverage_starProjection_eigenspace`) with the extraction
of atoms from twisted Cesàro means of moments
({name}`MeasureTheory.Measure.tendsto_average_conj_pow_mul_integral_pow`) identifies the mass of
$`\sigma` at a point $`a` of the circle with the squared norm of the projection of $`f` onto the
eigenspace of $`U` for $`a`
({forward}`ContinuousLinearMap.norm_starProjection_eigenspace_sq_eq_measureReal_singleton`). Hence
$`\sigma` has no atom at $`a` exactly when $`f` is orthogonal to that eigenspace
({forward}`ContinuousLinearMap.measure_singleton_eq_zero_iff_mem_orthogonal_eigenspace`).

## References

* O. Sarig, _Lecture notes on ergodic theory_ (2023), §3.2, for the spectral measures of the
  Koopman operator and their atoms.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory Module.End
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- *Spectral atoms of a contraction.* Let {lean}`U` be a continuous linear map of norm at most $`1`
on a complex Hilbert space, {lean}`f` a vector and {lean}`σ` a finite measure on the circle whose
moments are the correlations of {lean}`f`, $`\langle f, U^n f \rangle = \int z^n \, d\sigma(z)` for
$`n : \mathbb{N}`. Then the mass of {lean}`σ` at a point {lean}`a` of the circle is the squared norm
of the orthogonal projection of {lean}`f` onto the eigenspace of {lean}`U` for {lean}`a`. -/
theorem norm_starProjection_eigenspace_sq_eq_measureReal_singleton (U : H →L[ℂ] H)
    (hU : ‖U‖ ≤ 1) {f : H} {σ : Measure Circle} [IsFiniteMeasure σ]
    (hσ : ∀ n : ℕ, ⟪f, (U ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ n ∂σ) (a : Circle) :
    ‖(eigenspace (U : H →ₗ[ℂ] H) a).starProjection f‖ ^ 2 = σ.real {a} := by
  set P := (eigenspace (U : H →ₗ[ℂ] H) a).starProjection
  -- Pair the twisted averages with `f`: they become the twisted Cesàro means of the moments.
  have hlim := ((innerSL ℂ f).continuous.tendsto _).comp
    (U.tendsto_twistedAverage_starProjection_eigenspace hU (Circle.norm_coe a) f)
  have hfun (N : ℕ) : innerSL ℂ f ((N : ℂ)⁻¹ • ∑ n ∈ range N, (a : ℂ)⁻¹ ^ n • (U ^ n) f) =
      (N : ℂ)⁻¹ * ∑ n ∈ range N, conj (a : ℂ) ^ n * ∫ z : Circle, (z : ℂ) ^ n ∂σ := by
    simp_rw [innerSL_apply_apply, inner_smul_right, inner_sum, inner_smul_right, hσ,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have heq : innerSL ℂ f (P f) = (σ.real {a} : ℂ) :=
    tendsto_nhds_unique (hlim.congr hfun) (σ.tendsto_average_conj_pow_mul_integral_pow a)
  rw [innerSL_apply_apply] at heq
  have hre := congrArg RCLike.re heq
  simpa [P, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.re_inner_starProjection_eq_normSq] using hre

/-- Let {lean}`U` be a continuous linear map of norm at most $`1` on a complex Hilbert space,
{lean}`f` a vector and {lean}`σ` a finite measure on the circle with
$`\langle f, U^n f \rangle = \int z^n \, d\sigma(z)` for $`n : \mathbb{N}`. Then {lean}`σ` has no
atom at a point {lean}`a` of the circle if and only if {lean}`f` is orthogonal to the eigenspace of
{lean}`U` for {lean}`a`.
-/
theorem measure_singleton_eq_zero_iff_mem_orthogonal_eigenspace (U : H →L[ℂ] H) (hU : ‖U‖ ≤ 1)
    {f : H} {σ : Measure Circle} [IsFiniteMeasure σ]
    (hσ : ∀ n : ℕ, ⟪f, (U ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ n ∂σ) (a : Circle) :
    σ {a} = 0 ↔ f ∈ (eigenspace (U : H →ₗ[ℂ] H) a)ᗮ := by
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
    ← U.norm_starProjection_eigenspace_sq_eq_measureReal_singleton hU hσ a, sq_eq_zero_iff,
    norm_eq_zero, Submodule.starProjection_apply_eq_zero_iff]

end ContinuousLinearMap
