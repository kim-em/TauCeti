/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The indicator of a half-space is not weakly harmonic

Weyl's lemma ({name}`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`) says that a locally
integrable function whose distributional Laplacian vanishes agrees almost everywhere with a
harmonic function. This file checks that the hypothesis has content: local integrability alone
does not make a function weakly harmonic, even one that is locally constant off a hyperplane.

Let $`v \ne 0` and let $`u = 1_{\langle v, x\rangle > 0}` be the indicator of an open half-space. It
is locally integrable, and it is constant, hence harmonic, on each side of the hyperplane
$`\langle v, x\rangle = 0`. On every open set $`\Omega` meeting that hyperplane it is not weakly
harmonic ({forward}`TauCeti.Examples.HalfSpaceIndicator.not_weaklyHarmonicOn_indicator`).

The distributional Laplacian of $`u` is a normal derivative of the surface measure on the
hyperplane. For a unit vector $`\nu` and a compactly supported $`C^2` function $`\varphi`,
$`\int u \, \Delta\varphi = -\int_{\langle \nu, x\rangle = 0} \partial_\nu \varphi`, the boundary
integral taken against $`(n - 1)`-dimensional Hausdorff measure
({forward}`TauCeti.Examples.HalfSpaceIndicator.integral_laplacian_smul_indicator`); for $`\nu = e_1`
this is $`\int u \, \Delta\varphi = -\int_{x_1 = 0} \partial_1\varphi`. It is Green's identity on
the half-space, {name}`TauCeti.setIntegral_setOf_inner_lt_laplacian`. Since $`u` is not weakly
harmonic, for every $`\nu \ne 0` the boundary functional
$`\varphi \mapsto \int_{\langle \nu, x\rangle = 0} \partial_\nu \varphi` is nonzero on the test
functions of every open set meeting the hyperplane
({forward}`TauCeti.Examples.HalfSpaceIndicator.exists_integral_fderiv_ne_zero`).

The non-harmonicity is proved through Weyl's lemma. If $`u` were weakly harmonic on $`\Omega`, it
would agree almost everywhere on $`\Omega` with a harmonic function $`h`. A continuous function
agreeing almost everywhere with a constant on an open set is equal to it there, so $`h = 1` on the
part of $`\Omega` with $`\langle v, x\rangle > 0` and $`h = 0` on the part with
$`\langle v, x\rangle < 0`. Approaching a point $`x_0 \in \Omega` of the hyperplane along the line
$`x_0 + t v` from both sides, the continuity of $`h` at $`x_0` gives $`h x_0 = 1` and $`h x_0 = 0`.

The case of the whole Euclidean space $`\mathbb{R}^{n+1}` with $`v = e_1` is
{forward (full := TauCeti.Examples.HalfSpaceIndicator.locallyIntegrable_and_not_weaklyHarmonicOn_indicator_euclideanSpace)}`locallyIntegrable_and_not_weaklyHarmonicOn_indicator_euclideanSpace`,
in the namespace TauCeti.Examples.HalfSpaceIndicator.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §2.2.3 (harmonic functions and the
  mean-value property).
* H. Weyl, _The method of orthogonal projection in potential theory_, Duke Math. J. *7* (1940),
  411–444.
-/

public section

namespace TauCeti.Examples.HalfSpaceIndicator

open Filter InnerProductSpace MeasureTheory Module Set Topology TopologicalSpace
open scoped RealInnerProductSpace Laplacian Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- *The indicator of a half-space is not weakly harmonic.* Let $`v \ne 0`, and let the open set
{lean}`Ω` contain a point {lean}`x₀` of the hyperplane $`\langle v, x\rangle = 0`. Then the
indicator of the half-space $`\langle v, x\rangle > 0`, which is locally integrable and locally
constant off the hyperplane, is not weakly harmonic on {lean}`Ω`. -/
theorem not_weaklyHarmonicOn_indicator {v : E} (hv : v ≠ 0) {Ω : Opens E} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hvx₀ : ⟪v, x₀⟫ = 0) :
    ¬WeaklyHarmonicOn μ Ω ({x | 0 < ⟪v, x⟫}.indicator (1 : E → ℝ)) := by
  intro hw
  obtain ⟨h, hh, hae⟩ := hw.exists_harmonicOnNhd_ae_eq
  have hcont : ContinuousOn h Ω := fun x hx ↦ (hh x hx).1.continuousAt.continuousWithinAt
  -- On an open part `Ω ∩ S` of `Ω` where the indicator is the constant `c`, so is `h`.
  have hconst (S : Set E) (c : ℝ) (hS : IsOpen S)
      (hc : ∀ x ∈ S, {x | 0 < ⟪v, x⟫}.indicator (1 : E → ℝ) x = c) :
      EqOn (fun _ ↦ c) h (Ω ∩ S) := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ (Ω.isOpen.inter hS) continuousOn_const
      (hcont.mono inter_subset_left)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
      ae_restrict_mem (Ω.isOpen.inter hS).measurableSet] with x hx hxS
    rw [← hx, hc x hxS.2]
  have hinner : Continuous fun x : E ↦ ⟪v, x⟫ := continuous_const.inner continuous_id
  have hpos := hconst {x | 0 < ⟪v, x⟫} 1 (isOpen_lt continuous_const hinner)
    fun x hx ↦ by simp [indicator_of_mem hx]
  have hneg := hconst {x | ⟪v, x⟫ < 0} 0 (isOpen_lt hinner continuous_const)
    fun x hx ↦ by simp [(mem_ofPred.1 hx).le]
  -- Approach `x₀` along the line `x₀ + t v`, which crosses the hyperplane at `t = 0`.
  set γ : ℝ → E := fun t ↦ x₀ + t • v
  have hγ : Tendsto γ (𝓝 0) (𝓝 x₀) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x₀ (by simp)
  have hγv (t : ℝ) : ⟪v, γ t⟫ = t * ‖v‖ ^ 2 := by
    simp [γ, inner_add_right, inner_smul_right, hvx₀]
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hΩ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω := hγ (Ω.isOpen.mem_nhds hx₀)
  have hlim (l : Filter ℝ) (hl : l ≤ 𝓝 0) : Tendsto (h ∘ γ) l (𝓝 (h x₀)) :=
    ((hcont.continuousAt (Ω.isOpen.mem_nhds hx₀)).tendsto.comp hγ).mono_left hl
  have h1 : h x₀ = 1 := by
    refine tendsto_nhds_unique (hlim (𝓝[>] 0) nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds hΩ, self_mem_nhdsWithin] with t ht ht0
    exact hpos ⟨ht, mem_ofPred.2 (by rw [hγv]; exact mul_pos ht0 hv2)⟩
  have h0 : h x₀ = 0 := by
    refine tendsto_nhds_unique (hlim (𝓝[<] 0) nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds hΩ, self_mem_nhdsWithin] with t ht ht0
    exact hneg ⟨ht, mem_ofPred.2 (by rw [hγv]; exact mul_neg_of_neg_of_pos ht0 hv2)⟩
  exact one_ne_zero (h1.symm.trans h0)

/-- *Weyl's lemma non-example.* On $`\mathbb{R}^{n+1}`, the indicator $`u = 1_{x_1 > 0}` of a
half-space is locally integrable and is not weakly harmonic. -/
theorem locallyIntegrable_and_not_weaklyHarmonicOn_indicator_euclideanSpace (n : ℕ) :
    LocallyIntegrable
        ({x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0}.indicator
          (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) ∧
      ¬WeaklyHarmonicOn volume ⊤
        ({x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0}.indicator
          (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) := by
  have hset : {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0} =
      {x | 0 < ⟪EuclideanSpace.single 0 1, x⟫} := by
    ext x
    simp [EuclideanSpace.inner_single_left]
  rw [hset]
  exact ⟨(locallyIntegrable_const 1).indicator
      (measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable),
    not_weaklyHarmonicOn_indicator volume (fun h ↦ by simpa using congrArg (· 0) h)
      (Opens.mem_top 0) (inner_zero_right _)⟩

/-- *The distributional Laplacian of a half-space indicator.* Let {lean}`ν` be a unit vector and
{lean}`φ` a compactly supported $`C^2` function. Pairing the Laplacian of {lean}`φ` with the
indicator of the half-space $`\langle \nu, x\rangle > 0` gives minus the integral of the normal
derivative $`\partial_\nu \varphi` over the hyperplane $`\langle \nu, x\rangle = 0`, against
$`(n - 1)`-dimensional Hausdorff measure:
$`\int u \, \Delta\varphi = -\int_{\langle \nu, x\rangle = 0} \partial_\nu \varphi`. -/
theorem integral_laplacian_smul_indicator {ν : E} (hν : ‖ν‖ = 1) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, Δ φ x • {x | 0 < ⟪ν, x⟫}.indicator (1 : E → ℝ) x =
      -∫ x in {x | ⟪ν, x⟫ = 0}, fderiv ℝ φ x ν ∂μHE[finrank ℝ E - 1] := by
  -- The half-space `⟪ν, x⟫ > 0` has outward unit normal `-ν`.
  have hpos : {x : E | 0 < ⟪ν, x⟫} = {x | ⟪x, -ν⟫ < 0} := by
    ext x
    simp [inner_neg_right, real_inner_comm]
  have hzero : {x : E | ⟪x, -ν⟫ = 0} = {x | ⟪ν, x⟫ = 0} := by
    ext x
    simp [inner_neg_right, real_inner_comm]
  have hind (x : E) : Δ φ x • {x | 0 < ⟪ν, x⟫}.indicator (1 : E → ℝ) x =
      {x | ⟪x, -ν⟫ < 0}.indicator (Δ φ) x := by
    simp [hpos, indicator_apply]
  simp_rw [hind]
  rw [integral_indicator (measurableSet_lt (by fun_prop) measurable_const),
    setIntegral_setOf_inner_lt_laplacian (by rwa [norm_neg]) 0 hφ hφc, hzero, ← integral_neg]
  simp

/-- *The hyperplane functional is nonzero.* Let $`\nu \ne 0` and let the open set {lean}`Ω` contain
a point of the hyperplane $`\langle \nu, x\rangle = 0`. Then some test function $`\varphi` on
{lean}`Ω` has a nonzero integral of its derivative $`\partial_\nu \varphi` along {lean}`ν` over the
hyperplane, against $`(n - 1)`-dimensional Hausdorff measure. Otherwise the indicator of the
half-space $`\langle \nu, x\rangle > 0` would be weakly harmonic on {lean}`Ω`, by
{name}`TauCeti.Examples.HalfSpaceIndicator.integral_laplacian_smul_indicator` applied to the unit
normal {lean}`‖ν‖⁻¹ • ν`. -/
theorem exists_integral_fderiv_ne_zero {ν : E} (hν : ν ≠ 0) {Ω : Opens E} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hνx₀ : ⟪ν, x₀⟫ = 0) :
    ∃ φ : 𝓓(Ω, ℝ), ∫ x in {x | ⟪ν, x⟫ = 0}, fderiv ℝ (φ : E → ℝ) x ν ∂μHE[finrank ℝ E - 1] ≠ 0 := by
  by_contra! h
  -- The unit normal `e = ‖ν‖⁻¹ • ν` defines the same half-space and hyperplane as `ν`.
  set e : E := ‖ν‖⁻¹ • ν
  have hc : 0 < ‖ν‖⁻¹ := by positivity
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hν]
  have hpos : {x : E | 0 < ⟪e, x⟫} = {x | 0 < ⟪ν, x⟫} := by
    ext x
    simp [e, real_inner_smul_left, hc]
  have hzero : {x : E | ⟪e, x⟫ = 0} = {x | ⟪ν, x⟫ = 0} := by
    ext x
    simp [e, real_inner_smul_left, hν]
  refine not_weaklyHarmonicOn_indicator volume hν hx₀ hνx₀
    (weaklyHarmonicOn_iff.2 ⟨?_, fun φ ↦ ?_⟩)
  · exact ((locallyIntegrable_const 1).indicator (measurableSet_lt measurable_const
      (continuous_const.inner continuous_id).measurable)).locallyIntegrableOn _
  · rw [← hpos, integral_laplacian_smul_indicator he (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport, hzero]
    simp [e, integral_const_mul, h φ]

end TauCeti.Examples.HalfSpaceIndicator
