/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian perturbations on a Riemann surface

Let $`S` be a Riemann surface, a complex manifold modelled on $`\mathbb{C}`, and let $`(M, \omega)`
be a manifold with a two-form. A Hamiltonian perturbation on $`S` with values in functions on $`M`
is a one-form $`K` on $`S` whose value at each point of $`S` is a function on $`M`: at $`z \in S`
and $`x \in M`, a real linear form $`K(z, x)` on the tangent space $`T_z S`. As for any manifold in
Mathlib, $`T_z S` is $`\mathbb{C}`, in the coordinates of the preferred chart at $`z`, so $`K`
assigns to each $`z \in S` and $`x \in M` a continuous $`\mathbb{R}`-linear map from $`\mathbb{C}`
to $`\mathbb{R}`. Such data arise on the punctured spheres of Floer theory, whose perturbations
equal $`H(t)\,dt` in the cylindrical coordinates of the ends; there no single coordinate covers the
whole domain.

The Floer equation $`(du - X_K)^{0,1} = 0` and the curvature
$`R_K = \partial_s K_t - \partial_t K_s - \{K_s, K_t\}` are defined in local coordinates
$`z = s + i t`. This file reads them in every holomorphic chart $`e` of $`S` and shows that the
readings fit together, so that the equation is a condition on $`u : S \to M` and $`R_K ds \land dt`
is a two-form on $`S` with values in functions on $`M`.

* *The perturbation in a chart.* In a holomorphic chart $`e`, the perturbation reads as the datum
  $`\zeta \mapsto K(e^{-1} \zeta) \circ d(e^{-1})_{\zeta}` on $`\mathbb{C}`
  ({forward}`TauCeti.Floer.perturbationInChart`), with components $`K_s` and $`K_t` its values on
  $`1` and $`i`. In the preferred chart at $`z`, read at $`z`, it is $`K(z)` itself
  ({forward}`TauCeti.Floer.perturbationInChart_chartAt_self`). If $`\tau = e' \circ e^{-1}` is the
  transition to a second holomorphic chart $`e'`, the reading in $`e` is the reading in $`e'` at
  $`\tau \zeta` precomposed with multiplication by $`\tau'(\zeta)`
  ({forward}`TauCeti.Floer.perturbationInChart_apply_eq_apply_deriv_mul`): it is the pullback of the
  reading in $`e'` along $`\tau` ({name}`TauCeti.Floer.perturbationPullback`).
* *The curvature is a two-form.* Where the perturbation read in $`e'` is $`C^1`, the curvature read
  in $`e` ({forward}`TauCeti.SmoothTwoForm.hamiltonianCurvatureInChart`) is $`|\tau'(\zeta)|^2`
  times the curvature read in $`e'` at $`\tau \zeta`
  ({forward}`TauCeti.SmoothTwoForm.hamiltonianCurvatureInChart_eq_normSq_mul`), and $`|\tau'|^2` is
  the Jacobian determinant of $`\tau`. Equivalently, the two-forms $`R_K^e ds \land dt` agree on
  overlaps where the perturbation read in the chart is $`C^1`. So $`R_K` is a two-form on $`S`
  ({forward}`TauCeti.SmoothTwoForm.hamiltonianCurvatureForm`), the curvature read in the preferred
  chart of each point times the area form
  $`(v, w) \mapsto \operatorname{Im}(\operatorname{conj}(v) \cdot w)` of its tangent space, and in
  every holomorphic chart $`e` in which the perturbation read in $`e` is $`C^1` at the point, it is
  $`R_K^e ds \land dt`
  ({forward}`TauCeti.SmoothTwoForm.hamiltonianCurvatureForm_mfderiv_symm_apply`).
* *The equation is independent of the chart.* A map $`u : S \to M` differentiable at $`z`, for a
  perturbation $`K(z)` differentiable at $`u(z)`, solves the Floer equation for domain-dependent
  almost complex structures $`J(z, x)` at $`z` in the chart $`e`
  ({forward}`TauCeti.SmoothTwoForm.IsFloerAtInChart`) exactly when it solves it in any other
  holomorphic chart at $`z`
  ({forward}`TauCeti.SmoothTwoForm.isFloerAtInChart_iff_isFloerAtInChart`). This is the naturality
  of the perturbed derivative under the holomorphic change of coordinates $`\tau`. So, under the
  same differentiability conditions, the Floer equation on $`S`
  ({forward}`TauCeti.SmoothTwoForm.IsFloerAt`), the equation in the preferred chart, may be read in
  any holomorphic chart ({forward}`TauCeti.SmoothTwoForm.isFloerAt_iff_isFloerAtInChart`).

The coordinate-change laws on $`\mathbb{C}` that these globalize are
{name}`TauCeti.SmoothTwoForm.hamiltonianCurvature_perturbationPullback` and
{name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  Section 8.1, on Hamiltonian perturbations on Riemann surfaces, their curvature and the
  inhomogeneous Cauchy–Riemann equation.
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Section 8e, on perturbation one-forms
  with values in Hamiltonian functions and their curvature.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Floer

variable {M : Type*}

/-- A Hamiltonian perturbation {lean}`K` on a Riemann surface {lean}`S`, read in a chart {lean}`e`:
at {lean}`ζ` in the chart target and $`x \in M`, the form
$`K(e^{-1} \zeta, x) \circ d(e^{-1})_{\zeta}` on $`\mathbb{C}`. Its values on $`1` and $`i` are the
components $`K_s` and $`K_t` of $`K = K_s ds + K_t dt` in the coordinate $`\zeta = s + i t`. -/
def perturbationInChart (K : S → M → ℂ →L[ℝ] ℝ) (e : OpenPartialHomeomorph S ℂ) (ζ : ℂ)
    (x : M) : ℂ →L[ℝ] ℝ :=
  (K (e.symm ζ) x).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ)

@[simp]
theorem perturbationInChart_apply (K : S → M → ℂ →L[ℝ] ℝ) (e : OpenPartialHomeomorph S ℂ)
    (ζ : ℂ) (x : M) (v : ℂ) :
    perturbationInChart K e ζ x v = K (e.symm ζ) x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ v) :=
  (rfl)

/-- In the preferred chart at {lean}`z`, read at {lean}`z` itself, the perturbation is {lean}`K z`:
the tangent coordinates of $`T_z S` are those of the preferred chart at {lean}`z`. -/
@[simp]
theorem perturbationInChart_chartAt_self (K : S → M → ℂ →L[ℝ] ℝ) (z : S) (x : M) :
    perturbationInChart K (chartAt ℂ z) (chartAt ℂ z z) x = K z x := by
  -- The differential of the inverse of the preferred chart at its own point is the identity.
  rw [perturbationInChart, mfderiv_chartAt_symm_self (𝕜 := ℝ),
    (chartAt ℂ z).left_inv (mem_chart_source ℂ z), ContinuousLinearMap.comp_id]

variable {K : S → M → ℂ →L[ℝ] ℝ} {e e' : OpenPartialHomeomorph S ℂ}

/-- *Changing the chart.* If {lean}`ζ` lies in the source of the transition
$`\tau = e' \circ e^{-1}` between holomorphic charts, the perturbation read in {lean}`e` at
{lean}`ζ` is the perturbation read in {lean}`e'` at $`\tau \zeta` precomposed with multiplication by
$`\tau'(\zeta)`. -/
theorem perturbationInChart_apply_eq_apply_deriv_mul (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) {ζ : ℂ}
    (hζ : ζ ∈ (e.symm.trans e').source) (x : M) (v : ℂ) :
    perturbationInChart K e ζ x v =
      perturbationInChart K e' (e' (e.symm ζ)) x (deriv (e' ∘ e.symm) ζ * v) := by
  have hζ' : ζ ∈ e.target ∧ e.symm ζ ∈ e'.source := by simpa using hζ
  rw [perturbationInChart_apply, perturbationInChart_apply,
    mfderiv_symm_apply_eq_mfderiv_symm_apply_deriv_mul he he' hζ, e'.left_inv hζ'.2]

/-- The components of the perturbation read in {lean}`e`, in the real coordinates
$`\mathbb{R} \times \mathbb{R}` of $`\mathbb{C}`, are the pullbacks along the transition
$`\tau = e' \circ e^{-1}` of the components of the perturbation read in {lean}`e'`, at every point
of the source of $`\tau`. -/
theorem perturbationInChart_eq_perturbationPullback
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) (v : ℝ × ℝ)
    (x : M) :
    perturbationInChart K e (Complex.equivRealProdCLM.symm w) x
        (Complex.equivRealProdCLM.symm v) =
      perturbationPullback (realChart (e' ∘ e.symm))
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I)
        v w x := by
  rw [perturbationPullback_realChart (P := perturbationInChart K e')
    (hasDerivAt_symm_trans he he' hw), perturbationInChart_apply_eq_apply_deriv_mul he he' hw,
    comp_apply]

/-- Near every point of the source of the transition $`\tau = e' \circ e^{-1}`, the components of
the perturbation read in {lean}`e` are the pullbacks along $`\tau` of the components read in
{lean}`e'`. -/
theorem perturbationInChart_eventuallyEq_perturbationPullback
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) (v : ℝ × ℝ) :
    (fun z y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm z) y
        (Complex.equivRealProdCLM.symm v)) =ᶠ[𝓝 w]
      perturbationPullback (realChart (e' ∘ e.symm))
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I) v := by
  have hopen : (Complex.equivRealProdCLM.symm ⁻¹' (e.symm.trans e').source) ∈ 𝓝 w :=
    ((e.symm.trans e').open_source.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds hw
  filter_upwards [hopen] with z hz
  funext y
  exact perturbationInChart_eq_perturbationPullback he he' hz v y

/-- The two components of {name}`perturbationInChart_eventuallyEq_perturbationPullback`, on the
vectors $`1` and $`i`. -/
private theorem components_eventuallyEq_perturbationPullback
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) :
    (fun z y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm z) y 1) =ᶠ[𝓝 w]
        perturbationPullback (realChart (e' ∘ e.symm))
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I)
          stdComplexLineReal ∧
      (fun z y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm z) y Complex.I) =ᶠ[𝓝 w]
        perturbationPullback (realChart (e' ∘ e.symm))
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I)
          stdComplexLineImag := by
  have hs := perturbationInChart_eventuallyEq_perturbationPullback (K := K) he he' hw
    stdComplexLineReal
  have ht := perturbationInChart_eventuallyEq_perturbationPullback (K := K) he he' hw
    stdComplexLineImag
  rw [equivRealProdCLM_symm_stdComplexLineReal] at hs
  rw [equivRealProdCLM_symm_stdComplexLineImag] at ht
  exact ⟨hs, ht⟩

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The curvature $`R_K = \partial_s K_t - \partial_t K_s - \{K_s, K_t\}` of a Hamiltonian
perturbation {lean}`K` on a Riemann surface, read in the chart {lean}`e` at the coordinate
$`\zeta = s + i t`: the curvature {name}`TauCeti.SmoothTwoForm.hamiltonianCurvature` of the
components of the perturbation read in {lean}`e`. -/
def hamiltonianCurvatureInChart (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph S ℂ) (ζ : ℂ) (x : M) : ℝ :=
  ω.hamiltonianCurvature
    (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
    (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
    (Complex.equivRealProdCLM ζ) x

theorem hamiltonianCurvatureInChart_def (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph S ℂ) (ζ : ℂ) (x : M) :
    ω.hamiltonianCurvatureInChart K e ζ x =
      ω.hamiltonianCurvature
        (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
        (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
        (Complex.equivRealProdCLM ζ) x :=
  (rfl)

variable {K : S → M → ℂ →L[ℝ] ℝ} {e e' : OpenPartialHomeomorph S ℂ} {z : S}

/-- *The curvature transforms as a two-form.* If {lean}`ζ` lies in the source of the transition
$`\tau = e' \circ e^{-1}` between holomorphic charts, and the perturbation read in {lean}`e'` is
$`C^1` jointly in the domain and target points at $`(\tau \zeta, x)`, then the curvature read in
{lean}`e` at {lean}`ζ` is $`|\tau'(\zeta)|^2` times the curvature read in {lean}`e'` at
$`\tau \zeta`. Since $`|\tau'(\zeta)|^2` is the Jacobian determinant of $`\tau`, the two-forms
$`R_K ds \land dt` read in the two charts agree. -/
theorem hamiltonianCurvatureInChart_eq_normSq_mul (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {ζ : ℂ} (hζ : ζ ∈ (e.symm.trans e').source) {x : M}
    (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ perturbationInChart K e' p.1 p.2) (e' (e.symm ζ), x)) :
    ω.hamiltonianCurvatureInChart K e ζ x =
      Complex.normSq (deriv (e' ∘ e.symm) ζ) *
        ω.hamiltonianCurvatureInChart K e' (e' (e.symm ζ)) x := by
  set τ := e' ∘ e.symm with hτ
  set w := Complex.equivRealProdCLM ζ
  have hwζ : Complex.equivRealProdCLM.symm w = ζ := Complex.equivRealProdCLM.symm_apply_apply ζ
  have hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source := by rw [hwζ]; exact hζ
  have hτw : HasDerivAt τ (deriv τ ζ) (Complex.equivRealProdCLM.symm w) := by
    rw [hwζ]; exact hasDerivAt_symm_trans he he' hζ
  -- The transition is `C²` over `ℝ` in real coordinates.
  have hτ2 : ContDiffAt ℝ 2 (realChart τ) w := by
    refine TauCeti.Complex.contDiffAt_realChart ?_
    rw [hwζ, hτ, ← OpenPartialHomeomorph.coe_trans]
    exact contDiffAt_symm_trans_of_mem_maximalAtlas
      (IsManifold.mem_maximalAtlas_of_ne_zero one_ne_zero he)
      (IsManifold.mem_maximalAtlas_of_ne_zero one_ne_zero he') hζ
  have hφw : realChart τ w = Complex.equivRealProdCLM (e' (e.symm ζ)) := by
    rw [TauCeti.Complex.realChart_equivRealProdCLM, hτ, comp_apply]
  have hK' : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ perturbationInChart K e' p.1 p.2)
      (Complex.equivRealProdCLM.symm (realChart τ w), x) := by
    rw [hφw, Complex.equivRealProdCLM.symm_apply_apply]
    exact hK
  -- Near `w`, the components read in `e` are the pullbacks along `τ` of those read in `e'`.
  obtain ⟨hs, ht⟩ := components_eventuallyEq_perturbationPullback (K := K) he he' hw
  rw [hamiltonianCurvatureInChart_def, ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht,
    ω.hamiltonianCurvature_perturbationPullback hτ2
      (differentiableAt_domain_of_contMDiffAt hK' one_ne_zero 1)
      (differentiableAt_domain_of_contMDiffAt hK' one_ne_zero Complex.I)
      (mdifferentiableAt_target_of_contMDiffAt hK' one_ne_zero 1)
      (mdifferentiableAt_target_of_contMDiffAt hK' one_ne_zero Complex.I),
    TauCeti.Complex.det_fderiv_realChart hτw, hφw, ← hamiltonianCurvatureInChart_def]

/-! ### The curvature two-form -/

attribute [local instance] Complex.finrank_real_complex_fact

/-- The curvature two-form $`R_K ds \land dt` of a Hamiltonian perturbation {lean}`K` on a Riemann
surface, at $`z \in S` and $`x \in M`: on tangent vectors $`v, w \in T_z S = \mathbb{C}`, given in
the coordinates of the preferred chart $`c` at {lean}`z`, the curvature read in $`c` at $`c(z)`
times the area form $`\operatorname{Im}(\operatorname{conj}(v) \cdot w)` ({name}`Complex.areaForm`).
It reads as $`R_K ds \land dt` in every holomorphic chart in which the perturbation is $`C^1` at the
point ({forward}`TauCeti.SmoothTwoForm.hamiltonianCurvatureForm_mfderiv_symm_apply`). -/
def hamiltonianCurvatureForm (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ) (z : S) (x : M) :
    ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  ω.hamiltonianCurvatureInChart K (chartAt ℂ z) (chartAt ℂ z z) x • Complex.orientation.areaForm

@[simp]
theorem hamiltonianCurvatureForm_apply (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ) (z : S)
    (x : M) (v w : ℂ) :
    ω.hamiltonianCurvatureForm K z x v w =
      ω.hamiltonianCurvatureInChart K (chartAt ℂ z) (chartAt ℂ z z) x *
        (starRingEnd ℂ v * w).im := by
  rw [hamiltonianCurvatureForm, LinearMap.smul_apply, LinearMap.smul_apply, Complex.areaForm,
    smul_eq_mul]

/-- *The curvature two-form in a holomorphic chart.* Let {lean}`e` be a holomorphic chart at
{lean}`z` in which the perturbation is $`C^1` jointly in the domain and target points at
{lean}`(e z, x)`. On the images under $`d(e^{-1})_{e z}` of tangent vectors $`a, b` of the chart,
the curvature two-form at {lean}`z` is the curvature read in {lean}`e` times the area
$`\operatorname{Im}(\bar{a} b)`: the two-form reads as $`R_K^e ds \land dt` in {lean}`e`. -/
theorem hamiltonianCurvatureForm_mfderiv_symm_apply [IsManifold 𝓘(ℂ) 1 S]
    (ω : SmoothTwoForm I M) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (hz : z ∈ e.source)
    {x : M} (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ perturbationInChart K e p.1 p.2) (e z, x)) (a b : ℂ) :
    ω.hamiltonianCurvatureForm K z x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e z) a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e z) b) =
      ω.hamiltonianCurvatureInChart K e (e z) x * (starRingEnd ℂ a * b).im := by
  set c := chartAt ℂ z
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S := IsManifold.chart_mem_maximalAtlas z
  have hcz : c z ∈ (c.symm.trans e).source :=
    c.toPartialEquiv.mem_symm_trans_source (mem_chart_source ℂ z) hz
  have hσz : e (c.symm (c z)) = e z := by rw [c.left_inv (mem_chart_source ℂ z)]
  -- The curvature read in the preferred chart is `|σ'|²` times the curvature read in `e`, for the
  -- transition `σ` from the preferred chart to `e`, whose derivative inverts that of `σ⁻¹`.
  have hR := ω.hamiltonianCurvatureInChart_eq_normSq_mul hc he hcz (K := K)
    (by rw [hσz]; exact hK)
  rw [hσz] at hR
  have hinv := deriv_comp_symm_mul_deriv_comp_symm_eq_one he hc hz (mem_chart_source ℂ z)
  rw [mfderiv_symm_apply_eq_deriv_chartAt_comp_symm_mul he hz a,
    mfderiv_symm_apply_eq_deriv_chartAt_comp_symm_mul he hz b, hamiltonianCurvatureForm_apply, hR]
  set σ' := deriv (e ∘ c.symm) (c z)
  set τ' := deriv (c ∘ e.symm) (e z)
  have hn : Complex.normSq σ' * Complex.normSq τ' = 1 := by
    rw [← Complex.normSq_mul, hinv, Complex.normSq_one]
  have harea : (starRingEnd ℂ (τ' * a) * (τ' * b)).im =
      Complex.normSq τ' * (starRingEnd ℂ a * b).im := by
    simp only [map_mul, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  rw [harea]
  linear_combination (ω.hamiltonianCurvatureInChart K e (e z) x * (starRingEnd ℂ a * b).im) * hn

/-! ### The Floer equation in holomorphic charts -/

/-- The Floer equation $`(du - X_K)^{0,1} = 0` for a map $`u : S \to M` at {lean}`z`, read in the
chart {lean}`e` of {lean}`S`: the perturbed derivative $`du - X_K` of the coordinate expression
$`u \circ e^{-1}`, for the components of the perturbation read in {lean}`e`, is complex linear at
{lean}`e z` for the structure {lean}`J z (u z)`. -/
def IsFloerAtInChart (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M)
    (e : OpenPartialHomeomorph S ℂ) (z : S) : Prop :=
  IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (ω.perturbedMFDeriv
      (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
      (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
      (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm)
      (Complex.equivRealProdCLM (e z))).toLinearMap

theorem isFloerAtInChart_def (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M)
    (e : OpenPartialHomeomorph S ℂ) (z : S) :
    ω.IsFloerAtInChart K J u e z ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
          (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
          (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm)
          (Complex.equivRealProdCLM (e z))).toLinearMap :=
  Iff.rfl

variable {J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : S → M}

/-- One direction of {forward}`TauCeti.SmoothTwoForm.isFloerAtInChart_iff_isFloerAtInChart`. -/
private theorem IsFloerAtInChart.of_isFloerAtInChart (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hz : z ∈ e.source) (hz' : z ∈ e'.source) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hK : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) (K z) (u z))
    (h : ω.IsFloerAtInChart K J u e' z) : ω.IsFloerAtInChart K J u e z := by
  set τ := e' ∘ e.symm
  set w := Complex.equivRealProdCLM (e z)
  have hez : e.symm (e z) = z := e.left_inv hz
  have hwζ : Complex.equivRealProdCLM.symm w = e z :=
    Complex.equivRealProdCLM.symm_apply_apply (e z)
  have hζ : e z ∈ (e.symm.trans e').source := e.toPartialEquiv.mem_symm_trans_source hz hz'
  have hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source := by rwa [hwζ]
  have hτ : HasDerivAt τ (deriv τ (e z)) (Complex.equivRealProdCLM.symm w) := by
    rw [hwζ]
    exact hasDerivAt_symm_trans he he' hζ
  have hφw : realChart τ w = Complex.equivRealProdCLM (e' z) := by
    rw [TauCeti.Complex.realChart_equivRealProdCLM]
    simp [τ, hez]
  have hez' : Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e' z)) = e' z :=
    Complex.equivRealProdCLM.symm_apply_apply (e' z)
  -- The regularity needed by the naturality of the perturbed derivative, at `e' z`.
  have hu' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm)
      (realChart τ w) := by
    rw [hφw]
    exact mdifferentiableAt_comp_symm_comp_equivRealProdCLM_symm he' hz' hu
  have hKv : ∀ v : ℂ, MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm (realChart τ w)) y v)
      ((u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm) (realChart τ w)) := fun v ↦ by
    simp only [hφw, hez', comp_apply, e'.left_inv hz', perturbationInChart_apply]
    exact hK.clm_apply mdifferentiableAt_const
  have h' : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv
        (fun w y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm w) y 1)
        (fun w y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm w) y Complex.I)
        (u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm) (realChart τ w)).toLinearMap := by
    rw [hφw]
    exact h
  have key := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    (TauCeti.Complex.hasFDerivAt_realChart hτ).differentiableAt hu' (hKv 1) (hKv Complex.I)
    (isComplexLinearMap_fderiv_realChart hτ) h'
  obtain ⟨hs, ht⟩ := components_eventuallyEq_perturbationPullback (K := K) he he' hw
  rw [IsFloerAtInChart, ω.perturbedMFDeriv_congr_perturbation _ hs.eq_of_nhds ht.eq_of_nhds,
    ω.perturbedMFDeriv_congr_of_eventuallyEq _ _
      (comp_symm_comp_equivRealProdCLM_symm_eventuallyEq_comp_realChart u hw)]
  exact key

/-- *The Floer equation does not depend on the holomorphic chart.* At a point {lean}`z` in the
sources of two holomorphic charts {lean}`e` and {lean}`e'`, a map {lean}`u`, differentiable at
{lean}`z`, solves the Floer equation read in {lean}`e` exactly when it solves the equation read in
{lean}`e'`, provided the perturbation at {lean}`z` is differentiable in the target point at
{lean}`u z`. -/
theorem isFloerAtInChart_iff_isFloerAtInChart (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hz : z ∈ e.source) (hz' : z ∈ e'.source) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hK : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) (K z) (u z)) :
    ω.IsFloerAtInChart K J u e z ↔ ω.IsFloerAtInChart K J u e' z :=
  ⟨IsFloerAtInChart.of_isFloerAtInChart ω he' he hz' hz hu hK,
    IsFloerAtInChart.of_isFloerAtInChart ω he he' hz hz' hu hK⟩

/-- The Floer equation $`(du - X_K)^{0,1} = 0` for a map $`u : S \to M` at a point {lean}`z` of a
Riemann surface: the equation read in the preferred chart at {lean}`z`. By
{forward}`TauCeti.SmoothTwoForm.isFloerAt_iff_isFloerAtInChart`, when {lean}`u` is differentiable at
{lean}`z` and {lean}`K z` is differentiable at {lean}`u z`, it may be read in any holomorphic chart
at {lean}`z`. -/
def IsFloerAt (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M) (z : S) : Prop :=
  ω.IsFloerAtInChart K J u (chartAt ℂ z) z

theorem isFloerAt_def (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M) (z : S) :
    ω.IsFloerAt K J u z ↔ ω.IsFloerAtInChart K J u (chartAt ℂ z) z :=
  Iff.rfl

/-- The Floer equation on a Riemann surface, for a map {lean}`u` differentiable at {lean}`z` and a
perturbation {lean}`K z` differentiable at {lean}`u z`, may be read in any holomorphic chart at
{lean}`z`. -/
theorem isFloerAt_iff_isFloerAtInChart [IsManifold 𝓘(ℂ) 1 S] (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (hz : z ∈ e.source)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hK : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) (K z) (u z)) :
    ω.IsFloerAt K J u z ↔ ω.IsFloerAtInChart K J u e z :=
  isFloerAtInChart_iff_isFloerAtInChart ω (IsManifold.chart_mem_maximalAtlas z) he
    (mem_chart_source ℂ z) hz hu hK

end SmoothTwoForm

end TauCeti
