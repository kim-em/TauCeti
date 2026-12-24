/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Integration
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence theorem on a manifold without boundary

On a $`C^2` manifold without boundary with a $`C^1` Riemannian metric, the divergence of a
compactly supported $`C^1` vector field has integral zero against the Riemannian volume:

$`\int \operatorname{div} X \, dV = 0`.

Integrating the product rule $`\operatorname{div}(f X) = f \operatorname{div} X + df(X)` then gives
the integration-by-parts formulas for the divergence and the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \circ \operatorname{grad}`:

$`\int f \operatorname{div} X \, dV = -\int df(X) \, dV`,
$`\int f \Delta g \, dV = -\int \langle \operatorname{grad} f, \operatorname{grad} g \rangle \, dV`,
$`\int f \Delta g \, dV = \int (\Delta f) g \, dV`.

These identities underlie the energy (weak) formulation of second-order operators on closed
manifolds. No orientation is used: the measure is the orientation-free
{name}`TauCeti.riemannianVolume`.

## Main results

* {forward}`TauCeti.Manifold.integral_divergence_eq_zero`: the divergence theorem
  $`\int \operatorname{div} X \, dV = 0`.
* {forward}`TauCeti.Manifold.integral_laplaceBeltrami_eq_zero`: $`\int \Delta f \, dV = 0` for a
  compactly supported $`C^2` function $`f`.
* {forward}`TauCeti.Manifold.integral_le_integral_of_neg_laplaceBeltrami_div_two_add_le`: if
  $`-\Delta u / 2 + D \le f` for a compactly supported $`C^2` function $`u`, then
  $`\int D \, dV \le \int f \, dV`.
* {forward}`TauCeti.Manifold.integral_mul_divergence`,
  {forward}`TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right`:
  $`\int f \operatorname{div} X \, dV = -\int df(X) \, dV` when $`f` or $`X` has compact support.
* {forward}`TauCeti.Manifold.integral_mvfderiv_mul`: integration by parts along a vector field,
  $`\int df(X) g \, dV = -\int f (dg(X) + (\operatorname{div} X) g) \, dV` when $`f` or $`g` has
  compact support.
* {forward}`TauCeti.Manifold.integral_mul_laplaceBeltrami`,
  {forward}`TauCeti.Manifold.integral_mul_laplaceBeltrami_of_hasCompactSupport_right`: Green's first
  identity
  $`\int f \Delta g \, dV = -\int \langle \operatorname{grad} f, \operatorname{grad} g \rangle \, dV`
  when $`f` or $`g` has compact support.
* {forward}`TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left`: Green's second identity
  $`\int f \Delta g \, dV = \int (\Delta f) g \, dV`.
* {forward}`TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul`:
  $`L^2`-orthogonality of $`C^2` Laplace–Beltrami eigenfunctions with distinct eigenvalues.

## Implementation notes

The proof is chart by chart. In the chart at $`\alpha`, with chart frame $`e_1, \ldots, e_n`, volume
density $`\rho` and frame coefficients $`X^k`, the coordinate formula
$`\rho \operatorname{div} X = \sum_k \partial_k (\rho X^k)`
({name}`TauCeti.chartVolumeDensity_mul_divergence`) turns the integral of the divergence of a field
supported in the chart into a sum of integrals of partial derivatives of compactly supported $`C^1`
functions on the model space, each of which vanishes. A finite partition of unity built from
{name}`HasCompactSupport.exists_subordinate_vectorField_sum` reduces a general compactly supported
field to finitely many such fields on any $`C^2` Hausdorff Lindelöf manifold with a $`C^1` metric.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013),
  Chapter 16 (the divergence theorem, Theorem 16.32, and Green's identities).
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the divergence and the Riemannian density).
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Chart

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {α : M} {X : (x : M) → TangentSpace I x}

private abbrev finChartFlux (α : M) (X : (x : M) → TangentSpace I x)
    (k : Fin (Module.finrank ℝ E)) : E → ℝ :=
  (Module.finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) α) α X k

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The divergence theorem for a compactly supported field whose support lies in one chart. -/
private theorem integral_divergence_eq_zero_of_tsupport_subset
    (hX : ContMDiff I I.tangent 1 (T% X)) (hK : IsCompact (tsupport (α := E) X))
    (hKs : tsupport (α := E) X ⊆ (chartAt H α).source) :
    ∫ x, divergence I X x ∂riemannianVolume I M = 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hρ : ContMDiffOn I 𝓘(ℝ) 1 (chartVolumeDensity (I := I) α) (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartVolumeDensity (I := I) (n := 1) α
  have hflux_data := (Module.finBasis ℝ E).contDiffOn_hasCompactSupport_chartFlux
    hρ hX.contMDiffOn hK hKs
  have hflux (k : Fin (Module.finrank ℝ E)) : ContDiff ℝ 1 (finChartFlux α X k) :=
    contDiffOn_univ.1 <| I.range_eq_univ ▸ (hflux_data k).1
  have hfluxc (k : Fin (Module.finrank ℝ E)) : HasCompactSupport (finChartFlux α X k) :=
    (hflux_data k).2.1
  have hKs' : tsupport (α := E) X ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have himage := ((extChartAt I α).mapsTo.mono_left hKs').image_subset
  have hint (k : Fin (Module.finrank ℝ E)) :
      Integrable (fun z ↦ fderiv ℝ (finChartFlux α X k) z (Module.finBasis ℝ E k))
        (Module.finBasis ℝ E).addHaar :=
    ((hflux k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hfluxc k).fderiv_apply ℝ _)
  -- Move the integral to the chart target, where the integrand is the coordinate divergence of
  -- the fluxes, and then to the whole model space, off whose target the fluxes vanish nearby.
  rw [integral_riemannianVolume_eq_setIntegral_of_support_subset
    (Function.support_subset_iff'.2 fun x hx ↦
      divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hKs h))]
  simp_rw [smul_eq_mul]
  rw [setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet fun z hz ↦
      (sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence α hz
        ((hX _).mdifferentiableAt one_ne_zero)).symm,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [fderiv_of_notMem_tsupport ℝ (f := finChartFlux α X k)
        (fun h ↦ hz (himage ((hflux_data k).2.2 h))), zero_apply],
    integral_finsetSum _ fun k _ ↦ hint k]
  -- Each partial derivative of a compactly supported `C¹` function integrates to zero.
  exact Finset.sum_eq_zero fun k _ ↦ integral_apply_eq_zero_of_hasFDerivAt_off_countable
    countable_empty (hflux k).continuous (hfluxc k)
    (fun z _ ↦ ((hflux k).differentiable one_ne_zero z).hasFDerivAt) _

end Chart

variable [IsManifold I 2 M] [T2Space M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {X : (x : M) → TangentSpace I x}

/-- *The divergence theorem* on a manifold without boundary: the divergence of a compactly
supported $`C^1` vector field has integral zero against the Riemannian volume. -/
theorem integral_divergence_eq_zero (hX : ContMDiff I I.tangent 1 (T% X))
    (hc : HasCompactSupport (β := E) X) :
    ∫ x, divergence I X x ∂riemannianVolume I M = 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  obtain ⟨ι, _, c, Y, hY, hK, hsub, hsum⟩ :=
    hc.exists_subordinate_vectorField_sum I hX fun x _ ↦ chart_source_mem_nhds H x
  have hdiv (x : M) : divergence I X x = ∑ i, divergence I (Y i) x := by
    rw [← divergence_finsetSum I Finset.univ Y x fun i _ ↦ (hY i x).mdifferentiableAt one_ne_zero]
    exact congrArg (divergence I · x) (funext hsum)
  rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),
    integral_finsetSum _ fun i _ ↦ integrable_divergence (hY i) (hK i)]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_divergence_eq_zero_of_tsupport_subset (hY i) (hK i) (hsub i)

/-- *Integration by parts for the divergence*: for a compactly supported $`C^1` function {lean}`f`
and a $`C^1` vector field {lean}`X` on a manifold without boundary,
$`\int f \operatorname{div} X \, dV = -\int df(X) \, dV`. -/
theorem integral_mul_divergence {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) (hX : ContMDiff I I.tangent 1 (T% X)) :
    ∫ x, f x * divergence I X x ∂riemannianVolume I M =
      -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M := by
  rw [integral_mul_divergence_eq_integral_divergence_smul_sub_of_hasCompactSupport_left hf hfc hX,
    integral_divergence_eq_zero (X := fun x ↦ f x • X x) (hf.smul_section hX)
      (hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)),
    zero_sub]

/-- *Integration by parts for the divergence*, for a compactly supported field: for a $`C^1`
function {lean}`f` and a compactly supported $`C^1` vector field {lean}`X` on a manifold without
boundary, $`\int f \operatorname{div} X \, dV = -\int df(X) \, dV`. -/
theorem integral_mul_divergence_of_hasCompactSupport_right {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hX : ContMDiff I I.tangent 1 (T% X))
    (hXc : HasCompactSupport (β := E) X) :
    ∫ x, f x * divergence I X x ∂riemannianVolume I M =
      -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M := by
  rw [integral_mul_divergence_eq_integral_divergence_smul_sub_of_hasCompactSupport_right hf hX hXc,
    integral_divergence_eq_zero (X := fun x ↦ f x • X x) (hf.smul_section hX)
      (hXc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)),
    zero_sub]

/-- *Integration by parts along a vector field*: for $`C^1` functions {lean}`f` and {lean}`g`, one
of which has compact support, and a $`C^1` vector field {lean}`X` on a manifold without boundary,
$`\int df(X) g \, dV = -\int f (dg(X) + (\operatorname{div} X) g) \, dV`. Thus the formal transpose
of differentiation along {lean}`X` is $`g \mapsto -dg(X) - (\operatorname{div} X) g`. -/
theorem integral_mvfderiv_mul {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hg : ContMDiff I 𝓘(ℝ) 1 g) (hX : ContMDiff I I.tangent 1 (T% X))
    (hfg : HasCompactSupport f ∨ HasCompactSupport g) :
    ∫ x, mvfderiv I f x (X x) * g x ∂riemannianVolume I M =
      -∫ x, f x * (mvfderiv I g x (X x) + divergence I X x * g x) ∂riemannianVolume I M := by
  have hgX : ContMDiff I I.tangent 1 (T% (fun x ↦ g x • X x)) := hg.smul_section hX
  have h : ∫ x, f x * divergence I (fun x ↦ g x • X x) x ∂riemannianVolume I M =
      -∫ x, mvfderiv I f x (g x • X x) ∂riemannianVolume I M := by
    rcases hfg with hfc | hgc
    · exact integral_mul_divergence hf hfc hgX
    · exact integral_mul_divergence_of_hasCompactSupport_right hf hgX
        (hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _))
  have hpt (x : M) : f x * divergence I (fun x ↦ g x • X x) x =
      f x * (mvfderiv I g x (X x) + divergence I X x * g x) := by
    have hdiv : divergence I (fun x ↦ g x • X x) x =
        g x * divergence I X x + mvfderiv I g x (X x) :=
      divergence_smul_function I g X x ((hg x).mdifferentiableAt one_ne_zero)
        ((hX x).mdifferentiableAt one_ne_zero)
    rw [hdiv]
    ring
  simp_rw [hpt, map_smul, smul_eq_mul] at h
  rw [h, neg_neg]
  simp_rw [mul_comm (g _)]

/-- The Laplace--Beltrami operator of a compactly supported $`C^2` function on a manifold
without boundary has integral zero against the Riemannian volume. -/
theorem integral_laplaceBeltrami_eq_zero {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hfc : HasCompactSupport f) :
    ∫ x, laplaceBeltrami I f x ∂riemannianVolume I M = 0 := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simp only [laplaceBeltrami_def]
  exact integral_divergence_eq_zero
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) (hfc.mgradient I)

/-- *Integrating a differential inequality* on a manifold without boundary: if a compactly supported
$`C^2` function {lean}`u` and integrable functions {lean}`D` and {lean}`f` satisfy
$`-\Delta u / 2 + D \le f` everywhere, with the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \circ \operatorname{grad}`, then $`\int D \, dV \le \int f \, dV`: the
Laplacian integrates to zero. -/
theorem integral_le_integral_of_neg_laplaceBeltrami_div_two_add_le {u D f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (huc : HasCompactSupport u)
    (hD : Integrable D (riemannianVolume I M)) (hf : Integrable f (riemannianVolume I M))
    (h : ∀ x, -laplaceBeltrami I u x / 2 + D x ≤ f x) :
    ∫ x, D x ∂riemannianVolume I M ≤ ∫ x, f x ∂riemannianVolume I M := by
  have hΔ : Integrable (laplaceBeltrami I u) (riemannianVolume I M) :=
    (continuous_laplaceBeltrami hu).integrable_of_hasCompactSupport (huc.laplaceBeltrami I)
  have hle := integral_mono hD (g := fun x ↦ f x + laplaceBeltrami I u x / 2)
    (hf.add (hΔ.div_const 2)) fun x ↦ by linarith [h x]
  rwa [integral_add hf (hΔ.div_const 2), integral_div, integral_laplaceBeltrami_eq_zero hu huc,
    zero_div, add_zero] at hle

/-- *Green's first identity* on a manifold without boundary: for a compactly supported $`C^1`
function {lean}`f` and a $`C^2` function {lean}`g`,
$`\int f \Delta g \, dV = -\int \langle \operatorname{grad} f, \operatorname{grad} g \rangle \, dV`.
-/
theorem integral_mul_laplaceBeltrami {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    ∫ x, f x * laplaceBeltrami I g x ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simp only [laplaceBeltrami_def, inner_mgradient]
  exact integral_mul_divergence hf hfc (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))

/-- *Green's first identity* on a manifold without boundary, for a compactly supported Laplacian
argument: for a $`C^1` function {lean}`f` and a compactly supported $`C^2` function {lean}`g`,
$`\int f \Delta g \, dV = -\int \langle \operatorname{grad} f, \operatorname{grad} g \rangle \, dV`.
-/
theorem integral_mul_laplaceBeltrami_of_hasCompactSupport_right {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (hgc : HasCompactSupport g) :
    ∫ x, f x * laplaceBeltrami I g x ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simp only [laplaceBeltrami_def, inner_mgradient]
  exact integral_mul_divergence_of_hasCompactSupport_right hf
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) (hgc.mgradient I)

/-- The energy identity for a compactly supported $`C^2` eigenfunction of the scalar Laplacian
on a manifold without boundary, using the convention $`\Delta f = -\lambda f`. -/
theorem integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
    {f : M → ℝ} {lam : ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hfc : HasCompactSupport f)
    (heig : ∀ x, laplaceBeltrami I f x = -lam * f x) :
    ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M =
      lam * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  have h := integral_mul_laplaceBeltrami (hf.of_le (by norm_num)) hfc hf
  simp only [heig, real_inner_self_eq_norm_sq] at h
  have hfun : (fun x ↦ f x * (-lam * f x)) = fun x ↦ -lam * f x ^ 2 := by
    ext x
    ring
  rw [hfun, integral_const_mul] at h
  linarith

/-- *Green's second identity* on a manifold without boundary: for a compactly supported $`C^2`
function {lean}`f` and a $`C^2` function {lean}`g`,
$`\int f \Delta g \, dV = \int (\Delta f) g \, dV`. -/
theorem integral_mul_laplaceBeltrami_right_eq_left {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hfc : HasCompactSupport f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    ∫ x, f x * laplaceBeltrami I g x ∂riemannianVolume I M =
      ∫ x, laplaceBeltrami I f x * g x ∂riemannianVolume I M := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simp_rw [mul_comm (laplaceBeltrami I f _), laplaceBeltrami_def]
  rw [integral_mul_divergence (hf.of_le (by norm_num)) hfc
      (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])),
    integral_mul_divergence_of_hasCompactSupport_right (hg.of_le (by norm_num))
      (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) (hfc.mgradient I)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (inner_mgradient_right _).symm.trans (inner_mgradient _)

/-- *Orthogonality of Laplace–Beltrami eigenfunctions with distinct eigenvalues*: on a manifold
without boundary, if {lean}`f` and {lean}`g` are $`C^2` functions with {lean}`f` compactly supported
satisfying $`\Delta f = -\lambda_1 f` and $`\Delta g = -\lambda_2 g` for $`\lambda_1 \ne \lambda_2`,
then $`\int f g \, dV = 0`. -/
theorem integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul {f g : M → ℝ} {lam₁ lam₂ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hfc : HasCompactSupport f) (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hlam₁ : ∀ x, laplaceBeltrami I f x = -lam₁ * f x)
    (hlam₂ : ∀ x, laplaceBeltrami I g x = -lam₂ * g x) (hne : lam₁ ≠ lam₂) :
    ∫ x, f x * g x ∂riemannianVolume I M = 0 := by
  have hgreen := integral_mul_laplaceBeltrami_right_eq_left hf hfc hg
  have hL : (fun x ↦ f x * laplaceBeltrami I g x) = fun x ↦ -lam₂ * (f x * g x) := by
    ext x; rw [hlam₂]; ring
  have hR : (fun x ↦ laplaceBeltrami I f x * g x) = fun x ↦ -lam₁ * (f x * g x) := by
    ext x; rw [hlam₁]; ring
  rw [hL, hR, integral_const_mul, integral_const_mul] at hgreen
  have hmul : (lam₁ - lam₂) * ∫ x, f x * g x ∂riemannianVolume I M = 0 := by linarith
  exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne)

end TauCeti.Manifold
