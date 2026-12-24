/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# Local coordinate divergence-form representation of the Dirichlet form on $`H^1(M)`

Let $`M` be a closed smooth manifold equipped with a continuous Riemannian metric, its Riemannian
volume $`dV`, and the Sobolev space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`). Reading an
element $`w \in H^1(M)` in an extended chart around $`p \in M` produces a Euclidean Sobolev function
$`T w \in W^{1,2}(\Omega)`
({name}`TauCeti.Manifold.SobolevH1.exists_continuousLinearMap_w1p_extChartAt`). This file packages
the local coordinate bridge turning the Dirichlet form $`D(w, \cdot)` and weak elliptic equations
$`\Delta^+w + V w = f` into uniformly elliptic divergence-form equations on open coordinate domains
$`\Omega \subset \mathbb{R}^n`.

In the basis-adapted coordinates
$`\operatorname{euclideanEquivL}(\operatorname{finBasis}(\mathbb{R}, E)) \circ \operatorname{extChartAt}(I, p)`:

* The Dirichlet form becomes the divergence-form energy form with principal coefficient matrix
  $`a(y) = \sqrt{\det g(\psi(y))}\, g^{-1}(\psi(y))`
  ({forward}`TauCeti.Manifold.SobolevH1.chartMatrix`), where $`g` is the chart Gram matrix and
  $`\psi` is the inverse chart ({name}`TauCeti.Manifold.chartInvMap`).
* On a closed coordinate ball inside the chart target, $`a` is continuous and pointwise positive
  definite, hence uniformly elliptic
  ({name}`TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef`), and the chart volume
  density $`\rho` is bounded above and below by positive constants.
* Test functions $`\varphi \in \mathcal{D}(\Omega, \mathbb{R})` transplant to smooth functions
  $`\Phi \in C^{\infty}(M)` turning $`D(w, \Phi)` into
  $`\operatorname{energyFormH1}(a, 0, 0, T w, \varphi)` and $`\int_M f \Phi \, dV` into
  $`\int_\Omega \operatorname{chartWeighted}(p, f)\, \varphi`.
* Weak solutions $`w \in H^1(M)` of $`\Delta^+w + V w = f` with continuous $`V` and $`f \in L^2(M)`
  solve the corresponding Euclidean divergence-form equation against all of $`H^1_0(\Omega)`
  ({forward}`TauCeti.Manifold.SobolevH1.IsChartPDEData.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq`).
* When the metric is smooth, the coefficient matrix is smooth on the coordinate domain
  ({forward}`TauCeti.Manifold.SobolevH1.contDiffOn_chartMatrix`).

The imported module {module}`TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates` supplies
{name (full := TauCeti.Manifold.exists_testFunction_eq_chartInvMap)}`exists_testFunction_eq_chartInvMap`,
which reads a smooth function with compact support in $`\operatorname{chartSet}(p, U)` back as a
test function on $`U`.
{module}`TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates` supplies
smoothness of the chart density and weighted readings through
{name}`TauCeti.contDiffOn_chartVolumeDensity_chartInvMap` and
{name}`TauCeti.contDiffOn_chartWeighted`.

## Main definitions

* {forward}`TauCeti.Manifold.SobolevH1.chartMatrix`: the divergence-form principal coefficient
  matrix $`\rho(\psi y) \cdot G^{-1}(\psi y)`.
* {forward}`TauCeti.Manifold.SobolevH1.IsChartPDEData`: Prop-valued predicate asserting that
  $`(\Omega, T)` is a local divergence-form PDE chart around $`p \in M`.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.exists_isChartPDEData`: every point $`p \in M` admits a pair
  $`(\Omega, T)` satisfying
  {forward (full := TauCeti.Manifold.SobolevH1.IsChartPDEData)}`IsChartPDEData`. For a fixed $`p`
  and $`\Omega`, {forward}`TauCeti.Manifold.SobolevH1.IsChartPDEData.unique` gives uniqueness of
  $`T`.
* {forward}`TauCeti.Manifold.SobolevH1.dirichletForm_eq_energyFormH1_of_eq`: equality between the
  manifold Dirichlet form and the Euclidean divergence-form energy form on matching test functions.
* {forward}`TauCeti.Manifold.SobolevH1.IsChartPDEData.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq`:
  a weak solution of $`\Delta^+w + V w = f` solves the coordinate divergence-form equation against
  $`H^1_0`.

## References

* T. Aubin, _Some Nonlinear Problems in Riemannian Geometry_, Springer (1998), §3.7.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer (2001), Chapter 8.

## Attribution

Adapted from the chart bridge of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section CoordinatePDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ChartFields

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The divergence-form principal matrix field $`a(y) = \rho(\psi y) G^{-1}(\psi y)` in coordinates
at {lean}`p`. -/
def chartMatrix (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
    chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y)

/-- Unfolding lemma for {name}`chartMatrix`. -/
@[simp]
theorem chartMatrix_apply (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartMatrix (I := I) p y =
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
        chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y) :=
  (rfl)

end ChartFields

section Coefficients

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The coefficient field {lean}`chartMatrix (I := I) p` is continuous on any set mapped into the
chart target. -/
theorem continuousOn_chartMatrix (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hKt : MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target) :
    ContinuousOn (chartMatrix (I := I) p) K := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := 1) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  refine (continuousOn_chartVolumeDensity_chartInvMap p hKt).smul
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_)
  exact (contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) p i j).continuousOn.comp
    (continuousOn_chartInvMap p hKt)
    (mapsTo_chartInvMap_baseSet p hKt)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The coefficient field {lean}`chartMatrix (I := I) p` is positive definite at every point of the
chart target. -/
theorem posDef_chartMatrix (p : M) {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target) :
    (chartMatrix (I := I) p y).PosDef := by
  have hyb := mapsTo_chartInvMap_baseSet (I := I) p (s := {y}) (by simpa using hy) rfl
  rw [chartMatrix, chartInvGramMatrix_def]
  exact (posDef_chartGramMatrix p hyb).inv.smul (chartVolumeDensity_pos p hyb)

private theorem aestronglyMeasurable_chartMatrix_of_mapsTo (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) :
    AEStronglyMeasurable (chartMatrix (I := I) p) (volume.restrict (Ω : Set _)) := by
  let : PseudoMetrizableSpace (Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))
  exact (continuousOn_chartMatrix p hΩt).aestronglyMeasurable Ω.isOpen.measurableSet

private theorem memLp_energyIntegrand_chartMatrix_of_uniformlyEllipticOn (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {lam Lam : ℝ} (hell : PDE.UniformlyEllipticOn (Ω : Set _) (chartMatrix (I := I) p) lam Lam) :
    MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)) :=
  hell.memLp_energyIntegrand_zero_drift (gamma := 0)
    (aestronglyMeasurable_chartMatrix_of_mapsTo p hΩt) aestronglyMeasurable_const
    (fun _ _ ↦ by simp)

end Coefficients

section SmoothCoefficients

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of the coordinate coefficient matrix {lean}`chartMatrix (I := I) p` when the
Riemannian metric is smooth. -/
theorem contDiffOn_chartMatrix (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target)
    (i j : Fin (finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y ↦ chartMatrix (I := I) p y i j) s := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hG : ContDiffOn ℝ ∞
      (fun y ↦ chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y) i j) s :=
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j).comp
      (contMDiffOn_chartInvMap p hs) (mapsTo_chartInvMap_baseSet p hs)).contDiffOn
  simpa only [chartMatrix, Matrix.smul_apply, smul_eq_mul] using
    (contDiffOn_chartVolumeDensity_chartInvMap p hs).mul hG

end SmoothCoefficients

section ChartBridge

variable [CompactSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Identity between {lean}`dirichletForm w (ofSmooth Φ)` and the Euclidean
{name (full := TauCeti.PDE.energyFormH1)}`energyFormH1` when {lean}`Φ` is a smooth function
supported in $`\operatorname{chartSet}(p, \Omega)` that agrees with
$`\varphi \in \mathcal{D}(\Omega, \mathbb{R})` in coordinates. -/
theorem dirichletForm_eq_energyFormH1_of_eq [I.Boundaryless] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    (hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)))
    (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2)
    (hTg : ∀ u : C^∞⟮I, M; ℝ⟯, W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y)))
    (φ : 𝓓(Ω, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_ψ : ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y)
    (hΦ_U : tsupport (Φ : M → ℝ) ⊆ chartSet (I := I) p Ω) (w : SobolevH1 I M) :
    dirichletForm w (ofSmooth Φ) =
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hcont_lhs : Continuous fun w : SobolevH1 I M ↦ dirichletForm w (ofSmooth Φ) :=
    (dirichletForm.flip (ofSmooth Φ)).continuous
  have hcont_rhs : Continuous fun w : SobolevH1 I M ↦
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
    have hL : (fun w : SobolevH1 I M ↦ PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume Ω 2 φ)) =
        (((PDE.energyFormH1L hcoeff).flip (W1p.ofTestFunctionₗ volume Ω 2 φ)).comp T) :=
      funext fun w ↦ (PDE.energyFormH1L_apply hcoeff (T w) _).symm
    rw [hL]
    exact ContinuousLinearMap.continuous _
  refine induction_on w (isClosed_eq hcont_lhs hcont_rhs) fun u ↦ ?_
  rw [dirichletForm_ofSmooth, PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hgrad_supp : ∀ x, x ∉ chartSet (I := I) p Ω →
      ⟪mgradient I u x, mgradient I Φ x⟫_ℝ = 0 := fun x hxU ↦ by
    have hxΦ : x ∉ tsupport (Φ : M → ℝ) := fun h ↦ hxU (hΦ_U h)
    have hev : (Φ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hxΦ
    have hm0 : mgradient I (Φ : M → ℝ) x = 0 := by
      rw [mgradient_eq_zero_iff, hev.mvfderiv_eq, mvfderiv_eq_zero_iff]
      exact mfderiv_const
    rw [hm0, inner_zero_right]
  rw [integral_riemannianVolume_eq_setIntegral_chartWeighted p hΩt hgrad_supp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hTg u,
    gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with y hy hgu hgφ
  have hΦ_ev : (fun z ↦ Φ (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] (φ : _ → ℝ) :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hy) fun z hz ↦ hΦ_ψ z hz
  have hgradΦ : ∇ (fun z ↦ Φ (chartInvMap (I := I) p z)) y = ∇ (φ : _ → ℝ) y := by
    rw [gradient, gradient, hΦ_ev.fderiv_eq]
  rw [W1p.gradient_ofTestFunctionₗ, hgφ, hgu, chartWeighted_apply,
    inner_mgradient_eq_matrixBilinearForm p (hΩt hy), hgradΦ]
  simp [chartMatrix, PDE.matrixBilinearForm_apply, smul_eq_mul]

/-- Transplant a Euclidean test function $`\varphi \in \mathcal{D}(\Omega, \mathbb{R})` in
basis-adapted coordinates to $`\Phi \in C^{\infty}(M)`, transforming both {name}`dirichletForm` and
$`L^2(M)` pairings into coordinates. -/
private theorem exists_contMDiff_of_testFunction [I.Boundaryless] [T2Space M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    (hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)))
    (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2)
    (hTg : ∀ u : C^∞⟮I, M; ℝ⟯, W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y)))
    (φ : 𝓓(Ω, ℝ)) :
    ∃ Φ : C^∞⟮I, M; ℝ⟯,
      (∀ w : SobolevH1 I M, dirichletForm w (ofSmooth Φ) =
        PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume Ω 2 φ)) ∧
      ∀ f : M → ℝ, ∫ x, f x * Φ x ∂riemannianVolume I M =
        ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * φ y := by
  have hφΩ : tsupport (φ : _ → ℝ) ⊆ (Ω : Set _) := φ.tsupport_subset
  obtain ⟨Φ₀, hΦ₀, -, hΦ₀supp, hΦ₀eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_comp_symm_eq (I := I) (n := ∞) (c := p)
      (finBasis ℝ E).euclideanEquivL
      φ.contDiff φ.hasCompactSupport fun y hy ↦ hΩt (hφΩ hy)
  let Φ : C^∞⟮I, M; ℝ⟯ := ⟨Φ₀, hΦ₀⟩
  have hΦ_coe (x : M) : Φ x = Φ₀ x := congrFun (ContMDiffMap.coeFn_mk Φ₀ hΦ₀) x
  have hΦ_ψ (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) (hy : y ∈ Ω) :
      Φ (chartInvMap (I := I) p y) = φ y := by
    rw [hΦ_coe, chartInvMap_apply, hΦ₀eq _ (hΩt hy)]
  have hΦ_U : tsupport (Φ : M → ℝ) ⊆ chartSet (I := I) p Ω := by
    refine hΦ₀supp.trans ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [chartInvMap_apply] using chartInvMap_mem_chartSet hΩt (hφΩ hy)
  refine ⟨Φ, dirichletForm_eq_energyFormH1_of_eq p hΩt hcoeff T hTg φ Φ hΦ_ψ hΦ_U, fun f ↦ ?_⟩
  have hf_supp : ∀ x, x ∉ chartSet (I := I) p Ω → f x * Φ x = 0 := fun x hxU ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hΦ_U h), mul_zero]
  rw [integral_riemannianVolume_eq_setIntegral_chartWeighted p hΩt hf_supp]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
  simpa only [Pi.mul_def, Function.comp_apply, hΦ_ψ y hy] using
    congrFun (chartWeighted_mul (I := I) p f (Φ : M → ℝ)) y

/-- Predicate asserting that $`(\Omega, T)` is a local divergence-form PDE chart at $`p \in M`
identifying {name}`dirichletForm` on $`H^1(M)` with the Euclidean divergence-form energy form
$`\operatorname{energyFormH1}(\operatorname{chartMatrix}(p), 0, 0)` on the open coordinate domain
{lean}`Ω`. -/
structure IsChartPDEData (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2) : Prop where
  /-- The coordinate image of {lean}`p` lies in {lean}`Ω`. -/
  mem_domain : (finBasis ℝ E).euclideanEquivL (extChartAt I p p) ∈ Ω
  /-- {lean}`(finBasis ℝ E).euclideanEquivL.symm` maps {lean}`Ω` into the chart target at {lean}`p`.
-/
  mapsTo_target : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target
  /-- The chart volume density is bounded below by a positive constant on {lean}`Ω`. -/
  exists_pos_le_density : ∃ m > 0,
    ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)
  /-- The chart volume density is bounded above in norm on {lean}`Ω`. -/
  exists_norm_density_le : ∃ M,
    ∀ y ∈ Ω, ‖chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)‖ ≤ M
  /-- {lean}`chartMatrix (I := I) p` is uniformly elliptic on {lean}`Ω`. -/
  exists_uniformlyEllipticOn : ∃ lam Lam,
    PDE.UniformlyEllipticOn (Ω : Set _) (chartMatrix (I := I) p) lam Lam
  /-- The value of {lean}`T w` agrees almost everywhere with
  $`\operatorname{toLp}(w) \circ \operatorname{chartInvMap}(p)`. -/
  value_ae_eq : ∀ w : SobolevH1 I M,
    W1p.value (T w) =ᵐ[volume.restrict (Ω : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y)
  /-- On smooth functions, the weak gradient of {lean}`T (ofSmooth u)` is the classical gradient. -/
  gradient_ofSmooth_ae_eq : ∀ u : C^∞⟮I, M; ℝ⟯,
    W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y))
  /-- Test function transplantation from $`\mathcal{D}(\Omega, \mathbb{R})` to $`C^{\infty}(M)`. -/
  exists_contMDiff_testFunction : ∀ φ : 𝓓(Ω, ℝ), ∃ Φ : C^∞⟮I, M; ℝ⟯,
    (∀ w : SobolevH1 I M, dirichletForm w (ofSmooth Φ) =
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ)) ∧
    ∀ f : M → ℝ, ∫ x, f x * Φ x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * φ y

section ChartData

variable {p : M} {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
  {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)

include d

/-- The density is continuous on the coordinate domain of a PDE chart. -/
theorem IsChartPDEData.continuousOn_density :
    ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) Ω :=
  continuousOn_chartVolumeDensity_chartInvMap p d.mapsTo_target

/-- The principal matrix is almost everywhere strongly measurable on the coordinate domain. -/
theorem IsChartPDEData.aestronglyMeasurable_chartMatrix :
    AEStronglyMeasurable (chartMatrix (I := I) p) (volume.restrict (Ω : Set _)) :=
  aestronglyMeasurable_chartMatrix_of_mapsTo p d.mapsTo_target

/-- Uniform ellipticity makes the principal energy integrand essentially bounded. -/
theorem IsChartPDEData.memLp_energyIntegrand :
    MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)) := by
  obtain ⟨_, _, hell⟩ := d.exists_uniformlyEllipticOn
  exact memLp_energyIntegrand_chartMatrix_of_uniformlyEllipticOn p d.mapsTo_target hell

end ChartData

/-- At a fixed point and on a fixed coordinate domain, the value law determines the Sobolev
chart map uniquely. -/
theorem IsChartPDEData.unique {p : M} {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T S : SobolevH1 I M →L[ℝ] W1p volume Ω 2}
    (hT : IsChartPDEData (I := I) p Ω T) (hS : IsChartPDEData (I := I) p Ω S) : T = S :=
  ContinuousLinearMap.ext fun w ↦ W1p.ext_value (Lp.ext ((hT.value_ae_eq w).trans
    (hS.value_ae_eq w).symm))

/-- Existence of a local divergence-form PDE chart $`(\Omega, T)` around any point $`p \in M`. -/
theorem exists_isChartPDEData [I.Boundaryless] [T2Space M] (p : M) :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2),
      IsChartPDEData (I := I) p Ω T := by
  obtain ⟨Ω₀, hpΩ₀, hΩ₀t, T₀, hT₀s, hT₀v⟩ :=
    exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p (finBasis ℝ E).euclideanEquivL
  let z₀ := (finBasis ℝ E).euclideanEquivL (extChartAt I p p)
  obtain ⟨δ, hδ, hKΩ₀⟩ := nhds_basis_closedBall.mem_iff.1 (Ω₀.isOpen.mem_nhds hpΩ₀)
  let K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := closedBall z₀ δ
  let Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨ball z₀ δ, isOpen_ball⟩
  have hKcomp : IsCompact K := isCompact_closedBall z₀ δ
  have hKne : K.Nonempty := ⟨z₀, mem_closedBall_self hδ.le⟩
  have hΩK : (Ω : Set _) ⊆ K := ball_subset_closedBall
  have hΩΩ₀ : Ω ≤ Ω₀ := hΩK.trans hKΩ₀
  have hKt : MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target :=
    hΩ₀t.mono_left hKΩ₀
  have hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target :=
    hKt.mono_left hΩK
  -- On the compact ball `K` the density is bounded above and below, and `a = chartMatrix p` is
  -- continuous and positive definite, hence uniformly elliptic.
  have hρ_contK := continuousOn_chartVolumeDensity_chartInvMap p hKt
  obtain ⟨y_min, hy_min, hρ_min⟩ := hKcomp.exists_isMinOn hKne hρ_contK
  have hm_pos : 0 < chartVolumeDensity (I := I) p (chartInvMap (I := I) p y_min) :=
    chartVolumeDensity_pos p (mapsTo_chartInvMap_baseSet p hKt hy_min)
  obtain ⟨y_max, -, hρ_max⟩ := hKcomp.exists_isMaxOn hKne hρ_contK.norm
  have ha_cont := continuousOn_chartMatrix p hKt
  have ha_pos : ∀ y ∈ K, (chartMatrix (I := I) p y).PosDef := fun y hy ↦
    posDef_chartMatrix p (hKt hy)
  obtain ⟨lam, Lam, hell⟩ :=
    PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef hKcomp ha_cont ha_pos
  replace hell := hell.mono_set hΩK
  have hTg : ∀ u : C^∞⟮I, M; ℝ⟯, W1p.gradient ((W1p.restrictL hΩΩ₀).comp T₀ (ofSmooth u))
      =ᵐ[volume.restrict (Ω : Set _)] ∇ (fun y ↦ u (chartInvMap (I := I) p y)) := fun u ↦ by
    simp only [chartInvMap_apply]
    exact (W1p.gradient_restrictL_ae hΩΩ₀ (T₀ (ofSmooth u))).trans
      (ae_restrict_of_ae_restrict_of_subset hΩΩ₀ (hT₀s u).2)
  have hcoeff := memLp_energyIntegrand_chartMatrix_of_uniformlyEllipticOn p hΩt hell
  exact ⟨Ω, (W1p.restrictL hΩΩ₀).comp T₀,
    ⟨mem_ball_self hδ, hΩt, ⟨_, hm_pos, fun y hy ↦ hρ_min (hΩK hy)⟩,
      ⟨_, fun y hy ↦ hρ_max (hΩK hy)⟩, ⟨lam, Lam, hell⟩,
      fun w ↦ by
        simp only [chartInvMap_apply]
        exact (W1p.value_restrictL_ae hΩΩ₀ (T₀ w)).trans
          (ae_restrict_of_ae_restrict_of_subset hΩΩ₀ (hT₀v w)), hTg,
      exists_contMDiff_of_testFunction p hΩt hcoeff ((W1p.restrictL hΩΩ₀).comp T₀) hTg⟩⟩

/-- The coordinate reading $`\rho (f \circ \psi)` of a function $`f \in L^r(M)` lies in $`L^r` of
the coordinate domain of the chart data {lean}`d`, since the chart density is bounded above and
below there. -/
theorem IsChartPDEData.memLp_chartWeighted {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {r : ℝ≥0∞} {f : M → ℝ} (hf : MemLp f r (riemannianVolume I M)) :
    MemLp (chartWeighted (I := I) p f) r (volume.restrict (Ω : Set _)) := by
  obtain ⟨m, hm, hρ_min⟩ := d.exists_pos_le_density
  obtain ⟨Mρ, hρ_max⟩ := d.exists_norm_density_le
  exact TauCeti.memLp_chartWeighted p d.mapsTo_target hm hρ_min hρ_max hf

/-- On an open set {lean}`U` inside the coordinate domain of the chart data {lean}`d`, the value of
the restricted chart reading {lean}`T w` is the reading $`w \circ \psi` of {lean}`w` in coordinates.
-/
theorem IsChartPDEData.value_restrictL_ae {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hUΩ : U ≤ Ω) (w : SobolevH1 I M) :
    W1p.value (W1p.restrictL hUΩ (T w)) =ᵐ[volume.restrict (U : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y) :=
  (W1p.value_restrictL_ae hUΩ (T w)).trans
    (ae_restrict_of_ae_restrict_of_subset hUΩ (d.value_ae_eq w))

/-- On an open subset of the chart domain, the weak gradient of a restricted smooth reading
agrees almost everywhere with its Euclidean gradient. -/
theorem IsChartPDEData.gradient_ofSmooth_restrictL_ae {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hUΩ : U ≤ Ω) (u : C^∞⟮I, M; ℝ⟯) :
    W1p.gradient (W1p.restrictL hUΩ (T (ofSmooth u))) =ᵐ[volume.restrict (U : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y)) :=
  (W1p.gradient_restrictL_ae hUΩ _).trans
    (ae_restrict_of_ae_restrict_of_subset hUΩ (d.gradient_ofSmooth_ae_eq u))

/-- The coordinate reading $`\rho (V \circ \psi)` of a continuous function {lean}`V` is bounded on
the coordinate domain of the chart data {lean}`d`, since the chart density is bounded there and
{lean}`V` is bounded on the compact manifold. -/
private theorem IsChartPDEData.exists_norm_chartWeighted_le {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V : M → ℝ} (hV : Continuous V) :
    ∃ C, ∀ y ∈ (Ω : Set _), ‖chartWeighted (I := I) p V y‖ ≤ C := by
  obtain ⟨Mρ, hρ_max⟩ := d.exists_norm_density_le
  obtain ⟨CV, hCV⟩ := (isCompact_range hV).isBounded.exists_norm_le
  refine ⟨Mρ * CV, fun y hy ↦ ?_⟩
  exact norm_chartWeighted_le_mul p (hρ_max y hy) (hCV _ (mem_range_self _))

/-- *The weak equation $`\Delta^+w + V w = f` in a chart, against test functions.* Read in the
coordinates of the chart data {lean}`d`, a weak solution $`w \in H^1(M)` of $`\Delta^+w + V w = f`
with continuous {lean}`V` weakly solves
$`-\operatorname{div}(a \nabla(w \circ \psi)) + \rho(V \circ \psi, w \circ \psi) = \rho(f \circ \psi)`
against test functions. -/
private theorem IsChartPDEData.energyFormH1_ofTestFunctionₗ_eq_of_dirichletForm_add_eq {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V f : M → ℝ} (hV : Continuous V) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) (φ : 𝓓(Ω, ℝ)) :
    PDE.energyFormH1 (chartMatrix (I := I) p) 0 (chartWeighted (I := I) p V) (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * φ y := by
  obtain ⟨Φ, hD, hI⟩ := d.exists_contMDiff_testFunction φ
  have hmass := PDE.energyFormH1_mass_add (b := 0) (c := 0) d.memLp_energyIntegrand
    (d.memLp_chartWeighted (hV.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace V)))
    (T w) (W1p.ofTestFunctionₗ volume Ω 2 φ)
  simp only [Pi.zero_apply, zero_add] at hmass
  -- In coordinates the potential term `∫ V w Φ dV` is the mass term `∫ ρ (V ∘ ψ) (w ∘ ψ) φ`.
  have hVw := hI fun x ↦ V x * toLp w x
  refine Eq.trans ?_ ((hw Φ).trans (hI f))
  rw [hmass, ← hD w, hVw]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [d.value_ae_eq w, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with y hy hφ
  rw [hy, hφ]
  exact congrArg (· * φ y) (congrFun (chartWeighted_mul (I := I) p V (toLp w : M → ℝ)) y).symm

/-- *The weak equation $`\Delta^+w + V w = f` in a chart.* Read in the coordinates of the chart data
{lean}`d`, a weak solution $`w \in H^1(M)` of $`\Delta^+w + V w = f` with continuous {lean}`V` and
$`f \in L^2(M)` weakly solves
$`-\operatorname{div}(a \nabla(w \circ \psi)) + \rho(V \circ \psi, w \circ \psi) = \rho(f \circ \psi)`
against all of $`H^1_0`. -/
theorem IsChartPDEData.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V f : M → ℝ} (hV : Continuous V)
    (hf : MemLp f 2 (riemannianVolume I M)) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) (v : W1p0 volume Ω 2) :
    PDE.energyFormH1 (chartMatrix (I := I) p) 0 (chartWeighted (I := I) p V) (T w)
        (v : W1p volume Ω 2) =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * W1p.value (v : W1p volume Ω 2) y := by
  -- With the mass `ρ (V ∘ ψ)` added, the coefficients of the energy form are still bounded.
  obtain ⟨lam, Lam, hell⟩ := d.exists_uniformlyEllipticOn
  obtain ⟨C, hC⟩ := d.exists_norm_chartWeighted_le hV
  have hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0
      (chartWeighted (I := I) p V y)) ⊤ (volume.restrict (Ω : Set _)) :=
    PDE.memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) hell.upper_nonneg
      d.aestronglyMeasurable_chartMatrix aestronglyMeasurable_const
      ((continuousOn_chartWeighted p d.mapsTo_target hV.continuousOn).aestronglyMeasurable
        Ω.isOpen.measurableSet)
      (fun _ hy η ξ ↦ hell.upper_bound hy η ξ) (fun _ _ ↦ by simp) hC
  have hF : MemLp (chartWeighted (I := I) p f) 2 (volume.restrict (Ω : Set _)) :=
    d.memLp_chartWeighted hf
  have hcongr (g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) :
      ∫ y in (Ω : Set _), hF.toLp _ y * g y =
        ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * g y :=
    integral_congr_ae (hF.coeFn_toLp.mono fun y hy ↦ congrArg (· * g y) hy)
  rw [← hcongr]
  exact (PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff _ (T w)).2
    (fun φ ↦ (d.energyFormH1_ofTestFunctionₗ_eq_of_dirichletForm_add_eq hV hw φ).trans
      (hcongr φ).symm) v

end ChartBridge

end CoordinatePDE

end SobolevH1

end TauCeti.Manifold
