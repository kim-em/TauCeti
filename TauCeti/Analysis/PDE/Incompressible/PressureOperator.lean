/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Fourier.RieszTransform.Distribution
import TauCeti.Analysis.InnerProductSpace.Harmonic.LiouvilleLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import scripts.DocRoles

set_option doc.verso true

/-!
# The pressure operator

Let $`E` be a finite-dimensional real inner product space of dimension $`d`. For a matrix field
$`F`, a map from $`E` to the continuous $`\mathbb{R}`-linear maps from $`E` to $`E`, in $`L^p`,
$`1 < p < \infty`, with entries $`F_{jk} = \langle e_j, F e_k \rangle` in an orthonormal basis, the
*pressure operator* is

$`\Pi F = \sum_{j,k} R_j R_k F_{jk}`,

where the $`R_j` are the Riesz transforms. It solves the Poisson equation
$`-\Delta(\Pi F) = \partial_j \partial_k F_{jk}` in distributions. The pressure of an incompressible
flow with velocity $`u` solves this equation for $`F = u \otimes u`, and $`\Pi` is also the nonlocal
part of the Leray projection on $`L^p`.

## The argument

On $`L^2`, the Riesz transforms act on real functions through the complex ones, and the $`L^p` bound
for the Riesz transforms extends $`\Pi` from $`L^2 \cap L^p` to $`L^p`. The Poisson equation holds
on $`L^2` ({name}`TauCeti.integral_laplacian_smul_rieszTransform_rieszTransform`), and both of its
sides are continuous on $`L^p`, so it holds there too. Paired with a test function $`\varphi`, the
right-hand side $`\partial_j \partial_k F_{jk}` is the integral of
$`\sum_{j,k} \partial_j \partial_k \varphi \, F_{jk} = \operatorname{tr}(D(\nabla \varphi) F)`,
which does not refer to a basis ({name}`TestFunction.trace_fderiv_gradient_comp_eq_sum`).

For $`E` nontrivial, solutions of the Poisson equation in Lebesgue spaces are unique, even when they
lie in different spaces ({name}`MeasureTheory.MemLp.ae_eq_of_integral_laplacian_smul_eq`). So
$`\Pi F` is characterized by its equation ({forward}`TauCeti.ae_eq_pressureOperator_iff`). It
follows that $`\Pi F` depends neither on the exponent nor on the basis, and that explicit pressures
can be checked by differentiation.

## Main declarations

* {forward}`TauCeti.pressureOperator`: the pressure operator $`\Pi` on $`L^p`, $`1 < p < \infty`.
* {forward}`TauCeti.integral_laplacian_mul_pressureOperator`:
  $`-\Delta(\Pi F) = \partial_j \partial_k F_{jk}` in distributions.
* {forward}`TauCeti.ae_eq_pressureOperator_iff`: for $`E` nontrivial, $`\Pi F` is the only solution
  in a Lebesgue space $`L^r`, $`1 \le r < \infty`;
  {forward}`TauCeti.ae_eq_pressureOperator_rankOne_iff` is the case $`F = v \otimes u` with $`v`
  constant.
* {forward}`TauCeti.pressureOperator_ae_eq`: the pressure operators on different $`L^p` agree.
* {forward}`TauCeti.pressureOperator_smul_id`: $`\Pi(f \cdot 1) = -f` for $`E` nontrivial.
* {forward}`TauCeti.pressureOperator_translateLp` and
  {forward}`TauCeti.HasWeakLineDerivOn.pressureOperator`: $`\Pi` commutes with translations, hence
  with weak derivatives.
* {forward}`TauCeti.integral_laplacian_mul_pressureOperator_of_hasWeakLineDerivOn`: the Poisson
  equation for the pressure $`\Pi(\partial_v F)` of a weak derivative, tested against
  $`\Delta \psi`.
* {forward}`TauCeti.ofRealLI_pressureOperator_eq_sum_rieszTransform`: on $`L^2`,
  $`\Pi F = \sum_{j,k} R_j R_k F_{jk}` in every orthonormal basis.
* {forward}`TauCeti.norm_pressureOperator_le_of_ae_eq_rankOne` and
  {forward}`TauCeti.norm_pressureOperator_two_le_of_ae_eq_rankOne`: Hölder bounds for
  $`\Pi(u \otimes v)`; for $`u, v \in L^4`, $`\|\Pi(u \otimes v)\|_2 \le d^2 \|u\|_4 \|v\|_4`.

## References

* T. Tao, _254A, Notes 2: Weak solutions of the Navier–Stokes equations_, 2018.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, §1.3.
-/

public section

noncomputable section

open InnerProductSpace Laplacian LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions ENNReal NNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞}

/-! ### Construction -/

/-- The entry {lean}`fun A : E →L[ℝ] E ↦ ⟪v, A w⟫` of an operator on {lean}`E`. -/
private def entryCLM (v w : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  innerSL ℝ v ∘L ContinuousLinearMap.apply ℝ E w

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem entryCLM_apply (v w : E) (A : E →L[ℝ] E) : entryCLM v w A = ⟪v, A w⟫ := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_entryCLM_apply_le {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (A : E →L[ℝ] E) :
    ‖entryCLM v w A‖ ≤ ‖A‖ := by
  rw [entryCLM_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  simpa [hv, hw] using A.le_opNorm w

/-- The composition $`R_v R_w` of two Riesz transforms, as an operator on real functions. -/
private def realRieszTransform₂ (v w : E) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  Lp.reCLM ℂ 2 volume ∘L (rieszTransform ℂ v ∘L rieszTransform ℂ w).restrictScalars ℝ ∘L
    (Lp.ofRealLI ℂ 2 volume).toContinuousLinearMap

private theorem realRieszTransform₂_apply (v w : E) (f : Lp ℝ 2 (volume : Measure E)) :
    realRieszTransform₂ v w f = Lp.reCLM ℂ 2 volume
      (rieszTransform ℂ v (rieszTransform ℂ w (Lp.ofRealLI ℂ 2 volume f))) := by
  simp [realRieszTransform₂]

/-- $`R_v R_w` maps real functions to real functions: for real {lean}`f`, the complex function
$`R_v R_w f` equals its real part, {lean}`realRieszTransform₂ v w f`. -/
private theorem ofRealLI_realRieszTransform₂ (v w : E) (f : Lp ℝ 2 (volume : Measure E)) :
    Lp.ofRealLI ℂ 2 volume (realRieszTransform₂ v w f) =
      rieszTransform ℂ v (rieszTransform ℂ w (Lp.ofRealLI ℂ 2 volume f)) := by
  rw [realRieszTransform₂_apply]
  exact Lp.ofRealLI_reCLM_of_mem_selfAdjoint ⟨_, by simp [selfAdjoint.mem_iff]⟩

variable {ι : Type*} [Fintype ι]

/-- The pressure operator $`F \mapsto \sum_{j,k} R_j R_k F_{jk}` on $`L^2`, in an orthonormal basis.
-/
private def pressureOperatorTwo (b : OrthonormalBasis ι ℝ E) :
    Lp (E →L[ℝ] E) 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  ∑ j, ∑ k, realRieszTransform₂ (b j) (b k) ∘L (entryCLM (b j) (b k)).compLpL 2 volume

/-- $`\|R_v R_w f\|_p \le C \|f\|_p` for unit vectors $`v` and $`w` and real $`f`. -/
private theorem exists_eLpNorm_realRieszTransform₂_le [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {v w : E}, ‖v‖ = 1 → ‖w‖ = 1 → ∀ f : Lp ℝ 2 (volume : Measure E),
      eLpNorm (realRieszTransform₂ v w f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp₁ hp
  refine ⟨C * C, fun {v w} hv hw f ↦ ?_⟩
  have hunit {z : E} (hz : ‖z‖ = 1) (g : Lp ℂ 2 (volume : Measure E)) :
      eLpNorm (rieszTransform ℂ z g) p volume ≤ C * eLpNorm g p volume := by
    have hz' : ‖z‖₊ = 1 := NNReal.eq hz
    simpa [hz'] using hC z g
  set g := Lp.ofRealLI ℂ 2 volume f
  calc eLpNorm (realRieszTransform₂ v w f) p volume
      ≤ eLpNorm (rieszTransform ℂ v (rieszTransform ℂ w g)) p volume := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_reCLM (rieszTransform ℂ v (rieszTransform ℂ w g))] with x hx
        rw [realRieszTransform₂_apply, hx]
        exact RCLike.norm_re_le_norm _
    _ ≤ C * (C * eLpNorm g p volume) := (hunit hv _).trans (by gcongr; exact hunit hw g)
    _ ≤ (C * C : ℝ≥0) * eLpNorm f p volume := by
        rw [ENNReal.coe_mul, mul_assoc]
        gcongr
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) f] with x hx
        simp [g, hx]

/-- $`\|\Pi F\|_p \le C \|F\|_p` for $`F \in L^2`. -/
private theorem exists_eLpNorm_pressureOperatorTwo_le (b : OrthonormalBasis ι ℝ E)
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ F : Lp (E →L[ℝ] E) 2 (volume : Measure E),
      eLpNorm (pressureOperatorTwo b F) p volume ≤ C * eLpNorm F p volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun F ↦ ?_⟩
    have hF : F = 0 := ((subsingleton_Lp_iff ENNReal.ofNat_ne_top).2
      (.inl inferInstance)).elim _ _
    rw [hF, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 volume), eLpNorm_zero]
    exact zero_le
  obtain ⟨C, hC⟩ := exists_eLpNorm_realRieszTransform₂_le (E := E) hp₁ hp
  refine ⟨∑ _j : ι, ∑ _k : ι, C, fun F ↦ ?_⟩
  have hterm (j k) : eLpNorm (realRieszTransform₂ (b j) (b k)
      ((entryCLM (b j) (b k)).compLpL 2 volume F)) p volume ≤ C * eLpNorm F p volume := by
    refine (hC (b.norm_eq_one j) (b.norm_eq_one k) _).trans ?_
    gcongr
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(entryCLM (b j) (b k)).coeFn_compLpL F] with x hx
    rw [hx]
    exact norm_entryCLM_apply_le (b.norm_eq_one j) (b.norm_eq_one k) _
  have hsum : pressureOperatorTwo b F =ᵐ[volume] ∑ j, ∑ k,
      ⇑(realRieszTransform₂ (b j) (b k) ((entryCLM (b j) (b k)).compLpL 2 volume F)) := by
    simp only [pressureOperatorTwo, sum_apply, ContinuousLinearMap.comp_apply]
    exact (Lp.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun j _ ↦ Lp.coeFn_finsetSum _ _)
  rw [eLpNorm_congr_ae hsum]
  push_cast [Finset.sum_mul]
  exact (eLpNorm_sum_le hp₁.le).trans (Finset.sum_le_sum fun j _ ↦
    (eLpNorm_sum_le hp₁.le).trans (Finset.sum_le_sum fun k _ ↦ hterm j k))

/-- The *pressure operator* $`\Pi F = \sum_{j,k} R_j R_k F_{jk}` on matrix fields in $`L^p`,
$`1 < p < \infty`. It is the continuous extension from $`L^2 \cap L^p` of this sum of compositions
of Riesz transforms, and {forward}`TauCeti.ae_eq_pressureOperator_iff` characterizes it without
reference to a basis or to $`L^2`. -/
def pressureOperator [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E) :=
  (pressureOperatorTwo (stdOrthonormalBasis ℝ E)).toLinearMap.strongTypeExtension
    (exists_eLpNorm_pressureOperatorTwo_le (stdOrthonormalBasis ℝ E) hp₁ hp).choose
    (fun F _ ↦ (exists_eLpNorm_pressureOperatorTwo_le _ hp₁ hp).choose_spec F)

/-! ### The Poisson equation -/

/-- $`\Delta(R_v R_w f) = -\partial_v \partial_w f` in distributions, for real $`f \in L^2`. -/
private theorem integral_laplacian_mul_realRieszTransform₂ (v w : E)
    (f : Lp ℝ 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * realRieszTransform₂ v w f x = -∫ x, (∂_{v} (∂_{w} φ)) x * f x := by
  set g := Lp.ofRealLI ℂ 2 volume f
  set G := rieszTransform ℂ v (rieszTransform ℂ w g)
  have h := congrArg Complex.reCLM
    (integral_laplacian_smul_rieszTransform_rieszTransform v w g φ)
  rw [map_neg, ← Complex.reCLM.integral_comp_comm
      (φ.integrable_laplacian_smul_of_memLp le_top (Lp.memLp G)),
    ← Complex.reCLM.integral_comp_comm
      ((∂_{v} (∂_{w} φ)).integrable_smul_of_memLp (Lp.memLp g))] at h
  refine (integral_congr_ae ?_).trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [Lp.coeFn_reCLM G] with x hx
    simp [realRieszTransform₂_apply, g, G, hx]
  · filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) f] with x hx
    simp [g, hx]

variable [Fact (1 ≤ p)]

/-- The functional $`F \mapsto \sum_{j,k} \int \partial_j \partial_k \varphi \, F_{jk}`, the pairing
of $`\partial_j \partial_k F_{jk}` with the test function {lean}`φ`.
-/
private def hessianPairingCLM (b : OrthonormalBasis ι ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] ℝ :=
  ∑ j, ∑ k, TestFunction.lpPairingCLM (.mul ℝ ℝ) p volume (∂_{b j} (∂_{b k} φ)) ∘L
    (entryCLM (b j) (b k)).compLpL p volume

/-- The pairing of $`\partial_j \partial_k F_{jk}` with a test function does not depend on the
basis. -/
private theorem hessianPairingCLM_apply (b : OrthonormalBasis ι ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ))
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    hessianPairingCLM b φ F =
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  have hint (j k) : Integrable fun x ↦ (∂_{b j} (∂_{b k} φ)) x * ⟪b j, F x (b k)⟫ := by
    simpa only [smul_eq_mul, Function.comp_apply, entryCLM_apply] using
      (∂_{b j} (∂_{b k} φ)).integrable_smul_of_memLp
        ((entryCLM (b j) (b k)).comp_memLp' (Lp.memLp F))
  simp only [TestFunction.trace_fderiv_gradient_comp_eq_sum b]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  simp only [hessianPairingCLM, sum_apply, ContinuousLinearMap.comp_apply,
    TestFunction.lpPairingCLM_apply, ContinuousLinearMap.mul_apply']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
  filter_upwards [(entryCLM (b j) (b k)).coeFn_compLpL F] with x hx
  rw [hx, entryCLM_apply]

/-- The Poisson equation for the pressure operator on $`L^2`. -/
private theorem integral_laplacian_mul_pressureOperatorTwo (b : OrthonormalBasis ι ℝ E)
    (F : Lp (E →L[ℝ] E) 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * pressureOperatorTwo b F x = -hessianPairingCLM b φ F := by
  suffices h : TestFunction.lpPairingCLM (.mul ℝ ℝ) 2 volume (laplacianCLM ℝ E _ φ)
      (pressureOperatorTwo b F) = -hessianPairingCLM b φ F by simpa using h
  simp only [pressureOperatorTwo, hessianPairingCLM, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, TestFunction.lpPairingCLM_apply,
    ContinuousLinearMap.mul_apply', TestFunction.laplacianCLM_apply,
    integral_laplacian_mul_realRieszTransform₂, Finset.sum_neg_distrib]

/-- On $`L^2 \cap L^p`, the pressure operator is the one defined on $`L^2`. -/
private theorem coeFn_pressureOperator_of_memLp_two (hp₁ : 1 < p) (hp : p ≠ ∞)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) (hF : MemLp F 2 volume) :
    pressureOperator hp₁ hp F =ᵐ[volume]
      pressureOperatorTwo (stdOrthonormalBasis ℝ E) (hF.toLp F) := by
  have hFp : MemLp (hF.toLp F) p volume := (Lp.memLp F).ae_eq hF.coeFn_toLp.symm
  have h : hFp.toLp (hF.toLp F) = F := Lp.ext (hFp.coeFn_toLp.trans hF.coeFn_toLp)
  conv_lhs => rw [← h]
  exact LinearMap.strongTypeExtension_apply_of_memLp _ _ _ hp _ hFp

/-- *The Poisson equation for the pressure.* For $`F \in L^p`,
$`-\Delta(\Pi F) = \partial_j \partial_k F_{jk}` in distributions:
$`\int \Delta\varphi \, \Pi F = -\int \operatorname{tr}(D(\nabla\varphi) F)` for every test function
{lean}`φ`, where
$`\operatorname{tr}(D(\nabla\varphi) F) = \sum_{j,k} \partial_j \partial_k \varphi \, F_{jk}` in
every orthonormal basis ({name}`TestFunction.trace_fderiv_gradient_comp_eq_sum`). -/
theorem integral_laplacian_mul_pressureOperator (hp₁ : 1 < p) (hp : p ≠ ∞)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * pressureOperator hp₁ hp F x =
      -∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  -- Both sides are continuous in `F ∈ Lᵖ`, so `F ∈ L²` suffices.
  suffices h : TestFunction.lpPairingCLM (.mul ℝ ℝ) p volume (laplacianCLM ℝ E _ φ) ∘L
      pressureOperator hp₁ hp = -hessianPairingCLM (p := p) (stdOrthonormalBasis ℝ E) φ by
    simpa [hessianPairingCLM_apply] using DFunLike.congr_fun h F
  refine Lp.continuousLinearMap_ext_of_memLp hp (r := 2) fun G hG₂ ↦ ?_
  have h := integral_laplacian_mul_pressureOperatorTwo (stdOrthonormalBasis ℝ E) (hG₂.toLp G) φ
  rw [hessianPairingCLM_apply] at h
  simp only [ContinuousLinearMap.comp_apply, neg_apply, TestFunction.lpPairingCLM_apply,
    ContinuousLinearMap.mul_apply', TestFunction.laplacianCLM_apply, hessianPairingCLM_apply]
  rw [integral_congr_ae ((coeFn_pressureOperator_of_memLp_two hp₁ hp G hG₂).mono
      fun x hx ↦ congrArg _ hx), h]
  exact congrArg Neg.neg (integral_congr_ae (hG₂.coeFn_toLp.mono fun x hx ↦ by simp only [hx]))

/-- *The pressure is characterized by its Poisson equation.* For {lean}`E` nontrivial and
$`F \in L^p`, the pressure $`\Pi F` is the only function in a Lebesgue space $`L^r`,
$`1 \le r < \infty`, that solves $`-\Delta q = \partial_j \partial_k F_{jk}` in distributions. The
exponent {lean}`r` need not be {lean}`p`. -/
theorem ae_eq_pressureOperator_iff [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) {q : E → ℝ} {r : ℝ≥0∞} (hr₁ : 1 ≤ r)
    (hr : r ≠ ∞) (hq : MemLp q r volume) :
    q =ᵐ[volume] pressureOperator hp₁ hp F ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x * q x =
        -∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ?_⟩
  · rw [← integral_laplacian_mul_pressureOperator hp₁ hp F φ]
    exact integral_congr_ae (h.mono fun x hx ↦ congrArg _ hx)
  · exact hq.ae_eq_of_integral_laplacian_smul_eq hr₁ hr Fact.out hp (Lp.memLp _) fun φ ↦
      (h φ).trans (integral_laplacian_mul_pressureOperator hp₁ hp F φ).symm

/-- *The pressure does not depend on the exponent*: if $`F \in L^p \cap L^q`, then the pressure
operators on $`L^p` and on $`L^q` send {lean}`F` to the same function. -/
theorem pressureOperator_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hp₁ : 1 < p) (hp : p ≠ ∞) (hq₁ : 1 < q)
    (hq : q ≠ ∞) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    {G : Lp (E →L[ℝ] E) q (volume : Measure E)} (hFG : F =ᵐ[volume] G) :
    pressureOperator hp₁ hp F =ᵐ[volume] pressureOperator hq₁ hq G := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hF : F = 0 :=
      ((subsingleton_Lp_iff hp).2 (.inl inferInstance)).elim _ _
    have hG : G = 0 :=
      ((subsingleton_Lp_iff hq).2 (.inl inferInstance)).elim _ _
    rw [hF, hG, map_zero, map_zero]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  refine (ae_eq_pressureOperator_iff hq₁ hq G Fact.out hp (Lp.memLp _)).2 fun φ ↦ ?_
  rw [integral_laplacian_mul_pressureOperator]
  exact congrArg Neg.neg (integral_congr_ae (hFG.mono fun x hx ↦ by simp only [hx]))

/-- *The pressure of a scalar multiple of the identity* is
$`\Pi(f \cdot 1) = \sum_j R_j R_j f = -f`, for {lean}`E` nontrivial. -/
theorem pressureOperator_smul_id [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure E)) :
    pressureOperator hp₁ hp
      ((ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ E)).compLp f) = -f := by
  refine (Lp.ext ?_).symm
  refine (ae_eq_pressureOperator_iff hp₁ hp _ Fact.out hp (Lp.memLp _)).2 fun φ ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg f, (ContinuousLinearMap.toSpanSingleton ℝ
    (ContinuousLinearMap.id ℝ E)).coeFn_compLp f] with x h₁ h₂
  rw [h₁, h₂, laplacian_eq_trace_iteratedGradientChain_one]
  simp [mul_comm]

/-- *The pressure of $`v \otimes u`, for a constant vector {lean}`v`.* For {lean}`E` nontrivial and
$`u \in L^p`, the function $`\Pi(v \otimes u) = \sum_k R_v R_k u_k` is the only function in a
Lebesgue space $`L^r`, $`1 \le r < \infty`, that solves
$`-\Delta q = \partial_v (\operatorname{div} u)` in distributions, that is,
$`\int \Delta\varphi \, q = -\int \langle u, \nabla(\partial_v \varphi) \rangle` for every test
function $`\varphi`. -/
theorem ae_eq_pressureOperator_rankOne_iff [Nontrivial E] (hp₁ : 1 < p) (hp : p ≠ ∞) (v : E)
    (u : Lp E p (volume : Measure E)) {q : E → ℝ} {r : ℝ≥0∞} (hr₁ : 1 ≤ r) (hr : r ≠ ∞)
    (hq : MemLp q r volume) :
    q =ᵐ[volume] pressureOperator hp₁ hp
        ((rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u) ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, Δ (φ : E → ℝ) x * q x =
        -∫ x, ⟪u x, ∇ (∂_{v} φ : 𝓓((⊤ : Opens E), ℝ)) x⟫ := by
  rw [ae_eq_pressureOperator_iff hp₁ hp _ hr₁ hr hq]
  refine forall_congr' fun φ ↦ ?_
  have h : ∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L
      (rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u x : E →L[ℝ] E) =
      ∫ x, ⟪u x, ∇ (∂_{v} φ : 𝓓((⊤ : Opens E), ℝ)) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [(rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).coeFn_compLp u] with x hx
    rw [hx, comp_rankOne, trace_rankOne,
      TestFunction.fderiv_gradient_apply]
  rw [h]

/-! ### Translations and weak derivatives -/

/-- *The pressure operator commutes with translations*:
$`\Pi (F (\cdot + a)) = (\Pi F) (\cdot + a)`. -/
theorem pressureOperator_translateLp (hp₁ : 1 < p) (hp : p ≠ ∞) (a : E)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    pressureOperator hp₁ hp (volume.translateLp p a F) =
      volume.translateLp p a (pressureOperator hp₁ hp F) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton (Lp (E →L[ℝ] E) p (volume : Measure E)) :=
      (subsingleton_Lp_iff hp).2 (.inl inferInstance)
    rw [Subsingleton.elim F 0, map_zero, map_zero, map_zero]
  -- `(ΠF)(· + a)` solves the Poisson equation for `F (· + a)`: test the equation for `F` against
  -- the translate `φ (· - a)` and change variables.
  refine (Lp.ext ((ae_eq_pressureOperator_iff hp₁ hp _ Fact.out hp (Lp.memLp _)).2
    fun φ ↦ ?_)).symm
  let ψ : 𝓓((⊤ : Opens E), ℝ) := translateTestFunction (h := a) (fun _ _ ↦ Opens.mem_top _) φ
  have hΔ (y : E) : Δ (ψ : E → ℝ) y = Δ (φ : E → ℝ) (y - a) := by
    rw [show (ψ : E → ℝ) = fun y ↦ φ (y - a) from funext (translateTestFunction_apply _ φ)]
    simpa only [← sub_eq_add_neg] using congrFun (laplacian_comp_add_right (φ : E → ℝ) (-a)) y
  have hD (y : E) : fderiv ℝ (∇ (ψ : E → ℝ)) y = fderiv ℝ (∇ (φ : E → ℝ)) (y - a) :=
    fderiv_gradient_translateTestFunction _ φ y
  have h := integral_laplacian_mul_pressureOperator hp₁ hp F ψ
  simp only [hΔ, hD] at h
  have h₁ := Measure.integral_translateLp (fun x (y : ℝ) ↦ Δ (φ : E → ℝ) x * y) a
    (pressureOperator hp₁ hp F)
  have h₂ := Measure.integral_translateLp
    (fun x (A : E →L[ℝ] E) ↦ LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L A : E →L[ℝ] E))
    a F
  rw [h₁, h₂, h]

/-- *The pressure operator commutes with weak derivatives*: if $`F \in L^p` has weak derivative
$`F' \in L^p` in the direction {lean}`v` on the whole space, then $`\Pi F` has weak derivative
$`\Pi F'`. -/
theorem HasWeakLineDerivOn.pressureOperator (hp₁ : 1 < p) (hp : p ≠ ∞)
    {F F' : Lp (E →L[ℝ] E) p (volume : Measure E)} {v : E}
    (h : HasWeakLineDerivOn volume ⊤ F F' v) :
    HasWeakLineDerivOn volume ⊤ (TauCeti.pressureOperator hp₁ hp F)
      (TauCeti.pressureOperator hp₁ hp F') v :=
  h.map_of_translateLp _ (pressureOperator_translateLp hp₁ hp) hp hp

/-- *The pressure of a weak derivative*: if {lean}`F'` is the weak derivative of {lean}`F` in the
direction {lean}`v`, then
$`\int \Delta\psi \, \Pi(F') = -\int \Delta(\partial_v \psi) \, \Pi F = \int \operatorname{tr}(D(\nabla \partial_v \psi) F)`
for every test function {lean}`ψ`. -/
theorem integral_laplacian_mul_pressureOperator_of_hasWeakLineDerivOn (hp₁ : 1 < p)
    (hp : p ≠ ∞) {F F' : Lp (E →L[ℝ] E) p (volume : Measure E)} {v : E}
    (h : HasWeakLineDerivOn volume ⊤ F F' v) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (ψ : E → ℝ) x * pressureOperator hp₁ hp F' x =
      ∫ x, LinearMap.trace ℝ E
        (fderiv ℝ (∇ (∂_{v} ψ : 𝓓((⊤ : Opens E), ℝ))) x ∘L F x : E →L[ℝ] E) := by
  have h₁ := (h.pressureOperator hp₁ hp).integral_lineDeriv_smul_eq_neg_integral_smul
    (laplacianCLM ℝ E _ ψ)
  simp_rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_laplacianCLM,
    TestFunction.laplacianCLM_apply, smul_eq_mul, integral_laplacian_mul_pressureOperator] at h₁
  rw [integral_laplacian_mul_pressureOperator]
  linarith

/-! ### The Riesz transforms -/

/-- The pressure operator on $`L^2` can be computed in every orthonormal basis. -/
private theorem pressureOperator_two_eq (b : OrthonormalBasis ι ℝ E) :
    pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top = pressureOperatorTwo b := by
  refine ContinuousLinearMap.ext fun F ↦ ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hF : F = 0 := ((subsingleton_Lp_iff ENNReal.ofNat_ne_top).2
      (.inl inferInstance)).elim _ _
    rw [hF, map_zero, map_zero]
  refine (Lp.ext ((ae_eq_pressureOperator_iff ENNReal.one_lt_two ENNReal.ofNat_ne_top F one_le_two
    ENNReal.ofNat_ne_top (Lp.memLp _)).2 fun φ ↦ ?_)).symm
  simpa only [hessianPairingCLM_apply] using integral_laplacian_mul_pressureOperatorTwo b F φ

/-- *The pressure operator in terms of the Riesz transforms.* For $`F \in L^2` and every orthonormal
basis $`e_j`, $`\Pi F = \sum_{j,k} R_j R_k F_{jk}` with $`F_{jk} = \langle e_j, F e_k \rangle`. The
Riesz transforms act on complex functions, and this identity of complex functions includes the
statement that the sum is real. -/
theorem ofRealLI_pressureOperator_eq_sum_rieszTransform (b : OrthonormalBasis ι ℝ E)
    (F : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    Lp.ofRealLI ℂ 2 volume (pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F) =
      ∑ j, ∑ k, rieszTransform ℂ (b j) (rieszTransform ℂ (b k) (Lp.ofRealLI ℂ 2 volume
        ((innerSL ℝ (b j) ∘L ContinuousLinearMap.apply ℝ E (b k)).compLp F))) := by
  simp only [pressureOperator_two_eq b, pressureOperatorTwo, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply,
    ofRealLI_realRieszTransform₂, entryCLM]

/-- The operator norm of the pressure operator on $`L^2` is at most $`d^2`, where $`d` is the
dimension of {lean}`E`. -/
theorem norm_pressureOperator_two_le :
    ‖pressureOperator (E := E) ENNReal.one_lt_two ENNReal.ofNat_ne_top‖ ≤
      Module.finrank ℝ E ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hR {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (f : Lp ℝ 2 (volume : Measure E)) :
      ‖realRieszTransform₂ v w f‖ ≤ ‖f‖ := by
    have hunit {z : E} (hz : ‖z‖ = 1) (g : Lp ℂ 2 (volume : Measure E)) :
        ‖rieszTransform ℂ z g‖ ≤ ‖g‖ := by
      simpa [hz] using (rieszTransform ℂ z).le_of_opNorm_le (norm_rieszTransform_le z) g
    rw [← (Lp.ofRealLI ℂ 2 volume).norm_map, ofRealLI_realRieszTransform₂,
      ← (Lp.ofRealLI ℂ 2 volume).norm_map f]
    exact (hunit hv _).trans (hunit hw _)
  rw [pressureOperator_two_eq b]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  have hterm (j k) : ‖realRieszTransform₂ (b j) (b k)
      ((entryCLM (b j) (b k)).compLpL 2 volume F)‖ ≤ ‖F‖ := by
    refine (hR (b.norm_eq_one j) (b.norm_eq_one k) _).trans (Lp.norm_le_norm_of_ae_le ?_)
    filter_upwards [(entryCLM (b j) (b k)).coeFn_compLpL F] with x hx
    rw [hx]
    exact norm_entryCLM_apply_le (b.norm_eq_one j) (b.norm_eq_one k) _
  simp only [pressureOperatorTwo, sum_apply, ContinuousLinearMap.comp_apply]
  refine (norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun k _ ↦ hterm j k).trans_eq ?_
  simp [sq, mul_assoc]

/-- *Hölder's inequality for the pressure of a tensor product*: if $`u \in L^r`, $`v \in L^s` and
$`1/p = 1/r + 1/s`, then $`\|\Pi(u \otimes v)\|_p \le \|\Pi\| \|u\|_r \|v\|_s`. Here $`\|\Pi\|` is
the operator norm of $`\Pi` on $`L^p`, which depends only on {lean}`E` and {lean}`p`. -/
theorem norm_pressureOperator_le_of_ae_eq_rankOne (hp₁ : 1 < p) (hp : p ≠ ∞) {r s : ℝ≥0∞}
    [r.HolderTriple s p] (u : Lp E r (volume : Measure E))
    (v : Lp E s (volume : Measure E)) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (u x) (v x)) :
    ‖pressureOperator hp₁ hp F‖ ≤ ‖pressureOperator (E := E) hp₁ hp‖ * (‖u‖ * ‖v‖) := by
  refine ContinuousLinearMap.le_opNorm_of_le (f := pressureOperator (E := E) hp₁ hp) ?_
  -- `F` is the Hölder product of `u` and `v` under the bilinear map `rankOne`, of norm `≤ 1`.
  -- Instance search finds the norm on `E →L[ℝ] E →L[ℝ] (E →L[ℝ] E)` only once the normed
  -- structure of the codomain `E →L[ℝ] E` is a local instance.
  let : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  set B : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := rankOne ℝ
  have hB : ‖B‖ ≤ 1 :=
    B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using (norm_rankOne x y).le
  rw [Lp.ext (hF.trans (B.coeFn_holder u v).symm)]
  -- `norm_nonneg` needs `Fact (1 ≤ r)`, which a Hölder triple does not provide.
  have hu : 0 ≤ ‖u‖ := Lp.coe_nnNorm u ▸ ‖u‖₊.coe_nonneg
  have hv : 0 ≤ ‖v‖ := Lp.coe_nnNorm v ▸ ‖v‖₊.coe_nonneg
  exact (B.norm_holder_apply_apply_le u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu hB) hv)

/-- *The pressure of a tensor product of $`L^4` fields* is square integrable:
$`\|\Pi(u \otimes v)\|_2 \le d^2 \|u\|_4 \|v\|_4`, where $`d` is the dimension of {lean}`E`. -/
theorem norm_pressureOperator_two_le_of_ae_eq_rankOne
    (u v : Lp E 4 (volume : Measure E)) {F : Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (u x) (v x)) :
    ‖pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F‖ ≤
      Module.finrank ℝ E ^ 2 * (‖u‖ * ‖v‖) := by
  have : (4 : ℝ≥0∞).HolderTriple 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  refine (norm_pressureOperator_le_of_ae_eq_rankOne _ _ u v hF).trans ?_
  exact mul_le_mul_of_nonneg_right norm_pressureOperator_two_le
    (mul_nonneg (Lp.coe_nnNorm u ▸ ‖u‖₊.coe_nonneg) (Lp.coe_nnNorm v ▸ ‖v‖₊.coe_nonneg))

end TauCeti
