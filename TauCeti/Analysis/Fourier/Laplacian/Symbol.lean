/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier symbols of the Laplacian and of its square root

In Mathlib's normalization of the Fourier transform,
$`\mathcal{F} f(\xi) = \int e^{-2\pi i \langle x, \xi \rangle} f(x) \, dx`, the derivative
$`\partial_v` is the Fourier multiplier with symbol $`2\pi i \langle \xi, v \rangle`, so the
Laplacian $`\Delta` is the Fourier multiplier with the real symbol $`-4\pi^2 \|\xi\|^2`, and its
nonnegative square root $`D = \sqrt{-\Delta}` is the Fourier multiplier with the real symbol
$`2\pi \|\xi\|`. These are the phases of the free Schrödinger propagator $`\exp(it\Delta)` and of
the half-wave propagators $`\exp(\pm itD)`.

The symbols are bundled as continuous maps, the form in which
{name (scope := "TauCeti.Analysis.Fourier.PhaseGroup")}`TauCeti.phasePropagator` takes its phase. On
Schwartz functions the Laplacian is the multiplier with symbol {forward}`TauCeti.laplacianSymbol`
({forward}`SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol`, from Mathlib's
{name}`SchwartzMap.laplacian_eq_fourierMultiplierCLM`). The symbol of $`D` is not smooth at the
origin, so $`D` is not a multiplier on Schwartz functions; its relation to the Laplacian is the
symbol identity $`(2\pi \|\xi\|)^2 = -(-4\pi^2 \|\xi\|^2)`
({forward}`TauCeti.sq_sqrtNegLaplacianSymbol`).

## Main declarations

* {forward}`TauCeti.laplacianSymbol`: the symbol $`-4\pi^2 \|\xi\|^2` of the Laplacian, nonpositive
  by {forward}`TauCeti.laplacianSymbol_nonpos`.
* {forward}`SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol`: on Schwartz functions,
  $`\Delta` is the Fourier multiplier with symbol {forward}`TauCeti.laplacianSymbol`.
* {forward}`SchwartzMap.fourier_laplacian_apply_eq_laplacianSymbol_smul`: pointwise on the Fourier
  side, $`\mathcal{F}(\Delta u)(\xi) = -4\pi^2 \|\xi\|^2 \mathcal{F} u(\xi)` for Schwartz functions
  $`u`.
* {forward}`TauCeti.hasTemperateGrowth_laplacianSymbol`: it has temperate growth.
* {forward}`TauCeti.sqrtNegLaplacianSymbol`: the symbol $`2\pi \|\xi\|` of $`\sqrt{-\Delta}`.
* {forward}`TauCeti.sq_sqrtNegLaplacianSymbol`: its square is the symbol of $`-\Delta`.
* {forward}`TauCeti.ae_sqrtNegLaplacianSymbol_ne_zero` shows that the symbol of $`D` is nonzero
  almost everywhere in positive dimension.
* {forward}`SchwartzMap.memLp_sqrtNegLaplacianSymbol_smul`: multiplying a Schwartz map by the symbol
  of $`D` yields an $`L^2` function.
* {forward}`SchwartzMap.sqrtNegLaplacianFourierToLp` and
  {forward}`SchwartzMap.coeFn_sqrtNegLaplacianFourierToLp`: the linear map sending Schwartz data to
  $`D \hat{f}` in $`L^2`, and its almost-everywhere formula.
* {forward}`SchwartzMap.continuous_sqrtNegLaplacianFourierToLp` proves continuity of the weighted
  Fourier transform from Schwartz space to $`L^2` for any complex normed target.
* {forward}`SchwartzMap.denseRange_sqrtNegLaplacianFourierToLp` proves that its range is dense in
  $`L^2` in positive dimension for any complex Hilbert target.
* {forward}`TauCeti.laplacian_fourier` and {forward}`TauCeti.laplacian_fourierInv`: the Laplacian of
  the Fourier integral $`\mathcal{F} h`, or $`\mathcal{F}^- h`, of a function $`h` with integrable
  moments of order at most two is the Fourier integral of $`-4\pi^2 \|\xi\|^2 h`. No smoothness of
  $`h` is needed.
* {forward}`MeasureTheory.Lp.laplacian_toTemperedDistribution_eq_iff`: for $`f, h \in L^2`, the
  distributional Laplacian of $`f` is $`h` exactly when
  $`\mathcal{F} h = -4\pi^2 \|\xi\|^2 \cdot \mathcal{F} f` almost everywhere, for the Fourier
  transform on $`L^2`.
* {forward}`MeasureTheory.Lp.laplacian_fourierMultiplierCLM_apply`: every $`L^2` Fourier multiplier
  commutes with $`\Delta`: if $`\Delta f = h \in L^2`, then $`\Delta(T_m f) = T_m h`.
* {forward}`MeasureTheory.Lp.re_inner_nonpos_of_laplacian_toTemperedDistribution_eq`: $`-\Delta` is
  nonnegative, $`\operatorname{re} \langle f, \Delta f \rangle \le 0` whenever $`\Delta f \in L^2`.
-/

public section

noncomputable section

open scoped Laplacian SchwartzMap FourierTransform ComplexInnerProductSpace ENNReal
open Real MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- The symbol $`\xi \mapsto -4\pi^2 \|\xi\|^2` of the Laplacian, in Mathlib's normalization of the
Fourier transform. -/
def laplacianSymbol : C(E, ℝ) :=
  ⟨fun ξ ↦ -(4 * π ^ 2 * ‖ξ‖ ^ 2), by fun_prop⟩

@[simp]
theorem laplacianSymbol_apply (ξ : E) : laplacianSymbol ξ = -(4 * π ^ 2 * ‖ξ‖ ^ 2) :=
  (rfl)

/-- The symbol of the Laplacian is nonpositive. -/
theorem laplacianSymbol_nonpos (ξ : E) : laplacianSymbol ξ ≤ 0 := by
  rw [laplacianSymbol_apply, neg_nonpos]
  positivity

/-- The symbol $`\xi \mapsto 2\pi \|\xi\|` of $`D = \sqrt{-\Delta}`, in Mathlib's normalization of
the Fourier transform. -/
def sqrtNegLaplacianSymbol : C(E, ℝ) :=
  ⟨fun ξ ↦ 2 * π * ‖ξ‖, by fun_prop⟩

@[simp]
theorem sqrtNegLaplacianSymbol_apply (ξ : E) : sqrtNegLaplacianSymbol ξ = 2 * π * ‖ξ‖ :=
  (rfl)

theorem sqrtNegLaplacianSymbol_nonneg (ξ : E) : 0 ≤ sqrtNegLaplacianSymbol ξ := by
  rw [sqrtNegLaplacianSymbol_apply]
  positivity

/-- $`D^2 = -\Delta` on the level of symbols. -/
theorem sq_sqrtNegLaplacianSymbol (ξ : E) :
    sqrtNegLaplacianSymbol ξ ^ 2 = -laplacianSymbol ξ := by
  rw [sqrtNegLaplacianSymbol_apply, laplacianSymbol_apply]
  ring

section Homogeneity

variable [NormedSpace ℝ E]

/-- The symbol of the Laplacian is homogeneous of degree $`2`. -/
theorem laplacianSymbol_smul (c : ℝ) (ξ : E) :
    laplacianSymbol (c • ξ) = c ^ 2 * laplacianSymbol ξ := by
  rw [laplacianSymbol_apply, laplacianSymbol_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The symbol of $`\sqrt{-\Delta}` is positively homogeneous of degree $`1`. -/
theorem sqrtNegLaplacianSymbol_smul (c : ℝ) (ξ : E) :
    sqrtNegLaplacianSymbol (c • ξ) = |c| * sqrtNegLaplacianSymbol ξ := by
  rw [sqrtNegLaplacianSymbol_apply, sqrtNegLaplacianSymbol_apply, norm_smul, Real.norm_eq_abs]
  ring

end Homogeneity

/-- Multiplication by {name}`sqrtNegLaplacianSymbol` sends Schwartz maps to $`L^2` for a measure
of temperate growth, even though the symbol need not be smooth at the origin. -/
theorem _root_.SchwartzMap.memLp_sqrtNegLaplacianSymbol_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopologyEither E F]
    (h : 𝓢(E, F)) (μ : Measure E) [μ.HasTemperateGrowth] :
    MemLp (fun ξ ↦ sqrtNegLaplacianSymbol ξ • h ξ) 2 μ := by
  have hc : Continuous (fun ξ ↦ sqrtNegLaplacianSymbol ξ • h ξ) :=
    sqrtNegLaplacianSymbol.continuous.smul h.continuous
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  have hw : Integrable (fun ξ ↦ (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖h ξ‖ ^ 2)) μ :=
    (h.integrable_norm_pow_mul_norm_sq (μ := μ) 2).const_mul ((2 * π) ^ 2)
  simpa only [norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, sqrtNegLaplacianSymbol_apply,
    mul_assoc] using hw

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The complex-linear map taking a Schwartz function to its $`L^2` Fourier displacement
$`D \hat{f}`. -/
def _root_.SchwartzMap.sqrtNegLaplacianFourierToLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] :
    𝓢(E, F) →ₗ[ℂ] Lp F 2 (volume : Measure E) where
  toFun f := ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _
  map_add' f g :=
    (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [Pi.add_apply, FourierTransform.fourier_add, add_apply, smul_add])).trans
      (MemLp.toLp_add _ _)
  map_smul' c f :=
    (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [Pi.smul_apply, FourierTransform.fourier_smul, smul_apply, smul_comm _ c])).trans
      (MemLp.toLp_const_smul c _)

/-- The weighted Fourier displacement is the {name}`MemLp.toLp` class of
$`\xi \mapsto D \xi \cdot \mathcal{F} f \xi`. -/
@[simp low]
theorem _root_.SchwartzMap.sqrtNegLaplacianFourierToLp_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) :
    SchwartzMap.sqrtNegLaplacianFourierToLp f =
      ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _ := by rfl

/-- The weighted Fourier displacement has representative
$`\xi \mapsto D \xi \cdot \mathcal{F} f \xi` almost everywhere. -/
theorem _root_.SchwartzMap.coeFn_sqrtNegLaplacianFourierToLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) :
    SchwartzMap.sqrtNegLaplacianFourierToLp f =ᵐ[volume]
      fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ := by
  rw [SchwartzMap.sqrtNegLaplacianFourierToLp_apply]
  exact ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).coeFn_toLp

/-- The symbol of $`\sqrt{-\Delta}` is nonzero almost everywhere in positive dimension. -/
theorem ae_sqrtNegLaplacianSymbol_ne_zero [Nontrivial E] :
    ∀ᵐ ξ : E ∂volume, sqrtNegLaplacianSymbol ξ ≠ 0 := by
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  rw [sqrtNegLaplacianSymbol_apply]
  positivity

open SchwartzMap FourierTransform in
/-- Continuity of the weighted Fourier transform from Schwartz space to $`L^2`. -/
theorem _root_.SchwartzMap.continuous_sqrtNegLaplacianFourierToLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Continuous (sqrtNegLaplacianFourierToLp : 𝓢(E, F) →ₗ[ℂ] Lp F 2 (volume : Measure E)) := by
  -- Dominate the nonsmooth weight by a smooth one acting continuously on Schwartz space.
  let w := fun ξ : E ↦ 2 * π * (1 + ‖ξ‖ ^ 2)
  have hw : w.HasTemperateGrowth := by unfold w; fun_prop
  let T := smulLeftCLM F w
  have hc : Continuous fun f : 𝓢(E, F) ↦ ‖(T (𝓕 f)).toLp 2 volume‖ :=
    (continuous_toLp.comp (T.continuous.comp continuous_fourier)).norm
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine squeeze_zero_norm' (a := fun f : 𝓢(E, F) ↦ ‖(T (𝓕 f)).toLp 2 volume‖)
    (Filter.Eventually.of_forall fun f ↦ ?_) ?_
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [f.coeFn_sqrtNegLaplacianFourierToLp,
      (T (𝓕 f)).coeFn_toLp two_ne_zero volume] with ξ hξ hT
    rw [hξ, hT, smulLeftCLM_apply hw, norm_smul, norm_smul, Real.norm_of_nonneg
      (sqrtNegLaplacianSymbol_nonneg ξ), sqrtNegLaplacianSymbol_apply, Real.norm_of_nonneg
      (by unfold w; positivity)]
    unfold w
    gcongr
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
  · simpa only [FourierTransform.fourier_zero, ← toLpCLM_apply (𝕜 := ℝ), map_zero,
      norm_zero] using
      hc.tendsto 0

open SchwartzMap FourierTransform InnerProductSpace in
/-- The weighted Fourier transforms of Schwartz functions are dense in $`L^2` in every
positive dimension, for any complex Hilbert target. -/
theorem _root_.SchwartzMap.denseRange_sqrtNegLaplacianFourierToLp [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    DenseRange (sqrtNegLaplacianFourierToLp : 𝓢(E, F) →ₗ[ℂ] Lp F 2 (volume : Measure E)) := by
  let T : 𝓢(E, F) →ₗ[ℂ] Lp F 2 (volume : Measure E) := sqrtNegLaplacianFourierToLp
  suffices Dense (T.range : Set (Lp F 2 (volume : Measure E))) from this
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  have hloc : LocallyIntegrable (fun ξ ↦ sqrtNegLaplacianSymbol ξ • g ξ) volume :=
    LocallyIntegrable.continuous_smul sqrtNegLaplacianSymbol.continuous
      ((Lp.memLp g).locallyIntegrable (by norm_num))
  -- Test against the inverse transform of every compactly supported ψ times a fixed vector.
  have hzero : (fun ξ ↦ sqrtNegLaplacianSymbol ξ • g ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hc ↦ ?_
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℂ _
      (hloc.integrable_smul_left_of_hasCompactSupport hψ.continuous hc) fun v ↦ ?_
    have hc' : HasCompactSupport (fun ξ ↦ ψ ξ • v) := hc.smul_right
    let φ := hc'.toSchwartzMap (by fun_prop)
    have ho := hg _ ⟨𝓕⁻ φ, rfl⟩
    rw [L2.inner_def] at ho
    refine (integral_congr_ae ?_).trans ho
    filter_upwards [(𝓕⁻ φ).coeFn_sqrtNegLaplacianFourierToLp] with ξ hξ
    dsimp only [T]
    rw [hξ, fourier_fourierInv_eq]
    simp [φ, inner_smul_right_eq_smul,
      inner_smul_left_eq_smul, smul_comm (ψ ξ)]
  apply Lp.eq_zero_iff_ae_eq_zero.2
  filter_upwards [hzero, ae_sqrtNegLaplacianSymbol_ne_zero (E := E)] with ξ hξ hne
  exact (smul_eq_zero.mp hξ).resolve_left hne

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of the Laplacian has temperate growth, so it is a Fourier multiplier on Schwartz
functions. -/
@[fun_prop]
theorem hasTemperateGrowth_laplacianSymbol : (laplacianSymbol : E → ℝ).HasTemperateGrowth := by
  have h : (laplacianSymbol : E → ℝ) = fun ξ ↦ -(4 * π ^ 2) * ‖ξ‖ ^ 2 := by
    ext ξ
    rw [laplacianSymbol_apply, neg_mul]
  rw [h]
  fun_prop

/-- On Schwartz functions, the Laplacian is the Fourier multiplier with symbol
{name}`TauCeti.laplacianSymbol`. -/
theorem _root_.SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol (f : 𝓢(E, F)) :
    Δ f = SchwartzMap.fourierMultiplierCLM F (laplacianSymbol : E → ℝ) f := by
  have h : (laplacianSymbol : E → ℝ) = (-(2 * π) ^ 2 : ℝ) • fun ξ : E ↦ ‖ξ‖ ^ 2 := by
    ext ξ
    simp only [laplacianSymbol_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, h,
    SchwartzMap.fourierMultiplierCLM_smul (Function.hasTemperateGrowth_norm_sq E),
    _root_.smul_apply]

omit [CompleteSpace F] in
/-- $`\mathcal{F}(\Delta u)(\xi) = -4\pi^2 \|\xi\|^2 \mathcal{F} u(\xi)` for Schwartz functions,
with the symbol of the Laplacian. -/
theorem _root_.SchwartzMap.fourier_laplacian_apply_eq_laplacianSymbol_smul (u : 𝓢(E, F))
    (ξ : E) : 𝓕 (Δ u) ξ = (laplacianSymbol ξ : ℂ) • 𝓕 u ξ := by
  rw [SchwartzMap.fourier_laplacian_apply, ← Complex.coe_smul]
  congr 1
  push_cast [laplacianSymbol_apply]
  ring

omit [CompleteSpace F] in
/-- *The Laplacian of a Fourier integral.* If {lean}`h` has integrable moments
$`\|\xi\|^n \|h(\xi)\|` of order $`n \le 2`, then the Laplacian of {lean}`𝓕 h` is the Fourier
integral of $`-4\pi^2 \|\xi\|^2 h`. -/
theorem laplacian_fourier {h : E → F} (hh : ∀ n ≤ 2, Integrable (fun ξ ↦ ‖ξ‖ ^ n * ‖h ξ‖))
    (hm : AEStronglyMeasurable h) :
    Δ (𝓕 h) = 𝓕 (fun ξ ↦ (laplacianSymbol ξ : ℂ) • h ξ) := by
  ext x
  have hint : Integrable fun v ↦ 𝐞 (-inner ℝ v x) •
      VectorFourier.fourierPowSMulRight (innerSL ℝ) h v 2 :=
    (Real.fourierIntegral_convergent_iff x).2
      (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hh 2 le_rfl) hm)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    Real.iteratedFDeriv_fourier (fun n hn ↦ hh n (by exact_mod_cast hn)) hm le_rfl]
  simp only [Real.fourier_eq, ContinuousMultilinearMap.integral_apply hint]
  rw [← integral_finsetSum _ fun i _ ↦ ?_]; swap
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) F _).integrable_comp hint
  congr 1 with v
  -- The second derivative of `𝐞 (-⟪v, x⟫)` along `bᵢ` is `(-2πi ⟪v, bᵢ⟫)²` times it, and the
  -- squares `⟪v, bᵢ⟫²` sum to `‖v‖²` over an orthonormal basis.
  have hsum : ∑ i, innerSL ℝ v ((stdOrthonormalBasis ℝ E) i) *
      innerSL ℝ v ((stdOrthonormalBasis ℝ E) i) = ‖v‖ ^ 2 := by
    simp only [innerSL_apply_apply, ← sq, (stdOrthonormalBasis ℝ E).sum_sq_inner_left]
  simp only [Circle.smul_def, smul_apply, VectorFourier.fourierPowSMulRight_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul, hsum]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  -- The scalar identity `(-2πi)² ‖v‖² = -4π² ‖v‖²`.
  push_cast [laplacianSymbol_apply]
  linear_combination (4 * π ^ 2 * ‖v‖ ^ 2 : ℂ) * Complex.I_sq

omit [CompleteSpace F] in
/-- *The Laplacian of an inverse Fourier integral.* If {lean}`h` has integrable moments
$`\|\xi\|^n \|h(\xi)\|` of order $`n \le 2`, then the Laplacian of $`\mathcal{F}^- h` is the inverse
Fourier integral of $`-4\pi^2 \|\xi\|^2 h`. -/
theorem laplacian_fourierInv {h : E → F} (hh : ∀ n ≤ 2, Integrable (fun ξ ↦ ‖ξ‖ ^ n * ‖h ξ‖))
    (hm : AEStronglyMeasurable h) :
    Δ (𝓕⁻ h) = 𝓕⁻ (fun ξ ↦ (laplacianSymbol ξ : ℂ) • h ξ) := by
  have hh' : ∀ n ≤ 2, Integrable (fun ξ ↦ ‖ξ‖ ^ n * ‖h (-ξ)‖) := fun n hn ↦ by
    simpa using (hh n hn).comp_neg
  rw [Real.fourierInv_eq_fourier_comp_neg,
    laplacian_fourier hh' (hm.comp_measurePreserving (Measure.measurePreserving_neg volume)),
    Real.fourierInv_eq_fourier_comp_neg]
  simp [laplacianSymbol_apply]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *The Laplacian of an $`L^2` function on the Fourier side.* For $`f, h \in L^2`, the
distributional Laplacian of {lean}`f` is {lean}`h` exactly when the Fourier transform of {lean}`h`
is $`-4\pi^2 \|\xi\|^2` times that of {lean}`f` almost everywhere. -/
theorem _root_.MeasureTheory.Lp.laplacian_toTemperedDistribution_eq_iff
    (f h : Lp F 2 (volume : Measure E)) :
    Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F)) ↔
      (𝓕 h : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (laplacianSymbol ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have hg : (fun ξ : E ↦ ((laplacianSymbol ξ : ℝ) : ℂ)).HasTemperateGrowth := by
    simp only [laplacianSymbol_apply]
    fun_prop
  -- On the Fourier side, `Δ` is multiplication by its symbol.
  have hF : 𝓕 (Δ (f : 𝓢'(E, F))) = TemperedDistribution.smulLeftCLM F
      (fun ξ : E ↦ ((laplacianSymbol ξ : ℝ) : ℂ))
        ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
    have hsym : (fun ξ : E ↦ ((laplacianSymbol ξ : ℝ) : ℂ)) =
        ((-(2 * π) ^ 2 : ℝ) : ℂ) • fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      simp only [laplacianSymbol_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    -- Move the scalar `-(2π)²` into the symbol of the multiplier, then cancel `𝓕 ∘ 𝓕⁻`.
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_apply, hsym,
      TemperedDistribution.smulLeftCLM_smul (by fun_prop)]
    simp [← Complex.coe_smul, Lp.fourier_toTemperedDistribution_eq]
  have hpair : ∀ φ : 𝓢(E, ℂ), 𝓕 (Δ (f : 𝓢'(E, F))) φ =
      ∫ ξ, φ ξ • (laplacianSymbol ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := fun φ ↦ by
    rw [hF, Lp.smulLeftCLM_toTemperedDistribution_apply hg]
  have hloc : LocallyIntegrable (fun ξ ↦ (laplacianSymbol ξ : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_smul (by fun_prop)
  rw [← (FourierTransform.fourierEquiv ℂ 𝓢'(E, F)).injective.eq_iff]
  simp only [FourierTransform.fourierEquiv_apply, Lp.fourier_toTemperedDistribution_eq]
  constructor
  · intro heq
    exact Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun φ ↦ heq ▸ hpair φ
  · intro hae
    ext φ
    rw [hpair, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]

/-- *$`L^2` Fourier multipliers commute with $`\Delta`.* If the distributional Laplacian of
$`f \in L^2` is the $`L^2` function {lean}`h`, then the Laplacian of $`T_m f` is $`T_m h`, for every
symbol $`m \in L^{\infty}`. -/
theorem _root_.MeasureTheory.Lp.laplacian_fourierMultiplierCLM_apply
    (m : Lp ℂ ∞ (volume : Measure E)) {f h : Lp F 2 (volume : Measure E)}
    (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    Δ ((Lp.fourierMultiplierCLM F m f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (Lp.fourierMultiplierCLM F m h : 𝓢'(E, F)) := by
  rw [Lp.laplacian_toTemperedDistribution_eq_iff] at hfh ⊢
  rw [Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [hfh, Lp.coeFn_lpSMul (r := 2) m (𝓕 f), Lp.coeFn_lpSMul (r := 2) m (𝓕 h)]
    with ξ h₁ h₂ h₃
  rw [h₂, h₃, Pi.smul_apply', Pi.smul_apply', h₁, smul_comm]

/-- *$`-\Delta` is nonnegative on $`L^2`.* If the distributional Laplacian of $`f \in L^2` is the
$`L^2` function {lean}`h`, then {lean}`(⟪f, h⟫).re ≤ 0`; indeed
$`-\operatorname{re} \langle f, \Delta f \rangle = \int 4\pi^2 \|\xi\|^2 \|\mathcal{F} f(\xi)\|^2 \, d\xi`.
-/
theorem _root_.MeasureTheory.Lp.re_inner_nonpos_of_laplacian_toTemperedDistribution_eq
    {f h : Lp F 2 (volume : Measure E)} (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    (⟪f, h⟫).re ≤ 0 := by
  rw [← Lp.inner_fourier_eq, L2.inner_def, ← RCLike.re_to_complex,
    ← integral_re (L2.integrable_inner _ _)]
  refine integral_nonpos_of_ae ?_
  filter_upwards [(Lp.laplacian_toTemperedDistribution_eq_iff f h).1 hfh] with ξ hξ
  rw [Pi.zero_apply, hξ, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using mul_nonpos_of_nonpos_of_nonneg (laplacianSymbol_nonpos ξ)
    (sq_nonneg ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖)

end TauCeti
