/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier integral on $`L^1 \cap L^2`

On a finite-dimensional real inner product space $`E`, Mathlib has two Fourier transforms: the
Fourier integral $`\mathcal{F} f(\xi) = \int \mathbf{e}(-\langle x, \xi \rangle) \cdot f(x)` of a
function, and the Fourier transform on $`L^2(E, F)` ({name}`MeasureTheory.Lp.fourierTransformₗᵢ`),
obtained by extending the Fourier transform of Schwartz functions by continuity. This file proves
*Plancherel's theorem on $`L^1 \cap L^2`*: if $`f` is integrable and square integrable, then
$`\mathcal{F} f` is square integrable with $`\|\mathcal{F} f\|_2 = \|f\|_2`, and the Fourier
integral preserves the $`L^2` inner product of two such functions (Parseval's identity).

It rests on the fact that the two transforms agree on $`L^1 \cap L^2`: the $`L^2` Fourier
transform of the class of such an $`f` is almost everywhere the Fourier integral of $`f`. Both are
the Fourier transform of $`f` as a tempered distribution
({name}`MeasureTheory.Lp.fourier_toTemperedDistribution_eq`,
{name}`MeasureTheory.Lp.fourier_toTemperedDistribution_apply`), and an $`L^2` function is determined
almost everywhere by its pairings with Schwartz functions.

Together with the $`L^1 \to L^{\infty}` bound $`\|\mathcal{F} f\|_\infty \le \|f\|_1`
({name}`TauCeti.eLpNorm_fourier_top_le`), these are the two endpoint estimates which the
Riesz–Thorin theorem interpolates to the Hausdorff–Young inequality, in
{module -checked}`TauCeti.Analysis.Fourier.HausdorffYoung`.

The file also records the Fourier transform of an $`L^2` derivative: if the tempered distribution
$`f` has a Fourier transform $`v \in L^q`, $`1 \le q`, and the derivative $`\partial_m f` is an
$`L^2` function $`d`, then $`\mathcal{F} d(\xi) = 2\pi i \langle \xi, m \rangle v(\xi)` almost
everywhere; the reflection formula $`\mathcal{F}^- f(\xi) = \mathcal{F} f(-\xi)` for $`f \in L^2`,
with its consequence $`\mathcal{F}(\mathcal{F} f)(\xi) = f(-\xi)`; and the Fourier transform of an
$`L^2` dilation: the $`L^2` Fourier transform turns the normalized dilation $`D_r` into
$`D_{r^{-1}}`.

## Main declarations

* {forward}`MeasureTheory.Integrable.coeFn_fourier_toLp`: on $`L^1 \cap L^2` the $`L^2` Fourier
  transform is the Fourier integral.
* {forward}`MeasureTheory.Integrable.coeFn_fourier_compLp`: the same for $`L \circ w`, with $`L`
  continuous linear and $`w \in L^1 \cap L^2`.
* {forward}`MeasureTheory.Integrable.eLpNorm_fourier_two_eq`: Plancherel's theorem on
  $`L^1 \cap L^2`.
* {forward}`MeasureTheory.Integrable.memLp_fourier_two`: the Fourier integral of a function in
  $`L^1 \cap L^2` lies in $`L^2`.
* {forward}`MeasureTheory.Integrable.integral_inner_fourier_fourier`: Parseval's identity on
  $`L^1 \cap L^2`.
* {forward}`MeasureTheory.Lp.fourier_ae_eq_of_lineDerivOp_eq`: the Fourier transform of an $`L^2`
  derivative $`\partial_m f` is $`2\pi i \langle \xi, m \rangle \mathcal{F} f`.
* {forward}`MeasureTheory.Lp.fourierTransformₗᵢ_apply`: the linear isometry
  {name (full := MeasureTheory.Lp.fourierTransformₗᵢ)}`Lp.fourierTransformₗᵢ` is the Fourier
  transform $`\mathcal{F}` on $`L^2`.
* {forward}`MeasureTheory.Lp.ext_fourier`: two $`L^2` functions with almost everywhere equal Fourier
  transforms are equal, and {forward}`MeasureTheory.Lp.eq_zero_iff_fourier_ae_eq_zero`, its form for
  $`0`.
* {forward}`MeasureTheory.Lp.coeFn_fourierInv`: $`\mathcal{F}^- f \xi = \mathcal{F} f (-\xi)` almost
  everywhere, for $`f \in L^2`.
* {forward}`MeasureTheory.Lp.coeFn_fourier_fourier`: $`\mathcal{F}(\mathcal{F} f)(\xi) = f(-\xi)`
  almost everywhere, for $`f \in L^2`.
* {forward}`MeasureTheory.Lp.eLpNorm_fourier_eq`: Plancherel,
  $`\|\mathcal{F} f\|_{L^2} = \|f\|_{L^2}` for the representative of $`\mathcal{F} f`.
* {forward}`MeasureTheory.Lp.fourier_dilateLp`: the $`L^2` Fourier transform turns the normalized
  dilation $`D_r` of $`L^2` into $`D_{r^{-1}}`.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 2.2.4.
* E. M. Stein, G. Weiss, _Introduction to Fourier Analysis on Euclidean Spaces_, Chapter I,
  Theorem 2.1.
-/

public section

open MeasureTheory
open scoped ENNReal FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace MeasureTheory.Integrable

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : E → F}

/-- On $`L^1 \cap L^2` the Fourier transform on $`L^2` is the Fourier integral: for {lean}`f`
integrable and square integrable, the $`L^2` Fourier transform of the class of {lean}`f` is almost
everywhere {lean}`𝓕 f`. -/
theorem coeFn_fourier_toLp (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourier.locallyIntegrable
    fun φ => ?_
  rw [← Lp.fourier_toTemperedDistribution_eq]
  exact Lp.fourier_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

/-- For a continuous linear map {lean}`L` and an integrable $`w \in L^2`, the $`L^2` Fourier
transform of $`L \circ w` is almost everywhere the Fourier integral of {lean}`fun x ↦ L (w x)`. -/
theorem coeFn_fourier_compLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : Lp G 2 (volume : Measure E)} (hw : Integrable w) (L : G →L[ℝ] F) :
    ⇑(𝓕 (L.compLp w) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 fun x ↦ L (w x) := by
  have hf₂ : MemLp (fun x ↦ L (w x)) 2 := L.comp_memLp' (Lp.memLp w)
  have hL : L.compLp w = hf₂.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [L.coeFn_compLp w, hf₂.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  rw [hL]
  exact (L.integrable_comp hw).coeFn_fourier_toLp hf₂

/-- On $`L^1 \cap L^2`, the inverse Fourier transform on $`L^2` agrees almost everywhere with the
inverse Fourier integral. -/
theorem coeFn_fourierInv_toLp (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    have hn := (Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable hf
    exact hn.continuous_fourier
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hc.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

/-- *Plancherel's theorem on $`L^1 \cap L^2`.* The Fourier integral of an integrable, square
integrable function has the same $`L^2` norm as the function. -/
theorem eLpNorm_fourier_two_eq (hf : Integrable f) (hf₂ : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (hf.coeFn_fourier_toLp hf₂), ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _), ← Lp.norm_def,
    ← Lp.norm_def, Lp.norm_fourier_eq]

/-- Plancherel in integral form. The Fourier integral preserves the integral of the
squared norm on $`L^1 \cap L^2`. -/
theorem integral_norm_fourier_sq_eq (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hf.continuous_fourier.aestronglyMeasurable,
    hf.eLpNorm_fourier_two_eq hf₂, integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable]

/-- The Fourier integral of an integrable, square integrable function is square integrable. -/
theorem memLp_fourier_two (hf : Integrable f) (hf₂ : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hf.eLpNorm_fourier_two_eq hf₂).trans_lt hf₂.eLpNorm_lt_top)

open scoped ComplexInnerProductSpace in
/-- *Parseval's identity on $`L^1 \cap L^2`.* The Fourier integrals of two integrable, square
integrable functions have the same $`L^2` inner product as the functions. -/
theorem integral_inner_fourier_fourier (hf : Integrable f) (hf₂ : MemLp f 2) {g : E → F}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫ = ∫ x, ⟪f x, g x⟫ := by
  have h := Lp.inner_fourier_eq (hf₂.toLp f) (hg₂.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  calc ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫
      = ∫ ξ, ⟪(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ,
          (𝓕 (hg₂.toLp g) : Lp F 2 (volume : Measure E)) ξ⟫ := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_fourier_toLp hf₂, hg.coeFn_fourier_toLp hg₂] with ξ h₁ h₂
        rw [h₁, h₂]
    _ = ∫ x, ⟪f x, g x⟫ := by
        rw [h]
        refine integral_congr_ae ?_
        filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂]

end MeasureTheory.Integrable

namespace MeasureTheory.Lp

open TemperedDistribution
open scoped LineDeriv SchwartzMap Real

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The linear isometry {name}`Lp.fourierTransformₗᵢ` is the Fourier transform $`\mathcal{F}` on
$`L^2`. -/
@[simp]
theorem fourierTransformₗᵢ_apply (f : Lp F 2 (volume : Measure E)) :
    fourierTransformₗᵢ E F f = 𝓕 f :=
  rfl

/-- The inverse of the linear isometry {name}`Lp.fourierTransformₗᵢ` is the inverse Fourier
transform $`\mathcal{F}^-` on $`L^2`. -/
@[simp]
theorem fourierTransformₗᵢ_symm_apply (f : Lp F 2 (volume : Measure E)) :
    (fourierTransformₗᵢ E F).symm f = 𝓕⁻ f :=
  rfl

/-- *Fourier uniqueness on $`L^2`.* Two $`L^2` functions whose Fourier transforms agree almost
everywhere are equal. -/
theorem ext_fourier {f g : Lp F 2 (volume : Measure E)}
    (h : (𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] (𝓕 g : Lp F 2 (volume : Measure E))) :
    f = g :=
  (fourierTransformₗᵢ E F).injective (Lp.ext h)

/-- An $`L^2` function vanishes exactly when its Fourier transform vanishes almost everywhere. -/
theorem eq_zero_iff_fourier_ae_eq_zero {f : Lp F 2 (volume : Measure E)} :
    f = 0 ↔ (𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] 0 := by
  rw [← (fourierTransformₗᵢ E F).map_eq_zero_iff, fourierTransformₗᵢ_apply,
    Lp.eq_zero_iff_ae_eq_zero]

/-- *The Fourier transform of a derivative.* If a tempered distribution {lean}`f` has the $`L^q`
Fourier transform {lean}`v` and its derivative in the direction {lean}`m` is an $`L^2` function
{lean}`d`, then $`\mathcal{F} d(\xi) = 2\pi i \langle \xi, m \rangle v(\xi)` almost everywhere. -/
theorem fourier_ae_eq_of_lineDerivOp_eq {f : 𝓢'(E, F)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {v : Lp F q (volume : Measure E)} {d : Lp F 2 (volume : Measure E)} (hv : 𝓕 f = v) {m : E}
    (hd : ∂_{m} f = d) :
    𝓕 d =ᵐ[volume] fun ξ ↦ (2 * π * Complex.I * inner ℝ ξ m) • v ξ := by
  rw [← toTemperedDistribution_eq_smulLeftCLM_iff (by fun_prop),
    ← fourier_toTemperedDistribution_eq, ← hd, fourier_lineDerivOp_eq, hv]
  exact (DFunLike.congr_fun (smulLeftCLM_smul (F := F) (g := fun ξ : E ↦ (inner ℝ ξ m : ℂ))
    (by fun_prop) (2 * π * Complex.I)) _).symm

/-- The inverse Fourier transform on $`L^2` is the reflection of the Fourier transform:
$`\mathcal{F}^- f \xi = \mathcal{F} f (-\xi)` for almost every $`\xi`. -/
theorem coeFn_fourierInv (f : Lp F 2 (volume : Measure E)) :
    (𝓕⁻ f : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦ 𝓕 f (-ξ) := by
  have hneg := (Lp.memLp (𝓕 f)).comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine ae_eq_of_toTemperedDistribution_apply_eq _ (hneg.locallyIntegrable (by norm_num))
    fun φ ↦ ?_
  -- Reflecting the test function turns its inverse Fourier transform into its Fourier transform.
  set ψ : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv φ
  have hψ : 𝓕 ψ = 𝓕⁻ φ := by
    ext ξ
    simp [ψ, SchwartzMap.fourierInv_apply_eq_fourier_neg]
  calc ((𝓕⁻ f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) φ
      = ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) ψ := by
        rw [← fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply, ← hψ,
          ← TemperedDistribution.fourier_apply, fourier_toTemperedDistribution_eq]
    _ = ∫ ξ, φ ξ • 𝓕 f (-ξ) := by
        rw [toTemperedDistribution_apply, ← integral_neg_eq_self]
        simp [ψ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Applying the Fourier transform on $`L^2` twice reflects the variable:
$`\mathcal{F}(\mathcal{F} f)(\xi) = f(-\xi)` for almost every $`\xi`, for $`f \in L^2`. -/
theorem coeFn_fourier_fourier (f : Lp F 2 (volume : Measure E)) :
    (𝓕 (𝓕 f : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ f (-ξ) := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  filter_upwards [hneg.ae (coeFn_fourierInv (𝓕 f : Lp F 2 (volume : Measure E)))] with ξ hξ
  rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at hξ
  exact hξ.symm

/-- *Plancherel's theorem* for the $`L^2` seminorm of the representative of {lean}`𝓕 f`:
$`\|\mathcal{F} f\|_{L^2} = \|f\|_{L^2}`. -/
@[simp]
theorem eLpNorm_fourier_eq (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (𝓕 f : Lp F 2 (volume : Measure E)) 2 volume = ‖f‖ₑ := by
  rw [← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm]

/-! ### Dilations -/

section Dilation

open Measure Module

/-- {forward}`MeasureTheory.Lp.fourier_dilateLp` for the class of a Schwartz function. -/
private theorem fourier_dilateLp_toLp {r : ℝ} (hr : 0 < r) (φ : 𝓢(E, F)) :
    𝓕 (dilateLp volume ℝ 2 r hr (φ.toLp 2)) =
      dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr) (𝓕 (φ.toLp 2)) := by
  set g : E → F := fun x ↦ r ^ (-((finrank ℝ E : ℝ) / 2)) • φ (r⁻¹ • x)
  -- The dilated class is represented by the dilated Schwartz function `g`.
  have hg : ⇑(dilateLp volume ℝ 2 r hr (φ.toLp 2)) =ᵐ[volume] g := by
    simpa only [ENNReal.toReal_ofNat] using
      coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) hr (φ.coeFn_toLp two_ne_zero)
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hg
  have hg₁ : Integrable g volume := (φ.integrable.comp_smul (inv_ne_zero hr.ne')).smul _
  have hD : dilateLp volume ℝ 2 r hr (φ.toLp 2) = hg₂.toLp g :=
    Lp.ext (hg.trans hg₂.coeFn_toLp.symm)
  rw [hD]
  refine Lp.ext ?_
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [hg₁.coeFn_fourier_toLp hg₂,
    coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (inv_pos.2 hr) ((𝓕 φ).coeFn_toLp two_ne_zero)] with ξ h₁ h₂
  rw [h₁, h₂, ENNReal.toReal_ofNat]
  have hc : 𝓕 g ξ = r ^ (-((finrank ℝ E : ℝ) / 2)) • 𝓕 (fun x ↦ φ (r⁻¹ • x)) ξ := by
    simp only [g, Real.fourier_eq, smul_comm _ (r ^ (-((finrank ℝ E : ℝ) / 2))), integral_smul]
  rw [hc, TauCeti.fourier_comp_smul, inv_inv, smul_smul]
  congr 1
  rw [abs_of_pos (by positivity), inv_pow, inv_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_add_natCast hr.ne']
  ring_nf

/-- *The $`L^2` Fourier transform of a dilation.* The Fourier transform on $`L^2` turns the
normalized dilation by $`r > 0` into the normalized dilation by $`r^{-1}`: replacing {lean}`f` by
$`r^{-n/2} \cdot f (r^{-1} \cdot \cdot)` replaces {lean}`𝓕 f` by
$`r^{n/2} \cdot \mathcal{F} f (r \cdot \cdot)`. -/
theorem fourier_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (dilateLp volume ℝ 2 r hr f) = dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) := by
  have hc₁ : Continuous fun f : Lp F 2 (volume : Measure E) ↦ 𝓕 (dilateLp volume ℝ 2 r hr f) :=
    FourierTransform.continuous_fourier.comp (dilateLp volume ℝ 2 r hr).continuous
  have hc₂ : Continuous fun f : Lp F 2 (volume : Measure E) ↦
      dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) :=
    (dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr)).continuous.comp FourierTransform.continuous_fourier
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (F := F) (E := E) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer hc₁ hc₂ (funext fun φ ↦ fourier_dilateLp_toLp hr φ)) f

end Dilation

end MeasureTheory.Lp

namespace MeasureTheory.Lp

open Set
open scoped Real

/-- A square-integrable function with bounded frequency support is integrable. -/
theorem integrable_of_ae_bandlimited {t : ℝ} (g : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → g ξ = 0) : Integrable (fun ξ ↦ g ξ) := by
  let K := Icc (-(t / (2 * π))) (t / (2 * π))
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hi : IntegrableOn (fun ξ ↦ g ξ) K := ((Lp.memLp g).restrict _).integrable one_le_two
  refine ((integrable_indicator_iff measurableSet_Icc).mpr hi).congr ?_
  filter_upwards [h] with ξ hξ
  by_cases hK : ξ ∈ K
  · exact indicator_of_mem hK _
  · rw [indicator_of_notMem hK, hξ]
    by_contra! hh
    apply hK
    have hh' : |ξ| ≤ t / (2 * π) :=
      (le_div_iff₀ Real.two_pi_pos).mpr (by simpa only [mul_comm] using hh)
    exact abs_le.mp hh'

end MeasureTheory.Lp
