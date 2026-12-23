/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Fourier.Torus.Multiplier
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Convolution
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier multipliers on the torus with Schwartz symbols

Let $`\sigma` be a Schwartz function on $`\mathbb{R}^d` =
{forward_lean (ns := TauCeti.UnitAddTorus)}`EuclideanSpace ℝ d` and let $`T_m` be the Fourier
multiplier on $`L^2(\mathbb{T}^d)`, $`\mathbb{T}^d` =
{forward_lean (ns := TauCeti.UnitAddTorus)}`UnitAddTorus d`, whose symbol $`m` is the restriction of
$`\sigma` to the lattice $`\mathbb{Z}^d`: $`(T_m f)^n = \sigma(n) \hat{f}(n)`. Then $`T_m` is
bounded in every $`L^p` norm, $`1 \le p \le \infty`, by the $`L^1` norm of the kernel
$`\mathcal{F}^- \sigma` on $`\mathbb{R}^d`:

$`\|T_m f\|_p \le \|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)} \|f\|_p`

({forward}`TauCeti.UnitAddTorus.eLpNorm_fourierMultiplier_le`). This is the periodic form of the
bound $`\|\mathcal{F}^-(\sigma \mathcal{F} f)\|_p \le \|\mathcal{F}^- \sigma\|_1 \|f\|_p` on
$`\mathbb{R}^d`, with the same constant, and the simplest case of the transference of multipliers
from $`\mathbb{R}^d` to $`\mathbb{T}^d`. The bound is invariant under dilations of the symbol, since
$`\mathcal{F}^-(\sigma(\lambda^{-1} \cdot)) = \lambda^d (\mathcal{F}^- \sigma)(\lambda \cdot)` has
the same $`L^1` norm as $`\mathcal{F}^- \sigma`; this is what makes the periodic Littlewood–Paley
blocks bounded on $`L^p` uniformly in their index.

## The argument

The *periodic kernel* $`K = \sum_n \sigma(n) e_n` is a continuous function on the torus, since
$`\sigma` is summable over $`\mathbb{Z}^d`. For integrable $`f`, integrating this series term by
term identifies the convolution $`K \star f` on the torus with the series
$`\sum_n \sigma(n) \hat{f}(n) e_n`; for $`f \in L^2(\mathbb{T}^d)` this is the absolutely convergent
Fourier series of $`T_m f`. Young's inequality on the torus
({name}`MeasureTheory.eLpNorm_convolution_le`) bounds $`\|K \star f\|_p` by $`\|K\|_1 \|f\|_p`.

It remains to bound $`\|K\|_1`. By Poisson summation the lift of $`K` to $`\mathbb{R}^d` is the
periodization
$`x \mapsto \sum_{\mathcal{l} \in \mathbb{Z}^d} (\mathcal{F}^- \sigma)(x + \mathcal{l})` of the
kernel $`\mathcal{F}^- \sigma`, whose integral over the torus is at most
$`\|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)}`, since the integer translates of the unit cube tile
$`\mathbb{R}^d` ({name}`SchwartzMap.lintegral_eNorm_tsum_fourier_mul_mFourier_le`).

## Main declarations

* {forward}`SchwartzMap.summable_norm_apply_latticePoint`: a Schwartz function is absolutely
  summable over the integer points.
* {forward}`SchwartzMap.periodicKernel`: the periodic kernel $`\sum_n \sigma(n) e_n` of a Schwartz
  symbol.
* {forward}`SchwartzMap.mFourierCoeff_periodicKernel`: its Fourier coefficients are the values
  $`\sigma(n)`.
* {forward}`SchwartzMap.eLpNorm_periodicKernel_le`: its $`L^1` norm is at most
  $`\|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)}`.
* {forward}`SchwartzMap.eLpNorm_periodicKernel_convolution_le`: Young's inequality for convolution
  with it, on $`L^p(\mathbb{T}^d; E)` for every complex normed space $`E`.
* {forward}`TauCeti.UnitAddTorus.mFourier_euclidean_apply`: lifted to $`\mathbb{R}^d`, the monomial
  $`e_n` is the character $`x \mapsto \mathbf{e}(\langle x, n \rangle)`.
* {forward}`TauCeti.UnitAddTorus.eLpNorm_fourierMultiplier_le`: the $`L^p` bound for a Fourier
  multiplier whose symbol is a Schwartz function sampled on $`\mathbb{Z}^d`.
* {forward}`TauCeti.UnitAddTorus.eLpNorm_tsum_mul_mFourierCoeff_mul_mFourier_le`: the same bound for
  the multiplied Fourier series $`\sum_n \sigma(n) \hat{f}(n) e_n` of any
  $`f \in L^p(\mathbb{T}^d)`, which need not lie in $`L^2(\mathbb{T}^d)` when $`p < 2`.

## References

* E. M. Stein and G. Weiss, _Introduction to Fourier Analysis on Euclidean Spaces_, Chapter VII,
  Sections 2 and 3 (Poisson summation and the transference of multipliers to the torus).
* L. Grafakos, _Classical Fourier Analysis_, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Section 4.3 (multipliers on the torus).
-/

public section

noncomputable section

open Complex MeasureTheory Set Submodule
open scoped Convolution ENNReal FourierTransform lp RealInnerProductSpace SchwartzMap

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

/-! ### The periodic kernel -/

/-- A Schwartz function is absolutely summable over the integer points. -/
theorem _root_.SchwartzMap.summable_norm_apply_latticePoint (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) :
    Summable fun n : d → ℤ ↦ ‖σ (latticePoint n)‖ := by
  simpa only [← latticePoint_eq_sum] using
    σ.summable_norm_apply_sum_intCast_smul (EuclideanSpace.basisFun d ℝ)

private theorem summable_smul_mFourier (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) :
    Summable fun n : d → ℤ ↦ σ (latticePoint n) • mFourier n :=
  .of_norm <| σ.summable_norm_apply_latticePoint.congr fun n ↦ by
    rw [norm_smul, mFourier_norm, mul_one]

/-- The periodic kernel $`K = \sum_n \sigma(n) e_n` of the multiplier with symbol {lean}`σ`. -/
def _root_.SchwartzMap.periodicKernel (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) : C(UnitAddTorus d, ℂ) :=
  ∑' n : d → ℤ, σ (latticePoint n) • mFourier n

/-- The periodic kernel is the pointwise sum of its absolutely convergent Fourier series. -/
theorem _root_.SchwartzMap.periodicKernel_apply (σ : 𝓢(EuclideanSpace ℝ d, ℂ))
    (z : UnitAddTorus d) :
    σ.periodicKernel z = ∑' n : d → ℤ, σ (latticePoint n) * mFourier n z := by
  rw [SchwartzMap.periodicKernel, tsum_apply (summable_smul_mFourier σ)]
  simp only [smul_apply, smul_eq_mul]

/-- The Fourier coefficients of the periodic kernel are the values $`\sigma(n)` of the symbol at the
integer points. -/
@[simp]
theorem _root_.SchwartzMap.mFourierCoeff_periodicKernel (σ : 𝓢(EuclideanSpace ℝ d, ℂ))
    (n : d → ℤ) : mFourierCoeff σ.periodicKernel n = σ (latticePoint n) := by
  have h : ⇑σ.periodicKernel = fun z ↦ ∑' m : d → ℤ, σ (latticePoint m) • mFourier m z :=
    funext fun z ↦ by simp only [SchwartzMap.periodicKernel_apply, smul_eq_mul]
  rw [h]
  exact mFourierCoeff_tsum_smul_mFourier σ.summable_norm_apply_latticePoint n

/-- *The $`L^1` norm of the periodic kernel* is at most the $`L^1` norm of $`\mathcal{F}^- \sigma`
on $`\mathbb{R}^d`: the kernel is the periodization of $`\mathcal{F}^- \sigma`. -/
theorem _root_.SchwartzMap.eLpNorm_periodicKernel_le (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) :
    eLpNorm σ.periodicKernel 1 volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) := by
  have h := (𝓕⁻ σ).lintegral_eNorm_tsum_fourier_mul_mFourier_le (EuclideanSpace.basisFun d ℝ)
  simp only [← latticePoint_eq_sum, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq] at h
  rw [eLpNorm_one_eq_lintegral_eNorm σ.periodicKernel.continuous.aestronglyMeasurable,
    ← SchwartzMap.fourierInv_coe, ofReal_integral_norm_eq_lintegral_eNorm (𝓕⁻ σ).integrable,
    volume_eq_pi_haarAddCircle]
  -- `h` integrates for Mathlib's file-local volume on the torus, which is by definition the
  -- product of the Haar probability measures `AddCircle.haarAddCircle` on the circle factors.
  simp only [SchwartzMap.periodicKernel_apply]
  exact h

/-! ### Fourier monomials lifted to $`\mathbb{R}^d` -/

omit [Fintype d] in
/-- The reduction modulo $`\mathbb{Z}^d` from {lean}`EuclideanSpace ℝ d` onto the torus is
continuous. -/
theorem continuous_euclidean_coe :
    Continuous fun (x : EuclideanSpace ℝ d) (i : d) ↦ (x i : UnitAddCircle) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- The value of the Fourier monomial $`e_n` at the image of {lean}`x : EuclideanSpace ℝ d` on the
torus is $`\mathbf{e}(\langle x, n \rangle)`. -/
theorem mFourier_euclidean_apply (n : d → ℤ) (x : EuclideanSpace ℝ d) :
    mFourier n (fun i ↦ (x i : UnitAddCircle)) = 𝐞 ⟪x, latticePoint n⟫ := by
  rw [mFourier_coe_apply (x := fun i ↦ x i), Real.fourierChar_apply]
  congr 1
  simp only [PiLp.inner_apply, latticePoint_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

-- Mathlib's Fourier basis `mFourierBasis` lives on `L²` for the product of the Haar probability
-- measures on the circle factors, the volume this scope gives; use it here so that the
-- multipliers act on that same space. The scope also records that this measure is a Haar measure
-- and a probability measure, which makes the volume on the torus translation and negation
-- invariant, as convolution on the torus needs.
open scoped TauCeti.UnitAddTorus.Haar

local notation "L²(" α ")" => Lp ℂ 2 (volume : Measure α)

/-! ### The multiplier is a convolution -/

/-- The integral of $`e_n(t) f(x - t)` over the torus is $`e_n(x) \hat{f}(n)`: the convolution
identity {name}`UnitAddTorus.convolution_mFourier_apply` for the Haar probability measure used here,
which is the volume on the torus. -/
private theorem _root_.UnitAddTorus.integral_mFourier_mul_sub (f : UnitAddTorus d → ℂ) (n : d → ℤ)
    (x : UnitAddTorus d) :
    ∫ t, mFourier n t * f (x - t) = mFourier n x * mFourierCoeff f n := by
  have h := convolution_mFourier_apply n f x
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, convolution_def] at h
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
  exact h

variable (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) {m : ℓ^∞(d → ℤ, ℂ)}

/-- The convolution of the periodic kernel with an integrable function {lean}`f` is the absolutely
convergent Fourier series $`\sum_n \sigma(n) \hat{f}(n) e_n`. -/
private theorem _root_.UnitAddTorus.periodicKernel_convolution_apply {f : UnitAddTorus d → ℂ}
    (hf : Integrable f) (x : UnitAddTorus d) :
    (σ.periodicKernel ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f) x =
      ∑' n : d → ℤ, σ (latticePoint n) * mFourierCoeff f n * mFourier n x := by
  replace hf : Integrable (fun t ↦ f (x - t)) := hf.comp_sub_left x
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, SchwartzMap.periodicKernel_apply,
    ← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm]
  · refine tsum_congr fun n ↦ ?_
    simp_rw [mul_assoc, integral_const_mul, integral_mFourier_mul_sub]
    ring
  · exact fun n ↦ hf.bdd_mul (f := fun t ↦ σ (latticePoint n) * mFourier n t)
      (c := ‖σ (latticePoint n)‖)
      ((continuous_const.mul (mFourier n).continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by simp)
  · refine (σ.summable_norm_apply_latticePoint.mul_right (∫ t, ‖f (x - t)‖)).congr fun n ↦ ?_
    simp only [norm_mul, norm_mFourier_apply, mul_one]
    rw [integral_const_mul]

/-- A Fourier multiplier whose symbol is a Schwartz function sampled on $`\mathbb{Z}^d` is
convolution with the periodic kernel. -/
private theorem fourierMultiplier_ae_eq_convolution (hm : ∀ n, m n = σ (latticePoint n))
    (f : L²(UnitAddTorus d)) :
    fourierMultiplier m f =ᵐ[volume]
      σ.periodicKernel ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f := by
  set c : (d → ℤ) → ℂ := fun n ↦ m n * mFourierCoeff f n
  have hc : Summable fun n ↦ c n • mFourier n := .of_norm <|
    (σ.summable_norm_apply_latticePoint.mul_right ‖f‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_smul, mFourier_norm, mul_one, norm_mul, hm]
        exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le_norm f n) (norm_nonneg _)
  -- The Fourier series of `T_m f` converges in `L²` and, absolutely, in `C(𝕋ᵈ)`.
  have hsum := (ContinuousMap.toLp (E := ℂ) 2 volume ℂ).hasSum hc.hasSum
  simp only [map_smul] at hsum
  have hL2 := (hasSum_fourierMultiplier m f).unique hsum
  rw [hL2]
  refine (ContinuousMap.coeFn_toLp volume _).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [periodicKernel_convolution_apply σ ((Lp.memLp f).integrable one_le_two),
    tsum_apply hc]
  simp [c, hm]

/-! ### The $`L^p` bound -/

/-- *Young's inequality for the periodic kernel*: convolution with it is bounded on
$`L^p(\mathbb{T}^d; E)`, $`1 \le p \le \infty`, for every complex normed space {lean}`E`, by the
$`L^1` norm of $`\mathcal{F}^- \sigma` on $`\mathbb{R}^d`. -/
theorem _root_.SchwartzMap.eLpNorm_periodicKernel_convolution_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞} (hp : 1 ≤ p) {g : UnitAddTorus d → E}
    (hg : AEStronglyMeasurable g) :
    eLpNorm (⇑σ.periodicKernel ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) p volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * eLpNorm g p volume := by
  refine (eLpNorm_convolution_le _ σ.periodicKernel.continuous.aestronglyMeasurable hg hp).trans ?_
  calc ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E)‖ₑ *
        eLpNorm σ.periodicKernel 1 volume * eLpNorm g p volume
      ≤ 1 * ENNReal.ofReal (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * eLpNorm g p volume := by
        gcongr
        · exact ContinuousLinearMap.opENorm_lsmul_le
        -- The bound is stated for the global volume, the product of the Haar probability
        -- measures, which is by definition the volume given by the open scope here.
        · have h := σ.eLpNorm_periodicKernel_le
          rwa [volume_eq_pi_haarAddCircle] at h
    _ = _ := by rw [one_mul]

/-- *Fourier multipliers with Schwartz symbols are bounded on $`L^p(\mathbb{T}^d)`.* If the symbol
{lean}`m` of a Fourier multiplier $`T_m` on $`L^2(\mathbb{T}^d)` is the restriction to
$`\mathbb{Z}^d` of a Schwartz function {lean}`σ` on $`\mathbb{R}^d`, then for $`1 \le p \le \infty`
and every $`f \in L^2(\mathbb{T}^d)`,

$`\|T_m f\|_p \le \|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)} \|f\|_p`.

This is the constant that Young's inequality gives for the multiplier with symbol {lean}`σ` on every
$`L^p(\mathbb{R}^d)`, and it does not change under dilations
$`\sigma \mapsto \sigma(\lambda^{-1} \cdot)`. -/
theorem eLpNorm_fourierMultiplier_le (hm : ∀ n, m n = σ (latticePoint n)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f : L²(UnitAddTorus d)) :
    eLpNorm (fourierMultiplier m f) p volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * eLpNorm f p volume := by
  rw [eLpNorm_congr_ae (fourierMultiplier_ae_eq_convolution σ hm f)]
  exact σ.eLpNorm_periodicKernel_convolution_le hp (Lp.aestronglyMeasurable f)

/-- *Schwartz multipliers of $`L^p` functions on the torus.* Let {lean}`σ` be a Schwartz function on
$`\mathbb{R}^d` and let $`1 \le p \le \infty`. For every $`f \in L^p(\mathbb{T}^d)`, not necessarily
in $`L^2(\mathbb{T}^d)`, the Fourier series $`\sum_n \sigma(n) \hat{f}(n) e_n` with the multiplied
coefficients satisfies

$`\|\sum_n \sigma(n) \hat{f}(n) e_n\|_p \le \|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)} \|f\|_p`.

For $`f \in L^2(\mathbb{T}^d)` this is {name}`TauCeti.UnitAddTorus.eLpNorm_fourierMultiplier_le`. -/
theorem eLpNorm_tsum_mul_mFourierCoeff_mul_mFourier_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitAddTorus d → ℂ} (hf : MemLp f p) :
    eLpNorm (fun x ↦ ∑' n : d → ℤ, σ (latticePoint n) * mFourierCoeff f n * mFourier n x) p
        volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * eLpNorm f p volume := by
  -- The series is the convolution of `f` with the periodic kernel.
  have h := σ.eLpNorm_periodicKernel_convolution_le hp hf.aestronglyMeasurable
  rwa [funext (periodicKernel_convolution_apply σ (hf.integrable hp))] at h

end TauCeti.UnitAddTorus
