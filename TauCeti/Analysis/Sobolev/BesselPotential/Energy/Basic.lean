/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothed Bessel kernels and the $`H^s` energy of real fields

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure and $`s` real. The
*$`H^s` energy* of a real square-integrable field $`f : E \to X`, with values in a real Hilbert
space $`X`, is

$`\|f\|_{H^s}^2 = \int (1 + \|\xi\|^2)^s \|\hat{f}(\xi)\|^2 \, d\xi`

({forward}`TauCeti.besselEnergy`), computed through the complexification of $`f` as in
{module}`TauCeti.Analysis.Sobolev.Homogeneous.Basic`. It is an extended real, infinite when
$`f \notin H^s`. For $`s \ge 0` it is the square of the norm of Mathlib's Bessel-potential space
$`H^s` with symbol $`(1 + \|\xi\|^2)^{s/2}` ({forward}`TauCeti.besselEnergy_eq_ofReal_norm_sq`).

The weights $`(1 + \|\xi\|^2)^s` are approximated from below by the bounded weights
$`\varphi_n(\xi)^2` with

$`\varphi_n(\xi) = (1 + \|\xi\|^2)^{s/2} \exp(-\|\xi\|^2 / (n + 1))`.

Since $`\varphi_n` is a real, even Schwartz function, its inverse Fourier transform is a real, even,
integrable kernel $`k_n` ({forward}`TauCeti.gaussBesselKernel`), and by Plancherel's theorem
convolution with $`k_n` on $`L^2` has

$`\|k_n \star f\|_2^2 = \int \varphi_n(\xi)^2 \|\hat{f}(\xi)\|^2 \, d\xi`

({forward}`TauCeti.ofReal_norm_convolutionLp_gaussBesselKernel_sq`). These norms increase with $`n`
and their supremum is $`\|f\|_{H^s}^2`
({forward}`TauCeti.iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq`). In particular the energy
is lower semicontinuous and measurable on $`L^2`
({forward}`TauCeti.lowerSemicontinuous_besselEnergy`, {forward}`TauCeti.measurable_besselEnergy`).
So an estimate for $`\|k_n \star f\|_2`, a finite quantity, uniform in $`n`, is an estimate in
$`H^s`. This is how $`H^s` energy estimates for evolution equations are derived from $`L^2` energy
equalities, since convolution with an integrable kernel preserves weak solutions.

The file also records the elementary facts about the energies: $`\|f\|_{H^0}^2 = \|f\|_2^2`,
monotonicity in $`s`, the interpolation inequality
$`\|f\|_{H^{(s+t)/2}}^4 \le \|f\|_{H^s}^2 \|f\|_{H^t}^2`, and
$`\|f\|_{H^{s+1}}^2 = \|f\|_{H^s}^2 + (2\pi)^{-2} \sum_i \|\partial_i f\|_{H^s}^2` for a field with
an $`L^2` gradient, which therefore lies in $`H^1` ({forward}`TauCeti.besselEnergy_one_ne_top`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate Topology LineDeriv
  RealInnerProductSpace

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-! ## The symbols and the kernels -/

/-- The symbol $`\varphi_n(\xi) = (1 + \|\xi\|^2)^{s/2} \exp(-\|\xi\|^2 / (n + 1))` of the smoothed
Bessel kernel. -/
def gaussBesselSymbol (s : ℝ) (n : ℕ) (ξ : E) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2) * exp (-(‖ξ‖ ^ 2 / (n + 1)))

theorem gaussBesselSymbol_def (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSymbol s n ξ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) * exp (-(‖ξ‖ ^ 2 / (n + 1))) :=
  (rfl)

theorem gaussBesselSymbol_nonneg (s : ℝ) (n : ℕ) (ξ : E) :
    0 ≤ gaussBesselSymbol s n ξ := by
  rw [gaussBesselSymbol_def]
  positivity

/-- The symbol is even. -/
theorem gaussBesselSymbol_neg (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSymbol s n (-ξ) = gaussBesselSymbol s n ξ := by
  simp only [gaussBesselSymbol_def, norm_neg]

/-- The squared symbols are at most the weight $`(1 + \|\xi\|^2)^s`. -/
theorem gaussBesselSymbol_sq_le (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSymbol s n ξ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
  have h₀ : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by positivity
  have h₁ : exp (-(‖ξ‖ ^ 2 / (n + 1))) ≤ 1 := exp_le_one_iff.2 (by
    have : 0 ≤ ‖ξ‖ ^ 2 / (n + 1) := by positivity
    linarith)
  calc gaussBesselSymbol s n ξ ^ 2
      ≤ ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 := by
        rw [gaussBesselSymbol_def]
        gcongr
        exact mul_le_of_le_one_right h₀ h₁
    _ = (1 + ‖ξ‖ ^ 2) ^ s := rpow_div_two_sq (by positivity) s

/-- The symbols are continuous. -/
@[fun_prop]
theorem continuous_gaussBesselSymbol (s : ℝ) (n : ℕ) :
    Continuous (gaussBesselSymbol (E := E) s n) := by
  refine Continuous.congr ?_ fun ξ ↦ (gaussBesselSymbol_def s n ξ).symm
  exact (Continuous.rpow_const (f := fun ξ : E ↦ 1 + ‖ξ‖ ^ 2) (by fun_prop)
    fun ξ ↦ Or.inl (by positivity)).mul (by fun_prop)

/-- The symbols increase with $`n`. -/
theorem monotone_gaussBesselSymbol (s : ℝ) (ξ : E) :
    Monotone fun n : ℕ ↦ gaussBesselSymbol s n ξ := by
  intro m n hmn
  simp only [gaussBesselSymbol_def]
  gcongr

/-- The squared symbols, as extended reals, increase with $`n`. -/
theorem monotone_ofReal_gaussBesselSymbol_sq (s : ℝ) (ξ : E) :
    Monotone fun n : ℕ ↦ ENNReal.ofReal (gaussBesselSymbol s n ξ ^ 2) := fun m n hmn ↦ by
  dsimp only
  gcongr
  · exact gaussBesselSymbol_nonneg s m ξ
  · exact monotone_gaussBesselSymbol s ξ hmn

/-- The squared symbols tend to the weight $`(1 + \|\xi\|^2)^s`. -/
theorem tendsto_gaussBesselSymbol_sq (s : ℝ) (ξ : E) :
    Tendsto (fun n : ℕ ↦ gaussBesselSymbol s n ξ ^ 2) atTop (𝓝 ((1 + ‖ξ‖ ^ 2) ^ s)) := by
  have h : Tendsto (fun n : ℕ ↦ ‖ξ‖ ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (‖ξ‖ ^ 2)
    rw [mul_zero] at h₁
    exact h₁.congr fun n ↦ by ring
  have h₃ : Tendsto (fun n : ℕ ↦ -(‖ξ‖ ^ 2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using h.neg
  have h₂ := ((continuous_exp.tendsto 0).comp h₃).const_mul ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
  simp only [exp_zero, mul_one] at h₂
  rw [← rpow_div_two_sq (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) s]
  exact (h₂.pow 2).congr fun n ↦ rfl

end Symbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem re_inv_add_one_pos (n : ℕ) : 0 < ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ).re := by
  rw [Complex.ofReal_re]
  positivity

/-- The symbol $`\varphi_n` as a Schwartz function. -/
def gaussBesselSchwartz (s : ℝ) (n : ℕ) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
    (SchwartzMap.gaussian (re_inv_add_one_pos n))

@[simp]
theorem gaussBesselSchwartz_apply (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSchwartz s n ξ = (gaussBesselSymbol s n ξ : ℂ) := by
  have hg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [gaussBesselSchwartz, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.gaussian_apply, gaussBesselSymbol_def, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  congr 2
  push_cast
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The *smoothed Bessel kernel* $`k_n = \mathcal{F}^{-1} \varphi_n`, with
$`\varphi_n(\xi) = (1 + \|\xi\|^2)^{s/2} \exp(-\|\xi\|^2 / (n + 1))`.
It is real valued ({forward}`TauCeti.ofReal_gaussBesselKernel`). -/
def gaussBesselKernel (s : ℝ) (n : ℕ) (x : E) : ℝ :=
  ((𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) x).re

/-- The inverse Fourier transform of $`\varphi_n` equals its Fourier transform, since $`\varphi_n`
is even. -/
private theorem fourierInv_gaussBesselSchwartz (s : ℝ) (n : ℕ) :
    𝓕⁻ (gaussBesselSchwartz (E := E) s n : E → ℂ) =
      𝓕 (gaussBesselSchwartz (E := E) s n : E → ℂ) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  congr 1
  funext ξ
  rw [gaussBesselSchwartz_apply, gaussBesselSchwartz_apply, gaussBesselSymbol_neg]

/-- The smoothed Bessel kernel is the inverse Fourier transform of $`\varphi_n`, which is real. -/
theorem ofReal_gaussBesselKernel (s : ℝ) (n : ℕ) (x : E) :
    (gaussBesselKernel s n x : ℂ) = (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) x := by
  set φ := gaussBesselSchwartz (E := E) s n
  have hc : SchwartzMap.conjCLM φ = φ := by
    ext ξ
    rw [SchwartzMap.conjCLM_apply, gaussBesselSchwartz_apply, Complex.conj_ofReal]
  have h : conj ((𝓕⁻ φ : 𝓢(E, ℂ)) x) = (𝓕⁻ φ : 𝓢(E, ℂ)) x := by
    rw [← SchwartzMap.fourier_conjCLM_apply, hc, SchwartzMap.fourier_coe,
      SchwartzMap.fourierInv_coe, fourierInv_gaussBesselSchwartz]
  exact Complex.conj_eq_iff_re.1 h

theorem integrable_gaussBesselKernel (s : ℝ) (n : ℕ) :
    Integrable (gaussBesselKernel (E := E) s n) :=
  by
  have h := (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)).integrable (μ := volume)
    |>.re
  simp only [RCLike.re_to_complex] at h
  exact h

/-- The smoothed Bessel kernel is even. -/
theorem gaussBesselKernel_neg (s : ℝ) (n : ℕ) (x : E) :
    gaussBesselKernel s n (-x) = gaussBesselKernel s n x := by
  have h : (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) (-x) =
      (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
      ← fourierInv_gaussBesselSchwartz]
  simp only [gaussBesselKernel, h]

/-- The Fourier transform of the smoothed Bessel kernel is $`\varphi_n`. -/
theorem fourier_gaussBesselKernel (s : ℝ) (n : ℕ) :
    𝓕 (fun x : E ↦ (gaussBesselKernel s n x : ℂ)) =
      fun ξ : E ↦ (gaussBesselSymbol s n ξ : ℂ) := by
  have h : (fun x : E ↦ (gaussBesselKernel s n x : ℂ)) =
      ⇑(𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) :=
    funext (ofReal_gaussBesselKernel s n)
  rw [h, ← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  exact funext (gaussBesselSchwartz_apply s n)

/-! ### The $`H^s` energy of real fields -/

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The *$`H^s` energy* $`\|f\|_{H^s}^2 = \int (1 + \|\xi\|^2)^s \|\hat{f}(\xi)\|^2 \, d\xi` of a
real field $`f \in L^2`, computed through its complexification. It is infinite when $`f \notin H^s`.
-/
def besselEnergy (s : ℝ) (f : Lp X 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
    ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) :
      Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2

theorem besselEnergy_def (s : ℝ) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy s f = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) :
        Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  (rfl)

/-- The $`H^0` energy is the squared $`L^2` norm. -/
@[simp]
theorem _root_.MeasureTheory.Lp.besselEnergy_zero_left (f : Lp X 2 (volume : Measure E)) :
    besselEnergy 0 f = ‖f‖ₑ ^ 2 := by
  rw [besselEnergy_def,
    ← LinearIsometry.eNorm_map ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume) f,
    Lp.enorm_sq_eq_lintegral_fourier]
  simp

/-- The energies increase with the order. -/
theorem besselEnergy_mono {s t : ℝ} (hst : s ≤ t) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy s f ≤ besselEnergy t f := by
  refine lintegral_mono fun ξ ↦ ?_
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- *Plancherel for the smoothed Bessel kernels*:
$`\|k_n \star f\|_2^2 = \int \varphi_n(\xi)^2 \|\hat{f}(\xi)\|^2 \, d\xi`. -/
theorem ofReal_norm_convolutionLp_gaussBesselKernel_sq (s : ℝ) (n : ℕ)
    (f : Lp X 2 (volume : Measure E)) :
    ENNReal.ofReal
        (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (gaussBesselSymbol s n ξ ^ 2) *
        ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ← LinearIsometry.eNorm_map ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume),
    compLpₗᵢ_complexificationOfRealₗᵢ_convolutionLp, Lp.enorm_sq_eq_lintegral_fourier]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_fourier_convolutionLp (integrable_gaussBesselKernel (E := E) s n)
    ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f)] with ξ hξ
  rw [hξ, fourier_gaussBesselKernel, eNorm_smul, mul_pow, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (gaussBesselSymbol_nonneg s n ξ), ENNReal.ofReal_pow
      (gaussBesselSymbol_nonneg s n ξ)]

/-- The squared norms $`\|k_n \star f\|_2^2` are at most the $`H^s` energy. -/
theorem ofReal_norm_convolutionLp_gaussBesselKernel_sq_le (s : ℝ) (n : ℕ)
    (f : Lp X 2 (volume : Measure E)) :
    ENNReal.ofReal
        (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) ≤
      besselEnergy s f := by
  rw [ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  exact lintegral_mono fun ξ ↦ by gcongr; exact gaussBesselSymbol_sq_le s n ξ

/-- The squared norms $`\|k_n \star f\|_2^2` increase with $`n`. -/
theorem monotone_ofReal_norm_convolutionLp_gaussBesselKernel_sq (s : ℝ)
    (f : Lp X 2 (volume : Measure E)) :
    Monotone fun n : ℕ ↦ ENNReal.ofReal
      (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) := by
  intro m n hmn
  simp only [ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  exact lintegral_mono fun ξ ↦ mul_le_mul_left (monotone_ofReal_gaussBesselSymbol_sq s ξ hmn) _

/-- *The $`H^s` energy is the supremum of the squared norms $`\|k_n \star f\|_2^2`.* -/
theorem iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq (s : ℝ)
    (f : Lp X 2 (volume : Measure E)) :
    ⨆ n : ℕ, ENNReal.ofReal
        (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) =
      besselEnergy s f := by
  simp only [ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  rw [← lintegral_iSup' (fun n ↦ by fun_prop) (.of_forall fun ξ m n hmn ↦ by
    dsimp only
    exact mul_le_mul_left (monotone_ofReal_gaussBesselSymbol_sq s ξ hmn) _)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← ENNReal.iSup_mul]
  congr 1
  exact tendsto_nhds_unique (tendsto_atTop_iSup (monotone_ofReal_gaussBesselSymbol_sq s ξ))
    ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gaussBesselSymbol_sq s ξ))

/-- The $`H^s` energy is lower semicontinuous on $`L^2`, as the supremum of the continuous functions
$`f \mapsto \|k_n \star f\|_2^2`. -/
theorem lowerSemicontinuous_besselEnergy (s : ℝ) :
    LowerSemicontinuous (besselEnergy (E := E) (X := X) s) := by
  have h : besselEnergy (E := E) (X := X) s = fun f ↦ ⨆ n : ℕ, ENNReal.ofReal
      (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) :=
    funext fun f ↦ (iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq s f).symm
  rw [h]
  exact lowerSemicontinuous_iSup fun n ↦ (ENNReal.continuous_ofReal.comp
    ((continuous_norm.comp (convolutionLp _ _ _).continuous).pow 2)).lowerSemicontinuous

/-- The $`H^s` energy is measurable for every Borel measurable structure on $`L^2`, so it composes
with measurable families of fields, such as solutions of evolution equations. -/
theorem measurable_besselEnergy [MeasurableSpace (Lp X 2 (volume : Measure E))]
    [OpensMeasurableSpace (Lp X 2 (volume : Measure E))] (s : ℝ) :
    Measurable (besselEnergy (E := E) (X := X) s) :=
  (lowerSemicontinuous_besselEnergy s).measurable

/-- The $`H^s` energy of the zero field vanishes, for every {lean}`s`. -/
@[simp]
theorem besselEnergy_zero_right (s : ℝ) : besselEnergy s (0 : Lp X 2 (volume : Measure E)) = 0 := by
  rw [← iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  simp

/-! ### The energies along the Sobolev scale -/

/-- The partial derivatives of a real field with an $`L^2` gradient on the Fourier side:
$`\sum_i \|\widehat{\partial_i f}(\xi)\|^2 = (2\pi\|\xi\|)^2 \|\hat{f}(\xi)\|^2` for an orthonormal
basis $`(b_i)`, with $`\partial_i f = D(b_i)`. -/
private theorem sum_enorm_fourier_compLpₗᵢ_complexificationOfRealₗᵢ_apply_sq_ae_eq {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {f : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D) :
    (fun ξ ↦ ∑ i, ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume
        ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  -- `∂ᵢ` of the complexification of `f` is the complexification of `D bᵢ`.
  exact Lp.sum_enorm_fourier_apply_sq_ae_eq b _ fun i ↦
    hD.lineDerivOp_toTemperedDistribution_complexificationOfRealLpₗᵢ (b i)

/-- *One derivative more.* For a real field with an $`L^2` gradient {lean}`D` and an orthonormal
basis $`(b_i)`, $`\|f\|_{H^{s+1}}^2 = \|f\|_{H^s}^2 + (2\pi)^{-2} \sum_i \|\partial_i f\|_{H^s}^2`,
with $`\partial_i f = D(b_i)`. -/
theorem besselEnergy_add_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    {f : Lp X 2 (volume : Measure E)} {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) :
    besselEnergy (s + 1) f = besselEnergy s f + ENNReal.ofReal ((2 * π) ^ 2)⁻¹ *
      ∑ i, besselEnergy s ((ContinuousLinearMap.apply ℝ X (b i)).compLp D) := by
  have hsum : ∑ i, besselEnergy s ((ContinuousLinearMap.apply ℝ X (b i)).compLp D) =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * (2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    simp only [besselEnergy_def]
    rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop]
    refine lintegral_congr_ae ?_
    filter_upwards [sum_enorm_fourier_compLpₗᵢ_complexificationOfRealₗᵢ_apply_sq_ae_eq b hD]
      with ξ hξ
    rw [← Finset.mul_sum, hξ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [hsum, besselEnergy_def, besselEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (by fun_prop)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), rpow_add (by positivity), rpow_one]
  congr 2
  field_simp

/-- A real field with an $`L^2` gradient lies in $`H^1`: its $`H^1` energy
$`\|f\|_2^2 + (2\pi)^{-2} \sum_i \|\partial_i f\|_2^2` is finite. -/
theorem besselEnergy_one_ne_top {f : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D) :
    besselEnergy 1 f ≠ ∞ := by
  have h := besselEnergy_add_one (stdOrthonormalBasis ℝ E) 0 hD
  rw [zero_add] at h
  simp only [h, Lp.besselEnergy_zero_left]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top eNorm_ne_top, ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top)⟩

/-- *Interpolation.* $`\|f\|_{H^{(s+t)/2}}^4 \le \|f\|_{H^s}^2 \|f\|_{H^t}^2`, by the Cauchy–Schwarz
inequality on the Fourier side. -/
theorem besselEnergy_midpoint_sq_le (s t : ℝ) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy ((s + t) / 2) f ^ 2 ≤ besselEnergy s f * besselEnergy t f := by
  set e : E → ℝ≥0∞ := fun ξ ↦ ‖(𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) :
    Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsqrt (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hAB (ξ : E) : (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * e ξ ^ 2) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * e ξ ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s + t) / 2)) * e ξ ^ 2 := by
    have hw : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    -- The weights: `((1 + ‖ξ‖²)^s (1 + ‖ξ‖²)^t)^{1/2} = (1 + ‖ξ‖²)^{(s+t)/2}`.
    have hweight : ((1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ t) ^ (1 / 2 : ℝ) =
        (1 + ‖ξ‖ ^ 2) ^ ((s + t) / 2) := by
      rw [← rpow_add hw, ← rpow_mul hw.le]
      ring_nf
    rw [← ENNReal.mul_rpow_of_nonneg _ _ h12, mul_mul_mul_comm,
      ← ENNReal.ofReal_mul (by positivity), ← sq, ENNReal.mul_rpow_of_nonneg _ _ h12,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) h12, hweight, hsqrt]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    (f := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * e ξ ^ 2)
    (g := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * e ξ ^ 2) (by fun_prop) (by fun_prop)
    h12 h12 (by norm_num)
  simp_rw [hAB] at h
  calc besselEnergy ((s + t) / 2) f ^ 2
      ≤ (besselEnergy s f ^ (1 / 2 : ℝ) * besselEnergy t f ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = besselEnergy s f * besselEnergy t f := by rw [mul_pow, hsq, hsq]

/-! ### Mathlib's $`H^s` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- $`(2\pi\|\xi\|)^{2s} \le (2\pi)^{2s} (1 + \|\xi\|^2)^s` for $`s \ge 0`. -/
private theorem two_pi_mul_norm_rpow_sq_le {s : ℝ} (hs : 0 ≤ s) (ξ : E) :
    ((2 * π * ‖ξ‖) ^ s) ^ 2 ≤ ((2 * π) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s := by
  rw [mul_rpow (by positivity) (norm_nonneg _), mul_pow]
  gcongr
  calc (‖ξ‖ ^ s) ^ 2 = (‖ξ‖ ^ 2) ^ s := by
        rw [← rpow_natCast, ← rpow_mul (norm_nonneg _), mul_comm, rpow_mul (norm_nonneg _)]
        norm_cast
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ s := rpow_le_rpow (by positivity) (by linarith) hs

/-- For $`s \ge 0`, the $`H^s` energy of a real field is the squared norm of its complexification in
Mathlib's Bessel-potential space. -/
theorem besselEnergy_eq_ofReal_norm_sq {s : ℝ} (hs : 0 ≤ s) {f : Lp X 2 (volume : Measure E)}
    (hf : TemperedDistribution.MemSobolev s 2
      (((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f :
        Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) :
          𝓢'(E, WithLp 2 (Complexification X)))) :
    besselEnergy s f = ENNReal.ofReal (‖hf.toBesselPotentialSpace‖ ^ 2) :=
  (hf.ofReal_norm_toBesselPotentialSpace_sq hs).symm

/-- *$`H^s` and the energy.* For $`s \ge 0`, a real field $`f \in L^2` lies in $`H^s`, that is, its
complexification does, if and only if its $`H^s` energy is finite. -/
theorem besselEnergy_ne_top_iff_memSobolev {s : ℝ} (hs : 0 ≤ s)
    (f : Lp X 2 (volume : Measure E)) :
    besselEnergy s f ≠ ∞ ↔ TemperedDistribution.MemSobolev s 2
      (((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f :
        Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) :
          𝓢'(E, WithLp 2 (Complexification X))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev hs]
    have hle : Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f) s ^ 2 ≤
        ENNReal.ofReal (((2 * π) ^ s) ^ 2) * besselEnergy s f := by
      rw [Lp.eHomogeneousSobolevNorm_sq_eq_lintegral, besselEnergy_def,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact two_pi_mul_norm_rpow_sq_le hs ξ
    intro htop
    rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at hle
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h hle
  · rw [besselEnergy_eq_ofReal_norm_sq hs h]
    exact ENNReal.ofReal_ne_top

end TauCeti
