/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.PDE.Wave.HalfWave
import TauCeti.Analysis.PDE.Wave.Dispersive
import scripts.DocRoles

set_option doc.verso true

/-!
# The frequency-localized half-wave propagators from $`L^1` to $`L^{\infty}`

On a finite-dimensional real inner product space $`E` of dimension $`n`, let $`\psi_j`,
$`j \in \mathbb{Z}`, be the Littlewood–Paley cutoffs built from a bump function $`\varphi`
({name}`ContDiffBump.littlewoodPaley`), supported in the annuli $`\|\xi\| \approx 2^j`, and let
$`W_+(t) = \exp(itD)`, $`D = \sqrt{-\Delta}`, be the half-wave propagator, the Fourier multiplier
with symbol $`\exp(2\pi i t \|\xi\|)`. The localized propagator $`W_+(t) P_j` is the multiplier with
symbol $`\exp(2\pi i t \|\xi\|) \psi_j(\xi)`, a Schwartz function, so it is convolution with a
Schwartz kernel. The dispersive estimate

$`\|W_+(t) P_j f\|_{\infty} \le C 2^{jn} (1 + 2^j |t|)^{-(n - 1)/2} \|f\|_1`

is proved in {module}`TauCeti.Analysis.PDE.Wave.Dispersive` for the $`L^2` functions which are also
integrable, the data on which the $`L^2` propagators act. This file extends it to all of $`L^1`, as
a family of bounded operators

{forward}`ContDiffBump.halfWavePropagatorLittlewoodPaleyL1`, continuous $`\mathbb{C}`-linear maps

$`\operatorname{halfWavePropagatorLittlewoodPaleyL1}(\varphi, F, j, t) : L^1(E, F) \to L^\infty(E, F)`

({name}`SchwartzMap.fourierMultiplierL1` for the localized symbol) whose norms satisfy the
dispersive bound with $`C` independent of $`j` and $`t`
({forward}`ContDiffBump.exists_norm_halfWavePropagatorLittlewoodPaleyL1_le`). This operator is
$`W_+(t) P_j` on $`L^1`:

* on functions in $`L^1 \cap L^2` it agrees almost everywhere with $`W_+(t)` applied to the $`L^2`
  multiplier $`P_j`
  ({forward}`ContDiffBump.halfWavePropagatorLittlewoodPaleyL1_ae_eq_halfWavePropagator`);
* on every $`f \in L^1`, the tempered distribution obtained by applying the multiplier with symbol
  $`\exp(2\pi i t \|\xi\|) \psi_j(\xi)` to $`f` ({name}`TemperedDistribution.fourierMultiplierCLM`)
  is this essentially bounded function
  ({forward}`ContDiffBump.toTemperedDistribution_halfWavePropagatorLittlewoodPaleyL1`).

Since $`W_-(t) = W_+(-t)`, the operators at $`-t` are the backward localized propagators
$`W_-(t) P_j`, with the same bound. The unlocalized propagator has no such extension: it is not
bounded from $`L^1` to $`L^{\infty}`
({name (scope := "TauCeti.Analysis.PDE.Wave.UnlocalizedDispersive")}`TauCeti.not_exists_eLpNorm_halfWavePropagator_le`).

## The argument

The operator is the $`L^1 \to L^{\infty}` multiplier with the Schwartz symbol
$`\psi_j \cdot \exp(2\pi i t \|\cdot\|)` ({name}`ContDiffBump.littlewoodPaleyPiece`), whose norm is
at most any bound on the kernel $`\mathcal{F}^{-1}(\exp(2\pi i t \|\cdot\|) \psi_j)`
({name}`SchwartzMap.norm_fourierMultiplierL1_le`). The kernel bound
$`C 2^{jn} (1 + 2^j |t|)^{-(n - 1)/2}` is
{name}`ContDiffBump.exists_norm_fourierInv_phaseSymbol_sqrtNegLaplacianSymbol_mul_littlewoodPaley_le`.
Agreement with the $`L^2` propagators holds because $`W_+(t) P_j` is the $`L^2` multiplier with the
product symbol ({name}`TauCeti.phasePropagator_fourierMultiplierCLM_apply_of_ae_eq`).

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2, estimate (2.19).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal FourierTransform ContDiff SchwartzMap

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Schwartz symbol $`\psi_j \cdot \exp(2\pi i t \|\cdot\|)` of $`W_+(t) P_j`, written as the
product $`\exp(2\pi i t \|\xi\|) \psi_j(\xi)` in which the dispersive kernel bounds are stated. -/
private theorem coe_littlewoodPaleyPiece_phaseSymbol (j : ℤ) (t : ℝ) :
    ⇑(φ.littlewoodPaleyPiece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol (E := E) t) j) =
      fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * (φ.littlewoodPaley j ξ : ℂ) := by
  funext ξ
  rw [littlewoodPaleyPiece_apply, Complex.real_smul, mul_comm]

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The *frequency-localized half-wave propagator $`W_+(t) P_j` from $`L^1` to $`L^{\infty}`*: the
multiplier with the Schwartz symbol $`\exp(2\pi i t \|\xi\|) \psi_j(\xi)`, that is convolution with
its kernel $`\mathcal{F}^{-1}(\exp(2\pi i t \|\cdot\|) \psi_j)`. For complete {lean}`F` it is
$`W_+(t) P_j` on integrable functions
({forward}`ContDiffBump.halfWavePropagatorLittlewoodPaleyL1_ae_eq_halfWavePropagator`,
{forward}`ContDiffBump.toTemperedDistribution_halfWavePropagatorLittlewoodPaleyL1`), and it obeys
the dispersive estimate
({forward}`ContDiffBump.exists_norm_halfWavePropagatorLittlewoodPaleyL1_le`). -/
def halfWavePropagatorLittlewoodPaleyL1 (j : ℤ) (t : ℝ) :
    Lp F 1 (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  (φ.littlewoodPaleyPiece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol t) j).fourierMultiplierL1 F

theorem halfWavePropagatorLittlewoodPaleyL1_def (j : ℤ) (t : ℝ) :
    φ.halfWavePropagatorLittlewoodPaleyL1 F j t =
      (φ.littlewoodPaleyPiece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol t)
        j).fourierMultiplierL1 F :=
  (rfl)

/-- $`W_+(t) P_j f` is the convolution of {lean}`f` with the kernel
$`\mathcal{F}^{-1}(\exp(2\pi i t \|\cdot\|) \psi_j)` almost everywhere. -/
theorem coeFn_halfWavePropagatorLittlewoodPaleyL1 (j : ℤ) (t : ℝ)
    (f : Lp F 1 (volume : Measure E)) :
    φ.halfWavePropagatorLittlewoodPaleyL1 F j t f =ᵐ[volume] fun x ↦
      ∫ y, 𝓕⁻ (fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * (φ.littlewoodPaley j ξ : ℂ))
        (x - y) • f y := by
  rw [halfWavePropagatorLittlewoodPaleyL1_def, ← coe_littlewoodPaleyPiece_phaseSymbol,
    ← SchwartzMap.fourierInv_coe]
  exact SchwartzMap.coeFn_fourierMultiplierL1 _ f

/-- *The dispersive estimate for $`W_+(t) P_j` on $`L^1`.* Let {lean}`E` have dimension $`n`. There
is $`C \ge 0` such that for every $`j \in \mathbb{Z}` and every time $`t`, the operator
$`W_+(t) P_j` from $`L^1` to $`L^{\infty}` has norm at most $`C 2^{jn} (1 + 2^j |t|)^{-(n - 1)/2}`,
that is

$`\|W_+(t) P_j f\|_{\infty} \le C 2^{jn} (1 + 2^j |t|)^{-(n - 1)/2} \|f\|_1` for every $`f \in L^1`.
-/
theorem exists_norm_halfWavePropagatorLittlewoodPaleyL1_le :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℤ) (t : ℝ), ‖φ.halfWavePropagatorLittlewoodPaleyL1 F j t‖ ≤
      C * ((2 : ℝ) ^ j) ^ Module.finrank ℝ E *
        (1 + 2 ^ j * |t|) ^ (-((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    φ.exists_norm_fourierInv_phaseSymbol_sqrtNegLaplacianSymbol_mul_littlewoodPaley_le
  refine ⟨C, hC0, fun j t ↦ SchwartzMap.norm_fourierMultiplierL1_le _ fun x ↦ ?_⟩
  rw [SchwartzMap.fourierInv_coe, coe_littlewoodPaleyPiece_phaseSymbol]
  exact hC j t x

end NormedSpace

/-! ### Agreement with the propagators on $`L^2` and on tempered distributions -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *Agreement with the $`L^2` propagators.* Let $`P_j` be the $`L^2` Fourier multiplier with symbol
$`\psi_j`. On a function lying both in $`L^1` and in $`L^2`, the operator $`W_+(t) P_j` from $`L^1`
to $`L^{\infty}` agrees almost everywhere with the composite of the $`L^2` operators $`W_+(t)` and
$`P_j`. -/
theorem halfWavePropagatorLittlewoodPaleyL1_ae_eq_halfWavePropagator (j : ℤ) (t : ℝ)
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    {f : Lp F 1 (volume : Measure E)} {g : Lp F 2 (volume : Measure E)} (hfg : f =ᵐ[volume] g) :
    φ.halfWavePropagatorLittlewoodPaleyL1 F j t f =ᵐ[volume]
      halfWavePropagator F t (Lp.fourierMultiplierCLM F m g) := by
  set σ := φ.littlewoodPaleyPiece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol (E := E) t) j
  -- `W₊(t) Pⱼ` is the `L²` multiplier with the Schwartz symbol `σ`.
  have hσ : σ.toLp ∞ =ᵐ[volume] fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * m ξ := by
    filter_upwards [hm, σ.coeFn_toLp ENNReal.top_ne_zero] with ξ h₁ h₂
    rw [h₂, h₁, coe_littlewoodPaleyPiece_phaseSymbol]
  rw [halfWavePropagator_def, phasePropagator_fourierMultiplierCLM_apply_of_ae_eq _ t hσ]
  exact σ.fourierMultiplierL1_ae_eq_fourierMultiplierCLM hfg

/-- *$`W_+(t) P_j` on integrable functions.* For $`f \in L^1(E, F)`, the tempered distribution
obtained by applying the multiplier with symbol $`\exp(2\pi i t \|\xi\|) \psi_j(\xi)` to {lean}`f`
is the essentially bounded function
{lean}`ContDiffBump.halfWavePropagatorLittlewoodPaleyL1 φ F j t f`. -/
theorem toTemperedDistribution_halfWavePropagatorLittlewoodPaleyL1 (j : ℤ) (t : ℝ)
    (f : Lp F 1 (volume : Measure E)) :
    (φ.halfWavePropagatorLittlewoodPaleyL1 F j t f : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * (φ.littlewoodPaley j ξ : ℂ))
        (f : 𝓢'(E, F)) := by
  rw [halfWavePropagatorLittlewoodPaleyL1_def,
    SchwartzMap.toTemperedDistribution_fourierMultiplierL1, coe_littlewoodPaleyPiece_phaseSymbol]

end InnerProductSpace

end ContDiffBump
