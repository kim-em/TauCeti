/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.RieszDerivative.L2
public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Bessel derivatives of Schwartz functions

The order-$`s` Bessel derivative {forward}`SchwartzMap.besselDeriv` $`s` is the Fourier multiplier
with symbol $`\langle\xi\rangle^s = (1 + \|\xi\|^2)^{s / 2}` on Schwartz space. It is the real-order
case of the complex-order Bessel potential {name}`SchwartzMap.besselPotentialCLM`, the simp normal
form of that potential at a real order $`s` cast to $`\mathbb{C}`
({forward}`SchwartzMap.besselPotentialCLM_ofReal_eq_besselDeriv`). It is therefore Mathlib's Bessel
potential {name}`TemperedDistribution.besselPotential` restricted to Schwartz functions
({forward}`SchwartzMap.toTemperedDistributionCLM_besselDeriv`), so with Mathlib's normalization of
the Fourier transform it is $`(1 - (2\pi)^{-2} \Delta)^{s / 2}`, not $`(1 - \Delta)^{s / 2}`. Unlike
the Riesz derivative {name}`SchwartzMap.rieszDeriv`, whose symbol $`(2\pi\|\xi\|)^s` is singular at
the origin, the Bessel derivative maps Schwartz space to itself at every real order, and the
$`H^{s,p}` norm of a Schwartz function $`f` is the $`L^p` norm of $`J^s f`.

## Main declarations

* {forward}`SchwartzMap.besselDeriv`: the Bessel derivative $`J^s` as a continuous linear map of
  Schwartz space.
* {forward}`SchwartzMap.fourier_besselDeriv_apply`: on the Fourier side, $`J^s` is multiplication by
  $`\langle\xi\rangle^s`.
* {forward}`SchwartzMap.besselPotentialCLM_ofReal_eq_besselDeriv`: the complex-order Bessel
  potential at the real order $`s` is $`J^s`.
* {forward}`SchwartzMap.toTemperedDistributionCLM_besselDeriv`: $`J^s` is Mathlib's
  {name}`TemperedDistribution.besselPotential` on Schwartz functions.
* {forward}`SchwartzMap.besselDeriv_zero`, {forward}`SchwartzMap.besselDeriv_besselDeriv`:
  $`J^0 = 1` and $`J^s J^t = J^{s + t}`; {forward}`SchwartzMap.besselPotentialCLM_besselDeriv_apply`
  and {forward}`SchwartzMap.besselDeriv_besselPotentialCLM_apply` compose $`J^s` with complex
  orders.
* {forward}`SchwartzMap.norm_toBesselPotentialSpaceCLM_besselDeriv`:
  $`\|J^s u\|_{H^r} = \|u\|_{H^{r + s}}`.
* {forward}`SchwartzMap.besselDeriv_two`: $`J^2 = 1 - (2\pi)^{-2} \Delta`.
* {forward}`SchwartzMap.besselDeriv_fourierMultiplierCLM`,
  {forward}`SchwartzMap.besselDeriv_compSubConstCLM`,
  {forward}`SchwartzMap.besselDeriv_compCLMOfContinuousLinearEquiv`: $`J^s` commutes with every
  Fourier multiplier, with translations and with linear isometries.
* {forward}`SchwartzMap.eLpNorm_besselDeriv_two`: Plancherel,
  $`\|J^s f\|_2 = \|\langle\xi\rangle^s \mathcal{F} f\|_2`.
* {forward}`SchwartzMap.eLpNorm_rieszDeriv_two_le`: for $`s \ge 0`,
  $`\|D^s f\|_2 \le (2\pi)^s \|J^s f\|_2`, because
  $`(2\pi\|\xi\|)^s \le (2\pi)^s \langle\xi\rangle^s`.

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V, §3
  (the Bessel potentials).
-/

public section

open FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace SchwartzMap

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The *Bessel derivative* $`J^s` of order {lean}`s` on Schwartz functions: the complex-order
Bessel potential {name}`SchwartzMap.besselPotentialCLM` at the real order {lean}`s`, i.e. the
Fourier multiplier with symbol $`\langle\xi\rangle^s = (1 + \|\xi\|^2)^{s / 2}`. It is
$`(1 - (2\pi)^{-2} \Delta)^{s / 2}`, Mathlib's Bessel potential
{name}`TemperedDistribution.besselPotential` restricted to Schwartz space. -/
noncomputable def besselDeriv (s : ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  besselPotentialCLM (s : ℂ)

/-- At a real order {lean}`s`, the complex-order Bessel potential is the Bessel derivative. This is
the simp normal form of the real-order Bessel potential. -/
@[simp]
theorem besselPotentialCLM_ofReal_eq_besselDeriv (s : ℝ) :
    besselPotentialCLM (E := E) (F := F) (s : ℂ) = besselDeriv s :=
  (rfl)

/-- The Bessel derivative is the Fourier multiplier with symbol $`(1 + \|\xi\|^2)^{s / 2}`. -/
theorem besselDeriv_eq_fourierMultiplierCLM (s : ℝ) :
    besselDeriv (E := E) (F := F) s =
      fourierMultiplierCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
  besselPotentialCLM_ofReal s

/-- *The Bessel derivative on the Fourier side*:
$`\mathcal{F} (J^s f) \xi = (1 + \|\xi\|^2)^{s / 2} \cdot \mathcal{F} f \xi`. -/
@[simp]
theorem fourier_besselDeriv_apply (s : ℝ) (f : 𝓢(E, F)) (ξ : E) :
    𝓕 (besselDeriv s f) ξ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [besselDeriv_eq_fourierMultiplierCLM]
  exact fourier_fourierMultiplierCLM_apply (by fun_prop) f ξ

/-- Bessel derivatives commute with the Laplacian: $`J^s(\Delta f) = \Delta(J^s f)`. -/
theorem besselDeriv_laplacian (s : ℝ) (f : 𝓢(E, F)) :
    besselDeriv s (Δ f) = Δ (besselDeriv s f) := by
  rw [besselDeriv_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_laplacian _ f

/-- *Bessel derivatives commute with linear isometries*: for a linear isometric equivalence
{lean}`A`, $`J^s (f \circ A) = (J^s f) \circ A`. In particular $`J^s` commutes with rotations. -/
@[simp]
theorem besselDeriv_compCLMOfContinuousLinearEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (A : W ≃ₗᵢ[ℝ] E) (s : ℝ) (f : 𝓢(E, F)) :
    besselDeriv s (compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f) =
      compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv (besselDeriv s f) := by
  simp only [besselDeriv_eq_fourierMultiplierCLM]
  have h := fourierMultiplierCLM_compCLMOfContinuousLinearEquiv A
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f
  have hA : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ∘ A =
      fun ξ : W ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
    ext ξ
    simp
  rwa [hA] at h

variable [CompleteSpace F]

/-- The Bessel derivative of order zero is the identity. -/
@[simp]
theorem besselDeriv_zero : besselDeriv (E := E) (F := F) 0 = ContinuousLinearMap.id ℂ _ := by
  rw [besselDeriv, Complex.ofReal_zero, besselPotentialCLM_zero]

/-- *Bessel derivatives compose by adding their orders*: $`J^s(J^t f) = J^{s + t} f`, at all
real orders. -/
@[simp]
theorem besselDeriv_besselDeriv (s t : ℝ) (f : 𝓢(E, F)) :
    besselDeriv s (besselDeriv t f) = besselDeriv (s + t) f := by
  simp only [besselDeriv, besselPotentialCLM_besselPotentialCLM_apply, Complex.ofReal_add, add_comm]

/-- A Bessel potential of complex order {lean}`w` after a Bessel derivative adds the orders:
$`J^w(J^t f) = J^{t + w} f`. -/
@[simp]
theorem besselPotentialCLM_besselDeriv_apply (w : ℂ) (t : ℝ) (f : 𝓢(E, F)) :
    besselPotentialCLM w (besselDeriv t f) = besselPotentialCLM (t + w) f :=
  besselPotentialCLM_besselPotentialCLM_apply (t : ℂ) w f

/-- A Bessel derivative after a Bessel potential of complex order {lean}`z` adds the orders:
$`J^s(J^z f) = J^{z + s} f`. -/
@[simp]
theorem besselDeriv_besselPotentialCLM_apply (s : ℝ) (z : ℂ) (f : 𝓢(E, F)) :
    besselDeriv s (besselPotentialCLM z f) = besselPotentialCLM (z + s) f :=
  besselPotentialCLM_besselPotentialCLM_apply z (s : ℂ) f

/-- The Bessel derivative of a Schwartz function is Mathlib's Bessel potential
{lean}`TemperedDistribution.besselPotential E F s` of the corresponding tempered distribution. -/
theorem toTemperedDistributionCLM_besselDeriv (s : ℝ) (u : 𝓢(E, F)) :
    (besselDeriv s u : 𝓢'(E, F)) = besselPotential E F s (u : 𝓢'(E, F)) :=
  toTemperedDistributionCLM_besselPotentialCLM_ofReal s u

/-- The $`L^p` part of a Schwartz function in $`H^{r,p}` is its Bessel derivative of order
{lean}`r`. -/
theorem toLp_toBesselPotentialSpaceCLM_eq_besselDeriv (r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢(E, F)) :
    (toBesselPotentialSpaceCLM r p u).toLp = (besselDeriv r u).toLp p :=
  toLp_toBesselPotentialSpaceCLM_eq_besselPotentialCLM r p u

/-- Bessel derivatives compose by adding their orders: $`J^s \circ J^t = J^{s + t}`. -/
theorem besselDeriv_comp_besselDeriv (s t : ℝ) :
    besselDeriv (E := E) (F := F) s ∘L besselDeriv t = besselDeriv (s + t) := by
  ext1 f
  exact besselDeriv_besselDeriv s t f

/-- The Bessel derivative of order two is the differential operator $`1 - (2\pi)^{-2} \Delta`. -/
theorem besselDeriv_two (f : 𝓢(E, F)) :
    besselDeriv 2 f = f - ((2 * Real.pi) ^ 2)⁻¹ • Δ f := by
  rw [← fourierMultiplierCLM_one_add_norm_sq, besselDeriv_eq_fourierMultiplierCLM]
  norm_num

/-- *Bessel derivatives commute with Fourier multipliers*: $`J^s(T_g f) = T_g(J^s f)` for every
symbol {lean}`g` of temperate growth. -/
theorem besselDeriv_fourierMultiplierCLM {g : E → ℂ} (hg : g.HasTemperateGrowth) (s : ℝ)
    (f : 𝓢(E, F)) :
    besselDeriv s (fourierMultiplierCLM F g f) = fourierMultiplierCLM F g (besselDeriv s f) := by
  have hs : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [besselDeriv_eq_fourierMultiplierCLM, fourierMultiplierCLM_fourierMultiplierCLM_apply hs hg,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hg hs, mul_comm]

/-- Bessel derivatives commute with directional derivatives:
$`J^s(\partial_m f) = \partial_m(J^s f)`. -/
theorem besselDeriv_lineDerivOp (s : ℝ) (m : E) (f : 𝓢(E, F)) :
    besselDeriv s (∂_{m} f) = ∂_{m} (besselDeriv s f) := by
  have hm : (inner ℝ · m : E → ℝ).HasTemperateGrowth := by fun_prop
  simp only [lineDeriv_eq_fourierMultiplierCLM, map_smul, ← fourierMultiplierCLM_ofReal ℂ hm]
  rw [besselDeriv_fourierMultiplierCLM (by fun_prop)]

/-- *Bessel derivatives commute with translations*: $`J^s (f (\cdot - a)) = (J^s f) (\cdot - a)`. -/
@[simp]
theorem besselDeriv_compSubConstCLM (s : ℝ) (f : 𝓢(E, F)) (a : E) :
    besselDeriv s (f.compSubConstCLM ℂ a) = (besselDeriv s f).compSubConstCLM ℂ a := by
  rw [besselDeriv_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_compSubConstCLM (by fun_prop) f a

end NormedSpace

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The $`H^r` norm of $`J^s u` is the $`H^{r + s}` norm of {lean}`u`. -/
@[simp]
theorem norm_toBesselPotentialSpaceCLM_besselDeriv (r s : ℝ) (u : 𝓢(E, F)) :
    ‖toBesselPotentialSpaceCLM r 2 (besselDeriv s u)‖ =
      ‖toBesselPotentialSpaceCLM (r + s) 2 u‖ := by
  rw [besselDeriv, norm_toBesselPotentialSpaceCLM_besselPotentialCLM, Complex.ofReal_re]

/-- *Plancherel's theorem for Bessel derivatives*:
$`\|J^s f\|_2 = \|\langle\xi\rangle^s \mathcal{F} f\|_2`. -/
theorem eLpNorm_besselDeriv_two (s : ℝ) (f : 𝓢(E, F)) :
    eLpNorm (besselDeriv s f) 2 volume =
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ) 2 volume := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h := norm_toBesselPotentialSpaceCLM s f
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_toBesselPotentialSpaceCLM_eq_besselDeriv,
    norm_toLp, ENNReal.toReal_eq_toReal_iff'
    ((besselDeriv s f).eLpNorm_lt_top 2 volume).ne] at h
  · exact h
  · rw [← eLpNorm_congr_ae (.of_forall (smulLeftCLM_apply_apply hw (𝓕 f)))]
    exact (eLpNorm_lt_top _ 2 volume).ne

end InnerProductSpace

/-- *The Riesz derivative is bounded by the Bessel derivative in $`L^2`*: for $`s \ge 0`,
$`\|D^s f\|_2 \le (2\pi)^s \|J^s f\|_2`. -/
theorem eLpNorm_rieszDeriv_two_le (f : 𝓢(E, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    eLpNorm (f.rieszDeriv s) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ s) * eLpNorm (besselDeriv s f) 2 volume := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hs' : -(Module.finrank ℝ E : ℝ) / 2 < s := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  have h : besselPotential E ℂ s ((f.toLp 2 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (((besselDeriv s f).toLp 2 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
      toTemperedDistributionCLM_besselDeriv]
  have hle := (f.isRieszDerivOf_toLp hs').eNorm_le_of_besselPotential_eq hs.le h
  rw [Lp.eNorm_toLp, Lp.eNorm_def] at hle
  refine hle.trans_eq ?_
  rw [eLpNorm_congr_ae ((besselDeriv s f).coeFn_toLp two_ne_zero volume)]

end SchwartzMap
