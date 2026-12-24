/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.NormLowerBound
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Fourier.Multiplier.Density
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev estimates by Bessel-potential norms force a Hilbert transform bound

Let $`X` be a complex Banach space, $`1 \le p < \infty`, and let
$`J^s = \mathcal{F}^- (\langle\xi\rangle^s \mathcal{F} \cdot)`, with
$`\langle\xi\rangle = (1 + \|\xi\|^2)^{1 / 2}`, be the Bessel potential defining Mathlib's spaces
$`H^{s,p}`. Suppose that the $`k`-th derivative in a direction $`v` is controlled by the $`H^{k,p}`
norm on Schwartz functions:

$`\|\partial_v^k \varphi\|_p \le A \|\varphi\|_{H^{k,p}}` for every
$`\varphi \in \mathcal{S}(V, X)`,

as it is when the $`W^{k,p}` norm, a sum of $`L^p` norms of derivatives, is bounded by $`A` times
the $`H^{k,p}` norm. Since $`\partial_v` has the symbol $`2\pi i \langle \xi, v \rangle`, the
operator $`\partial_v^k J^{-k}` is the Fourier multiplier with symbol $`(-2\pi)^k R(\xi)^k`, where
$`R(\xi) = -i \langle \xi, v \rangle / \langle\xi\rangle` is the regularized Riesz symbol
{name}`NNReal.regularizedRieszSymbol` with parameter $`1` and direction $`v`. Every Schwartz
frequency datum $`s` is $`\mathcal{F}(J^k \varphi)` for the Schwartz function
$`\varphi = J^{-k} \mathcal{F}^- s`, so the estimate is a multiplier bound for $`R^k` with constant
$`A / (2\pi)^k`, first on Schwartz data and then on the whole inverse Fourier core
({name}`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap`). More generally, an estimate
for the mixed derivative $`\partial^u = \partial_{u(0)} \cdots \partial_{u(k - 1)}` along
$`u : \operatorname{Fin}(k) \to V` is a multiplier bound for the product of the regularized Riesz
symbols in the directions $`u(i)`.

For a unit vector $`v` and odd $`k`, dilating frequencies in the direction $`v` turns $`R^k` into
$`\pm (-i \operatorname{sgn} \langle \xi, v \rangle)`, so the line Hilbert transform on
$`L^p(\mathbb{R}; X)` has norm at most $`A / (2\pi)^k`
({name}`TauCeti.fourierMultiplierNorm_hilbert_le_regularizedRiesz_pow`). In particular an
equivalence of the $`W^{k,p}` and $`H^{k,p}` norms on $`X`-valued functions for one odd $`k` forces
the Hilbert transform to be bounded on $`L^p(\mathbb{R}; X)`, which by the Burkholder–Bourgain
theorem characterizes the UMD spaces $`X`. With the bracket $`(1 + 4\pi^2 \|\xi\|^2)^{1 / 2}` in
place of $`\langle\xi\rangle` the constant would be $`A` itself.

## Main declarations

* {forward}`TauCeti.fourierMultiplierBound_prod_regularizedRieszSymbol_of_eLpNorm_iteratedLineDerivOp_le`:
  an estimate for $`\partial^u` gives the multiplier bound $`A / (2\pi)^k` for the product of the
  regularized Riesz symbols in the directions $`u(i)`.
* {forward}`TauCeti.fourierMultiplierBound_regularizedRieszSymbol_pow_of_eLpNorm_iteratedLineDerivOp_le`:
  the estimate gives the multiplier bound $`A / (2\pi)^k` for the $`k`-th power of the regularized
  Riesz symbol, for every direction and every $`k`.
* {forward}`TauCeti.fourierMultiplierNorm_hilbert_le_of_eLpNorm_iteratedLineDerivOp_le`: for a unit
  direction and odd $`k`, the line Hilbert multiplier norm is at most $`A / (2\pi)^k`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §5.6, pp. 452–457 (necessity of the UMD property for the equivalence of
  Sobolev and Bessel-potential norms).
-/

public section

noncomputable section

open MeasureTheory FourierTransform LineDeriv SchwartzMap
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The product of the regularized Riesz symbols
$`-i \langle \xi, u(s) \rangle / \langle\xi\rangle`, multiplied by $`(-2\pi)^k`, is the symbol
$`\prod_s 2\pi i \langle \xi, u(s) \rangle` of $`\partial^u` times the symbol
$`\langle\xi\rangle^{-k}` of $`J^{-k}`. -/
private theorem prod_two_pi_I_inner_mul_one_add_norm_sq_rpow {k : ℕ} (u : Fin k → V) (ξ : V) :
    (∏ s, (2 * Real.pi * Complex.I * ⟪ξ, u s⟫)) *
        (((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) =
      (-(2 * Real.pi) : ℂ) ^ k * ∏ s, NNReal.regularizedRieszSymbol 1 (u s) ξ := by
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hw : (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) = (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_mul_natCast hpos.le]
    congr 1
    ring
  rw [hw, Complex.ofReal_pow, ← Fin.prod_const k, ← Fin.prod_const k, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [NNReal.regularizedRieszSymbol_apply, NNReal.coe_one]
  push_cast
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Schwartz function $`\varphi = J^{-k} \mathcal{F}^- s` attached to a Schwartz frequency datum
{lean}`s`: its {lean}`k`-th Bessel potential is $`\mathcal{F}^- s`, and its derivative $`\partial^u`
along {lean}`u : Fin k → V` is $`(-2\pi)^k \mathcal{F}^-((\prod_i R_{u(i)}) s)`. -/
private theorem exists_schwartzMap_iteratedLineDerivOp_eq {k : ℕ} (u : Fin k → V)
    (s : 𝓢(V, X)) :
    ∃ φ : 𝓢(V, X),
      ⇑(fourierMultiplierCLM X (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) φ) =
          𝓕⁻ (s : V → X) ∧
        ⇑(∂^{u} φ) = (-(2 * Real.pi) : ℂ) ^ k •
          𝓕⁻ (fun ξ ↦ (∏ i, NNReal.regularizedRieszSymbol 1 (u i) ξ) • s ξ) := by
  refine ⟨fourierMultiplierCLM X (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ))
    (𝓕⁻ s), ?_, ?_⟩
  · rw [fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg, fourierInv_coe]
  · set ψ : 𝓢(V, X) := ∂^{u} (fourierMultiplierCLM X
      (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) (𝓕⁻ s))
    have hF (ξ : V) : 𝓕 ψ ξ =
        ((-(2 * Real.pi) : ℂ) ^ k * ∏ i, NNReal.regularizedRieszSymbol 1 (u i) ξ) • s ξ := by
      simp only [ψ, fourier_iteratedLineDerivOp_apply,
        fourier_fourierMultiplierCLM_apply (by fun_prop : Function.HasTemperateGrowth
          fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)),
        fourier_fourierInv_eq, smul_smul, prod_two_pi_I_inner_mul_one_add_norm_sq_rpow]
    have hinv : 𝓕⁻ (𝓕 ψ) = ψ := fourierInv_fourier_eq ψ
    rw [← hinv, fourierInv_coe, ← Real.fourierInv_const_smul]
    congr 1
    ext ξ
    rw [Pi.smul_apply, hF, mul_smul]

/-- *A Sobolev estimate by the Bessel-potential norm is a Riesz multiplier bound.* Let
$`1 \le p < \infty`, $`k \in \mathbb{N}` and {lean}`u : Fin k → V`. If
$`\|\partial^u \varphi\|_p \le A \|\varphi\|_{H^{k,p}}` for every Schwartz function
$`\varphi : V \to X`, where $`\partial^u = \partial_{u(0)} \cdots \partial_{u(k - 1)}`, then the
product of the regularized Riesz symbols $`-i \langle \xi, u(i) \rangle / \langle\xi\rangle` is a
Fourier multiplier on $`L^p(V; X)` with bound $`A / (2\pi)^k`. -/
theorem fourierMultiplierBound_prod_regularizedRieszSymbol_of_eLpNorm_iteratedLineDerivOp_le
    (hp : p ≠ ∞) {k : ℕ} (u : Fin k → V) {A : ℝ≥0}
    (h : ∀ φ : 𝓢(V, X), eLpNorm ((∂^{u} φ : 𝓢(V, X)) : V → X) p volume ≤
      A * ‖toBesselPotentialSpaceCLM (k : ℝ) p φ‖ₑ) :
    FourierMultiplierBound p
      (fun ξ : V ↦ (∏ i, NNReal.regularizedRieszSymbol 1 (u i) ξ) • ContinuousLinearMap.id ℂ X)
      (A / (2 * NNReal.pi) ^ k) := by
  set m : V → X →L[ℂ] X :=
    fun ξ ↦ (∏ i, NNReal.regularizedRieszSymbol 1 (u i) ξ) • ContinuousLinearMap.id ℂ X
  have hmeas : Measurable fun ξ ↦ ∏ i, NNReal.regularizedRieszSymbol 1 (u i) ξ :=
    Finset.measurable_prod _ fun i _ ↦ NNReal.measurable_regularizedRieszSymbol 1 (u i)
  have hbound (ξ : V) : ‖m ξ‖ ≤ ∏ i, ‖u i‖ := by
    simp only [m]
    rw [norm_smul, norm_prod, ← mul_one (∏ i, ‖u i‖)]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ NNReal.norm_regularizedRieszSymbol_le 1 (u i) ξ) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hm : AEStronglyMeasurable m :=
    hmeas.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hc : (2 * NNReal.pi) ^ k ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero NNReal.pi_ne_zero)
  have hsym : IsFourierSymbol volume m := isFourierSymbol_iff.2 ⟨⟨_, .of_forall hbound⟩,
    fun x ↦ (ContinuousLinearMap.apply ℂ X x).continuous.comp_aestronglyMeasurable hm⟩
  refine FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans_le Fact.out).ne' hsym
    fun a ha hap ↦ eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap hp hsym
      (fun s ↦ ?_) ha hap
  obtain ⟨φ, hJ, hD⟩ := exists_schwartzMap_iteratedLineDerivOp_eq u s
  have hφ := h φ
  rw [hD, eLpNorm_const_smul] at hφ
  have hH : ‖toBesselPotentialSpaceCLM (k : ℝ) p φ‖ₑ = eLpNorm (𝓕⁻ (s : V → X)) p volume := by
    rw [eNorm_eq_iff_norm_eq.2 (BesselPotentialSpace.norm_toLp_eq _).symm, Lp.eNorm_def,
      eLpNorm_congr_ae (coeFn_toLp_toBesselPotentialSpaceCLM φ), hJ]
  have h2π : ‖(-(2 * Real.pi) : ℂ) ^ k‖ₑ = ((2 * NNReal.pi) ^ k : ℝ≥0) := by
    simp [eNorm_eq_nnNorm, ← NNReal.coe_real_pi]
  rw [hH, h2π] at hφ
  simp only [m, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top).1 ?_
  rwa [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hc]

/-- *A directional Sobolev estimate is a Riesz multiplier bound.* Let $`1 \le p < \infty`,
$`v \in V` and $`k \in \mathbb{N}`. If $`\|\partial_v^k \varphi\|_p \le A \|\varphi\|_{H^{k,p}}` for
every Schwartz function $`\varphi : V \to X`, then the {lean}`k`-th power of the regularized Riesz
symbol $`-i \langle \xi, v \rangle / \langle\xi\rangle` is a Fourier multiplier on $`L^p(V; X)` with
bound $`A / (2\pi)^k`. -/
theorem fourierMultiplierBound_regularizedRieszSymbol_pow_of_eLpNorm_iteratedLineDerivOp_le
    (hp : p ≠ ∞) (v : V) (k : ℕ) {A : ℝ≥0}
    (h : ∀ φ : 𝓢(V, X), eLpNorm ((∂^{fun _ : Fin k ↦ v} φ : 𝓢(V, X)) : V → X) p volume ≤
      A * ‖toBesselPotentialSpaceCLM (k : ℝ) p φ‖ₑ) :
    FourierMultiplierBound p
      (fun ξ : V ↦ NNReal.regularizedRieszSymbol 1 v ξ ^ k • ContinuousLinearMap.id ℂ X)
      (A / (2 * NNReal.pi) ^ k) := by
  simpa only [Fin.prod_const] using
    fourierMultiplierBound_prod_regularizedRieszSymbol_of_eLpNorm_iteratedLineDerivOp_le hp _ h

/-- *Sobolev estimates force a Hilbert transform bound.* Let $`1 \le p < \infty`, let {lean}`v` be a
unit vector and {lean}`k` odd. If $`\|\partial_v^k \varphi\|_p \le A \|\varphi\|_{H^{k,p}}` for
every Schwartz function $`\varphi : V \to X`, then the Hilbert transform on $`L^p(\mathbb{R}; X)`
has multiplier norm at most $`A / (2\pi)^k`. Such an estimate holds whenever the $`W^{k,p}` norm,
which contains the $`L^p` norm of $`\partial_v^k \varphi` for a coordinate direction {lean}`v`, is
bounded by {lean}`A` times the $`H^{k,p}` norm on Schwartz functions. -/
theorem fourierMultiplierNorm_hilbert_le_of_eLpNorm_iteratedLineDerivOp_le (hp : p ≠ ∞)
    {v : V} (hv : ‖v‖ = 1) {k : ℕ} (hk : Odd k) {A : ℝ≥0}
    (h : ∀ φ : 𝓢(V, X), eLpNorm ((∂^{fun _ : Fin k ↦ v} φ : 𝓢(V, X)) : V → X) p volume ≤
      A * ‖toBesselPotentialSpaceCLM (k : ℝ) p φ‖ₑ) :
    fourierMultiplierNorm p (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      (A / (2 * NNReal.pi) ^ k : ℝ≥0) :=
  (fourierMultiplierNorm_hilbert_le_regularizedRiesz_pow (zero_lt_one.trans_le Fact.out).ne' 1
    hv hk).trans
      (fourierMultiplierBound_regularizedRieszSymbol_pow_of_eLpNorm_iteratedLineDerivOp_le hp v k
        h).norm_le

end TauCeti
