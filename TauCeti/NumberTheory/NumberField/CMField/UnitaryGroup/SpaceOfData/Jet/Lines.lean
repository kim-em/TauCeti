/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.MvPowerSeries.LineRestriction
import TauCeti.Analysis.HeisenbergModel.Fock.LineTaylor
import TauCeti.RingTheory.MvPolynomial.JetPairing.LineRestriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Jet series along lines

Let $`\mathcal{S}(V)` be the space of data {name}`TauCeti.WeilData.spaceOfData` of $`W` at signs
$`1` with all signs $`+1`, $`\theta` a bounded linear form on it, and $`f` a vector with
$`pr_{\infty} f = f` (for instance any $`f \in \mathcal{S}_f(V)`, by
{name}`TauCeti.WeilData.projReal_eq_self_of_mem_finitePart`). The entire theta function
$`\Theta_f(y) = \theta(\varrho(\operatorname{realVec}(y)) f) \cdot \exp(|y|^2 / 2)`
({name}`TauCeti.WeilData.entireTheta`) is, on every line $`t \mapsto t a v` through $`0`, the
Gaussian line integral of {name}`TauCeti.Fock.hasFPowerSeriesOnBall_integral_cexp_gaussian`, whose
Taylor coefficients are theta values of polynomial Fock vectors. These are the jets of the jet
series $`J_a(f)` ({name}`TauCeti.WeilData.jetSeries`), so $`J_a(f)` is the Taylor series of
$`z \mapsto \Theta_f(a z)`, read on lines.

## Main results

* {forward}`TauCeti.WeilData.taylorSeries_entireTheta_smul`: the Taylor series at $`0` of
  $`t \mapsto \Theta_f(t a v)` is the restriction of $`J_a(f)` to the line spanned by $`v`.
* {forward}`TauCeti.WeilData.eq_zero_of_jetSeries_eq_zero`: for a theta functional $`\theta` of
  $`\Lambda_V` and $`a \ne 0`, $`J_a(f) = 0` forces $`f = 0`.
* {forward}`TauCeti.WeilData.jetSeries_eq_prod_of_entireTheta_smul`: if
  $`\Theta_f(c z) = \prod_i G_i(\mu_i \cdot z)` for functions $`G_i` analytic at $`0`, then
  $`J_c(f)` is the product of the Taylor series of the $`G_i` at the linear forms
  $`\Sigma_p {\mu_i}_p z_p`.

The value at $`0` of such a product is {name}`TauCeti.WeilData.apply_eq_prod_of_entireTheta_smul`,
and the jets of $`J_c(f)` themselves are {name}`TauCeti.WeilData.jetPairing_jetSeries`.

## Attribution

Adapted from the source's Taylor-line lemma, the source's vanishing lemma for jet series,
and the source's product lemma for jet series in
[grh/src/New/Derivatives/Vacuum/TightFrames.lean][TightFrames] of [lsernau/grh-lean][grh] at
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC). There $`\theta` is the fixed theta functional of the space and $`f` lies in the finite part;
here $`\theta` is a parameter and the hypothesis is $`pr_{\infty} f = f`. The line restriction is
{name}`MvPowerSeries.substLine`, and the Taylor series is {name}`TauCeti.taylorSeries`.

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207

[TightFrames]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/TightFrames.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open NumberField MeasureTheory MvPolynomial Complex
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]

/-- *Taylor series along a line*: for signs all $`+1` and $`pr_{\infty} f = f`, the Taylor series at
$`0` of $`t \mapsto \Theta_f(t a v)` is the jet series $`J_a(f)` restricted to the line spanned by
{lean}`v`, that is with $`v_p T` substituted for the variable $`z_p`. -/
theorem taylorSeries_entireTheta_smul (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {f : W.spaceOfData 1} (hf : W.projReal 1 f = f) (a : ℂ) (v : InfinitePlace E × n → ℂ) :
    taylorSeries (fun t : ℂ ↦ W.entireTheta θ f (t • a • v)) 0 =
      MvPowerSeries.substLine v (W.jetSeries θ a f) := by
  set F : (InfinitePlace E × n → ℂ) → ℂ := fun w ↦ θ (W.dataHeisenbergRep 1 (W.realVec w) f)
  have hFc : Continuous F := by fun_prop
  have hF : MemLp F ⊤ (Fock.measure (InfinitePlace E × n)) :=
    memLp_top_of_bound hFc.aestronglyMeasurable (‖θ‖ * ‖f‖) (.of_forall fun w ↦
      (θ.le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply]))
  have hline : (fun t : ℂ ↦ W.entireTheta θ f (t • a • v)) = fun t ↦
      ∫ w, cexp (t * ∑ i, a * v i * conj (w i)) * Fock.gaussian (InfinitePlace E × n) w * F w
        ∂Fock.measure (InfinitePlace E × n) := by
    funext t
    rw [W.entireTheta_eq_integral θ hf]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, F]
  ext k
  rw [hline, (Fock.hasFPowerSeriesOnBall_integral_cexp_gaussian (fun i ↦ a * v i)
    hF).hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    eq_comm, eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), mul_comm,
    ← MvPolynomial.jetPairing_linearForm_pow, jetPairing_jetSeries,
    map_realIntegrated_eq_integral_realVec]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp [Fock.polyVector_apply, F, mul_assoc, mul_left_comm]

/-- *A vector is determined by its jet series*: for signs all $`+1`, a theta functional {lean}`θ` of
the rational vectors $`\Lambda_V`, $`pr_{\infty} f = f` and $`a \ne 0`, if $`J_a(f) = 0` then
$`f = 0`. -/
theorem eq_zero_of_jetSeries_eq_zero (V : FramedHermitianSpace E (1 : n → ℤˣ))
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData 1}
    (hf : W.projReal 1 f = f) {a : ℂ} (ha : a ≠ 0) (h : W.jetSeries θ a f = 0) : f = 0 := by
  refine W.eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero V hθ fun y ↦ ?_
  -- On the line through `y`, `Θ_f` has Taylor series `0`, so it vanishes there.
  have hd : Differentiable ℂ fun t : ℂ ↦ W.entireTheta θ f (t • a • y) :=
    (W.differentiable_entireTheta θ hf).comp (by fun_prop)
  have hline : (fun t : ℂ ↦ W.entireTheta θ f (t • a • y)) = 0 :=
    AnalyticOnNhd.eq_of_taylorSeries_eq (a := 0) (hd.differentiableOn.analyticOnNhd isOpen_univ)
      (fun _ _ ↦ analyticAt_const)
      (by rw [W.taylorSeries_entireTheta_smul θ hf, h, map_zero, Pi.zero_def, taylorSeries_const,
        map_zero])
  have hy := congrFun hline a⁻¹
  simp only [smul_smul, inv_mul_cancel₀ ha, one_smul, entireTheta_apply, Pi.zero_apply,
    mul_eq_zero, Complex.exp_ne_zero, or_false] at hy
  exact hy

/-- *Products along linear forms*: for signs all $`+1` and $`pr_{\infty} f = f`, if
$`\Theta_f(c z) = \prod_i G_i(\mu_i \cdot z)` for all $`z`, with every $`G_i` analytic at $`0`, then
the jet series $`J_c(f)` is the product of the Taylor series of the $`G_i` at $`0`, evaluated at the
linear forms $`\Sigma_p {\mu_i}_p z_p`. -/
theorem jetSeries_eq_prod_of_entireTheta_smul (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {f : W.spaceOfData 1} (hf : W.projReal 1 f = f) {ι : Type*} [Fintype ι] {G : ι → ℂ → ℂ}
    (hG : ∀ i, AnalyticAt ℂ (G i) 0) {c : ℂ} {μ : ι → InfinitePlace E × n → ℂ}
    (h : ∀ z, W.entireTheta θ f (c • z) = ∏ i, G i (μ i ⬝ᵥ z)) :
    W.jetSeries θ c f = ∏ i, (taylorSeries (G i) 0).subst (∑ p, μ i p • MvPowerSeries.X p) := by
  refine MvPowerSeries.ext_of_forall_substLine_eq fun v ↦ ?_
  have hfun : (fun t : ℂ ↦ W.entireTheta θ f (t • c • v)) =
      ∏ i, fun t ↦ G i ((μ i ⬝ᵥ v) * t) := by
    funext t
    rw [smul_comm, h, Finset.prod_apply]
    simp only [dotProduct_smul, smul_eq_mul, mul_comm]
  rw [← W.taylorSeries_entireTheta_smul θ hf, hfun,
    taylorSeries_prod (f := fun i t ↦ G i ((μ i ⬝ᵥ v) * t)) Finset.univ
      fun i _ ↦ (hG i).comp_of_eq (by fun_prop) (mul_zero _), map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MvPowerSeries.substLine_subst_sum_smul_X,
    taylorSeries_comp_mul_left (by simpa using hG i), mul_zero]

end TauCeti.WeilData
