/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.OptimalProposal
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-normalized importance sampling: the asymptotic variance

The self-normalized importance sampling estimate of $`\mu = \int f \, dp` from samples $`X(i)` of
law $`q` is the ratio $`\sum f(X(i))\, w(X(i)) / \sum w(X(i))`, where $`w = dp/dq` is the importance
weight. For probability measures $`p \ll q` such that $`w` and $`f w` are square integrable for
$`q`, its fluctuations around $`\mu` are asymptotically normal, of variance
$`\int w^2 (f - \mu)^2 \, dq` divided by the number of samples (the delta method applied to the
ratio). This file defines that asymptotic variance and bounds it from both sides, uniformly in the
proposal.

* {forward}`TauCeti.snisAsymptoticVariance` applied to $`p`, $`q` and $`f`, the lower Lebesgue
  integral $`\int^{-} (dp/dq)^2 \|f - \mu\|_e^2 \, dq` in $`\mathbb{R}\ge0\infty`. Against the
  proposal $`q = p` it is the variance $`\operatorname{evariance}(f, p)` of plain Monte Carlo
  ({forward}`TauCeti.snisAsymptoticVariance_self`).
* {forward}`TauCeti.snisAsymptoticVariance_eq_lintegral_mul_isWeight_sq`: for σ-finite $`p` it is
  the second moment $`\int^{-} \|(f - \mu) w\|_e^2 \, dq` of the importance sampling integrand of
  $`f - \mu`.
* {forward}`TauCeti.snisAsymptoticVariance_eq_lintegral_rnDeriv_mul`: when every $`q`-null set is
  $`|f - \mu| p`-null (for instance when $`p \ll q`), it is $`\int^{-} w \|f - \mu\|_e^2 \, dp`.
* {forward}`TauCeti.sq_lintegral_le_snisAsymptoticVariance` (Hesterberg): for a probability proposal
  under the same condition, the asymptotic variance is at least
  $`\left(\int^{-} \|f - \mu\|_e \, dp\right)^2`. This is the Kahn–Marshall bound
  {name}`TauCeti.sq_lintegral_le_lintegral_mul_isWeight_sq` for $`f - \mu`. So no such proposal
  gives a self-normalized estimate of vanishing asymptotic variance unless $`f = \mu` $`p`-almost
  everywhere. For σ-finite $`p` and almost everywhere measurable $`f` with
  $`\int^{-} \|f - \mu\|_e \, dp < \infty`, the bound is attained by
  {name}`TauCeti.optimalProposal` of $`p` and $`f - \mu`, the proposal proportional to
  $`|f - \mu| p`: by the second-moment form above, this is
  {name}`TauCeti.lintegral_mul_isWeight_optimalProposal_sq` for $`f - \mu`.
* {forward}`TauCeti.snisAsymptoticVariance_le_of_le`: if $`dp/dq \le c` almost everywhere for $`q`,
  the asymptotic variance is at most $`c \cdot \operatorname{evariance}(f, p)`; no support condition
  is needed.
* {forward}`TauCeti.snisAsymptoticVariance_defensive_le` (Hesterberg): for the defensive mixture
  $`a p + (1 - a) q` with $`0 < a \le 1`, the asymptotic variance is at most
  $`\operatorname{evariance}(f, p) / a`, whatever the proposal $`q`.

## References

* Art B. Owen, _Monte Carlo theory, methods and examples_, chapter 9 (Importance sampling),
  equations (9.8) and (9.10), pp. 9–10; Theorem 9.5, p. 28; Exercises 9.8 and 9.15, pp. 40–42.
* T. Hesterberg, _Advances in importance sampling_, PhD thesis, Stanford University, 1988.
* T. Hesterberg, _Weighted average importance sampling and defensive mixture distributions_,
  Technometrics 37 (1995), 185–194.
-/

public section

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {p q : Measure α} {f : α → ℝ}

/-- The asymptotic variance of the self-normalized importance sampling estimate of $`\int f \, dp`
from samples of law {lean}`q`: the lower Lebesgue integral
$`\int^{-} (dp/dq)^2 \|f - \int f \, dp\|_e^2 \, dq` in $`\mathbb{R}\ge0\infty`, with $`dp/dq` the
Radon–Nikodym derivative {lean}`p.rnDeriv q`. For probability measures $`p \ll q` such that
$`w = dp/dq` and $`f w` are square integrable for {lean}`q`, the delta method identifies it as the
variance of the Gaussian limit of $`\sqrt{n}` times the error of the estimate from $`n` independent
samples (Owen, equation (9.8)). -/
noncomputable def snisAsymptoticVariance (p q : Measure α) (f : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, p.rnDeriv q x ^ 2 * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂q

theorem snisAsymptoticVariance_def (p q : Measure α) (f : α → ℝ) :
    snisAsymptoticVariance p q f = ∫⁻ x, p.rnDeriv q x ^ 2 * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂q :=
  (rfl)

/-- Sampling from the target itself, the asymptotic variance of the self-normalized estimate is the
variance of {lean}`f` under {lean}`p`: the weights are $`1` and the estimate is the plain average.
-/
@[simp]
theorem snisAsymptoticVariance_self (p : Measure α) [SigmaFinite p] (f : α → ℝ) :
    snisAsymptoticVariance p p f = evariance f p := by
  rw [snisAsymptoticVariance_def, evariance]
  refine lintegral_congr_ae ?_
  filter_upwards [p.rnDeriv_self] with x hx
  simp [hx]

/-- For a σ-finite target {lean}`p`, the asymptotic variance of the self-normalized estimate is the
second moment $`\int^{-} \|(f - \mu) w\|_e^2 \, dq` of the importance sampling integrand of
$`f - \mu`, where $`\mu = \int f \, dp` and $`w` is the importance weight
{lean}`TauCeti.isWeight p q`. -/
theorem snisAsymptoticVariance_eq_lintegral_mul_isWeight_sq (p : Measure α) [SigmaFinite p]
    (q : Measure α) (f : α → ℝ) :
    snisAsymptoticVariance p q f =
      ∫⁻ x, ‖(f x - ∫ y, f y ∂p) * isWeight p q x‖ₑ ^ 2 ∂q := by
  rw [snisAsymptoticVariance_def]
  refine lintegral_congr_ae ?_
  filter_upwards [eNorm_isWeight_ae_eq (p := p) (q := q)] with x hx
  rw [eNorm_mul, hx, mul_pow, mul_comm]

/-- If every {lean}`q`-null set is $`|f - \mu| p`-null, where $`\mu = \int f \, dp` (for instance
when $`p \ll q`), the asymptotic variance of the self-normalized estimate is
$`\int^{-} w \|f - \mu\|_e^2 \, dp`, with $`w = dp/dq`. -/
theorem snisAsymptoticVariance_eq_lintegral_rnDeriv_mul (hf : AEMeasurable f p)
    (hfq : p.withDensity (‖f · - ∫ y, f y ∂p‖ₑ) ≪ q) :
    snisAsymptoticVariance p q f = ∫⁻ x, p.rnDeriv q x * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂p := by
  by_cases hd : p.HaveLebesgueDecomposition q
  swap
  · simp [snisAsymptoticVariance_def, rnDeriv_of_not_haveLebesgueDecomposition hd]
  set g : α → ℝ≥0∞ := fun x ↦ p.rnDeriv q x * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2
  have hfμ : AEMeasurable (‖f · - ∫ y, f y ∂p‖ₑ) p := (hf.sub_const _).eNorm
  have hg : AEMeasurable g p := (p.measurable_rnDeriv q).aemeasurable.mul (hfμ.pow_const 2)
  -- The integrand vanishes almost everywhere for the singular part of `p`, as `f - μ` does.
  have hgq : p.withDensity g ≪ q := by
    rw [withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero hg]
    filter_upwards [ae_singularPart_eq_zero hfμ hfq] with x hx
    simp_all [g]
  rw [snisAsymptoticVariance_def,
    ← lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous hg hgq]
  simp only [g, ← mul_assoc, sq]

/-- *Hesterberg's lower bound.* For a σ-finite target {lean}`p` and a proposal {lean}`q` that is a
probability measure (or the zero measure) such that every {lean}`q`-null set is $`|f - \mu| p`-null,
where $`\mu = \int f \, dp` (for instance when $`p \ll q`), the asymptotic variance of the
self-normalized estimate is at least $`\left(\int^{-} \|f - \mu\|_e \, dp\right)^2`. -/
theorem sq_lintegral_le_snisAsymptoticVariance [SigmaFinite p] [IsZeroOrProbabilityMeasure q]
    (hfq : p.withDensity (‖f · - ∫ y, f y ∂p‖ₑ) ≪ q) :
    (∫⁻ x, ‖f x - ∫ y, f y ∂p‖ₑ ∂p) ^ 2 ≤ snisAsymptoticVariance p q f := by
  rw [snisAsymptoticVariance_eq_lintegral_mul_isWeight_sq]
  exact sq_lintegral_le_lintegral_mul_isWeight_sq hfq

/-- *Bounded weights.* If the importance weight $`dp/dq` is at most {lean}`c` almost everywhere for
the proposal {lean}`q`, the asymptotic variance of the self-normalized estimate is at most {lean}`c`
times the variance {lean}`evariance f p` of {lean}`f` under the target. -/
theorem snisAsymptoticVariance_le_of_le (hf : AEMeasurable f p) {c : ℝ≥0∞}
    (hw : ∀ᵐ x ∂q, p.rnDeriv q x ≤ c) :
    snisAsymptoticVariance p q f ≤ c * evariance f p := by
  set h : α → ℝ≥0∞ := fun x ↦ ‖f x - ∫ y, f y ∂p‖ₑ ^ 2
  have hh : AEMeasurable h p := ((hf.sub_const _).eNorm).pow_const 2
  -- Write the integral against `q` as an integral against the absolutely continuous part
  -- `q.withDensity (dp/dq) ≤ p` of `p`, on which `dp/dq ≤ c` still holds almost everywhere.
  have hle := p.withDensity_rnDeriv_le q
  calc snisAsymptoticVariance p q f
      = ∫⁻ x, p.rnDeriv q x * h x ∂q.withDensity (p.rnDeriv q) := by
        have hg : AEMeasurable (fun x ↦ p.rnDeriv q x * h x) (q.withDensity (p.rnDeriv q)) :=
          ((p.measurable_rnDeriv q).aemeasurable.mul hh).mono_measure hle
        rw [lintegral_withDensity_eq_lintegral_mul₀' (p.measurable_rnDeriv q).aemeasurable hg,
          snisAsymptoticVariance_def]
        simp only [h, Pi.mul_apply, ← mul_assoc, sq]
    _ ≤ ∫⁻ x, c * h x ∂q.withDensity (p.rnDeriv q) := by
        refine lintegral_mono_ae ?_
        filter_upwards [withDensity_absolutelyContinuous q (p.rnDeriv q) |>.ae_le hw] with x hx
        gcongr
    _ ≤ ∫⁻ x, c * h x ∂p := lintegral_mono' hle le_rfl
    _ = c * evariance f p := by rw [lintegral_const_mul'' c hh, evariance]

/-- *Hesterberg's defensive mixture bound.* For σ-finite measures {lean}`p` and {lean}`q`, the
asymptotic variance of the self-normalized estimate from samples of the defensive mixture
$`a p + (1 - a) q` is at most {forward_lean}`evariance f p / a`, whatever the proposal {lean}`q`.
The mixture is meant for $`0 < a \le 1`; for $`a \le 0` the right side is $`\infty` unless
{lean}`evariance f p = 0`. -/
theorem snisAsymptoticVariance_defensive_le [SigmaFinite p] [SigmaFinite q]
    (hf : AEMeasurable f p) (a : ℝ) :
    snisAsymptoticVariance p (ENNReal.ofReal a • p + ENNReal.ofReal (1 - a) • q) f ≤
      evariance f p / ENNReal.ofReal a := by
  simp only [ENNReal.ofReal.eq_1, coe_nnreal_smul]
  have hw := rnDeriv_le_inv_of_smul_le
    (Measure.le_add_right le_rfl : a.toNNReal • p ≤ a.toNNReal • p + (1 - a).toNNReal • q)
  rw [ENNReal.div_eq_inv_mul]
  exact snisAsymptoticVariance_le_of_le hf hw

end TauCeti
