/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Probability.Moments.Covariance.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection theorem for standardized statistics

Let $`S` be the $`L^2` projection of a statistic $`T` onto a closed linear space of statistics
containing the constants. Then the residual $`T - S` is orthogonal to $`S` and to $`1`, that is
$`E((T - S) S) = 0` and $`E(T - S) = 0`. For square-integrable $`T` and $`S` these two relations
give $`\operatorname{cov}(T, S) = \operatorname{Var} S` and the Pythagorean identity
$`\operatorname{Var} T = \operatorname{Var}(T - S) + \operatorname{Var} S`, and, when
$`\operatorname{Var} S \ne 0`, $`E((T - E T)/sd T - (S - E S)/sd S)^2 = 2 - 2 sd S / sd T`.

Consequently, if $`\operatorname{Var} T_n / \operatorname{Var} S_n \to 1` along a filter, then the
standardized statistics are asymptotically equivalent in $`L^2`:
$`(T_n - E T_n)/sd T_n - (S_n - E S_n)/sd S_n \to 0` in squared $`L^2` norm (van der Vaart, Theorem
11.2).

The identities need only a finite measure, with integrals in place of expectations and
$`\operatorname{Var}` ({name}`ProbabilityTheory.variance`), $`\operatorname{cov}`
({name}`ProbabilityTheory.covariance`) as in Mathlib; for a probability measure they are the
statements above.

## Main results

* {forward}`TauCeti.covariance_eq_variance_of_isProjection`:
  $`\operatorname{cov}(T, S) = \operatorname{Var} S`.
* {forward}`TauCeti.variance_eq_variance_sub_add_variance_of_isProjection`:
  $`\operatorname{Var} T = \operatorname{Var}(T - S) + \operatorname{Var} S`.
* {forward}`TauCeti.integral_sq_standardized_sub_of_isProjection`: the squared $`L^2` distance of
  the standardized statistics is $`2 - 2 \sqrt{\operatorname{Var} S / \operatorname{Var} T}` when
  $`\operatorname{Var} S \ne 0`.
* {forward}`TauCeti.tendsto_integral_sq_standardized_sub_of_isProjection`: the projection theorem.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, Theorem 11.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

section Projection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T S : Ω → ℝ}

/-- If the residual $`T - S` is orthogonal to {lean}`S` and to the constants, then the covariance of
{lean}`T` and {lean}`S` is the variance of {lean}`S`. -/
theorem covariance_eq_variance_of_isProjection (hT : MemLp T 2 μ) (hS : MemLp S 2 μ)
    (horth : ∫ ω, (T ω - S ω) * S ω ∂μ = 0) (hconst : ∫ ω, (T ω - S ω) ∂μ = 0) :
    cov[T, S; μ] = Var[S; μ] := by
  have h : cov[T - S, S; μ] = 0 := by
    rw [covariance_eq_integral_mul_add ((hT.sub hS).integrable one_le_two)
      (hS.integrable one_le_two) ((hT.sub hS).integrable_mul hS)]
    simp only [Pi.mul_apply, Pi.sub_apply, horth, hconst, zero_mul, mul_zero, add_zero]
  rw [covariance_sub_left hT hS hS, covariance_self hS.aemeasurable] at h
  linarith

/-- *Pythagoras for a projection.* If the residual $`T - S` is orthogonal to {lean}`S` and to the
constants, then $`\operatorname{Var} T = \operatorname{Var}(T - S) + \operatorname{Var} S`. -/
theorem variance_eq_variance_sub_add_variance_of_isProjection (hT : MemLp T 2 μ)
    (hS : MemLp S 2 μ) (horth : ∫ ω, (T ω - S ω) * S ω ∂μ = 0)
    (hconst : ∫ ω, (T ω - S ω) ∂μ = 0) :
    Var[T; μ] = Var[T - S; μ] + Var[S; μ] := by
  rw [variance_sub hT hS, covariance_eq_variance_of_isProjection hT hS horth hconst]
  ring

/-- *The standardized distance to a projection.* If the residual $`T - S` of a square-integrable
{lean}`T` is orthogonal to {lean}`S` and to the constants, and {lean}`S` has nonzero variance, then
$`E((T - E T)/\operatorname{sd} T - (S - E S)/\operatorname{sd} S)^2 = 2 - 2 \sqrt{\operatorname{Var} S / \operatorname{Var} T}`.
The variance of {lean}`S` is nonzero and {lean}`S` is almost everywhere strongly measurable, so
{lean}`S` is square-integrable. -/
theorem integral_sq_standardized_sub_of_isProjection (hT : MemLp T 2 μ)
    (hS : AEStronglyMeasurable S μ) (horth : ∫ ω, (T ω - S ω) * S ω ∂μ = 0)
    (hconst : ∫ ω, (T ω - S ω) ∂μ = 0) (hS0 : Var[S; μ] ≠ 0) :
    ∫ ω, ((T ω - ∫ ω', T ω' ∂μ) / Real.sqrt Var[T; μ] -
      (S ω - ∫ ω', S ω' ∂μ) / Real.sqrt Var[S; μ]) ^ 2 ∂μ =
      2 - 2 * Real.sqrt (Var[S; μ] / Var[T; μ]) := by
  have hS2 : MemLp S 2 μ := memLp_two_of_variance_ne_zero hS hS0
  have hcov := covariance_eq_variance_of_isProjection hT hS2 horth hconst
  have hle : Var[S; μ] ≤ Var[T; μ] := by
    rw [variance_eq_variance_sub_add_variance_of_isProjection hT hS2 horth hconst]
    linarith [variance_nonneg (T - S) μ]
  -- Write the variances as squares of the standard deviations `a` and `b`.
  have hb : 0 < Real.sqrt Var[S; μ] :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (variance_nonneg S μ) (Ne.symm hS0))
  have ha : 0 < Real.sqrt Var[T; μ] := hb.trans_le (Real.sqrt_le_sqrt hle)
  have hA := Real.sq_sqrt (variance_nonneg T μ)
  have hB := Real.sq_sqrt (variance_nonneg S μ)
  rw [Real.sqrt_div (variance_nonneg S μ)]
  generalize Real.sqrt Var[T; μ] = a at ha hA ⊢
  generalize Real.sqrt Var[S; μ] = b at hb hB ⊢
  -- The integrand is the squared centred value of `Z = T a⁻¹ - S b⁻¹`.
  have hT' := hT.mul_const a⁻¹
  have hS' := hS2.mul_const b⁻¹
  have hmean : ∫ ω, (T ω * a⁻¹ - S ω * b⁻¹) ∂μ = (∫ ω, T ω ∂μ) * a⁻¹ - (∫ ω, S ω ∂μ) * b⁻¹ := by
    rw [integral_sub (hT'.integrable one_le_two) (hS'.integrable one_le_two), integral_mul_const,
      integral_mul_const]
  have hvar := variance_eq_integral (μ := μ) (hT'.sub hS').aemeasurable
  rw [variance_sub hT' hS', covariance_mul_const_left, covariance_mul_const_right, hcov,
    variance_mul_const, variance_mul_const] at hvar
  simp only [Pi.sub_apply] at hvar
  rw [hmean] at hvar
  calc ∫ ω, ((T ω - ∫ ω', T ω' ∂μ) / a - (S ω - ∫ ω', S ω' ∂μ) / b) ^ 2 ∂μ
      = ∫ ω, (T ω * a⁻¹ - S ω * b⁻¹ - ((∫ ω', T ω' ∂μ) * a⁻¹ - (∫ ω', S ω' ∂μ) * b⁻¹)) ^ 2 ∂μ := by
        congr with ω
        ring
    _ = 2 - 2 * (b / a) := by
        rw [← hvar, ← hA, ← hB]
        field_simp
        ring

end Projection

/-- *The projection theorem* (van der Vaart, Theorem 11.2). Let $`S_n` be the projection of $`T_n`
onto a closed subspace of $`L^2` containing the constants, so that $`T_n - S_n` is orthogonal to
$`S_n` and to $`1`. If $`\operatorname{Var} T_n / \operatorname{Var} S_n \to 1`, then the
standardized statistics are asymptotically equivalent:
$`E((T_n - E T_n)/sd T_n - (S_n - E S_n)/sd S_n)^2 \to 0`. The measurability and orthogonality
hypotheses are needed only eventually along the filter, and only almost everywhere strong
measurability of $`T_n` and $`S_n` is assumed: since the variance ratio tends to $`1`, both
variances are eventually nonzero, so both statistics are eventually square-integrable. -/
theorem tendsto_integral_sq_standardized_sub_of_isProjection {κ : Type*} {l : Filter κ}
    {Ωn : κ → Type*} [∀ n, MeasurableSpace (Ωn n)] (μ : ∀ n, Measure (Ωn n))
    [∀ n, IsFiniteMeasure (μ n)] (T S : ∀ n, Ωn n → ℝ)
    (hT : ∀ᶠ n in l, AEStronglyMeasurable (T n) (μ n))
    (hS : ∀ᶠ n in l, AEStronglyMeasurable (S n) (μ n))
    (horth : ∀ᶠ n in l, ∫ ω, (T n ω - S n ω) * S n ω ∂(μ n) = 0)
    (hconst : ∀ᶠ n in l, ∫ ω, (T n ω - S n ω) ∂(μ n) = 0)
    (hvar : Tendsto (fun n ↦ Var[T n; μ n] / Var[S n; μ n]) l (𝓝 1)) :
    Tendsto (fun n ↦ ∫ ω, ((T n ω - ∫ ω', T n ω' ∂(μ n)) / Real.sqrt Var[T n; μ n] -
      (S n ω - ∫ ω', S n ω' ∂(μ n)) / Real.sqrt Var[S n; μ n]) ^ 2 ∂(μ n)) l (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ 2 - 2 * Real.sqrt (Var[S n; μ n] / Var[T n; μ n])) l (𝓝 0) := by
    have h := ((hvar.inv₀ one_ne_zero).sqrt.const_mul 2).const_sub 2
    simpa [inv_div] using h
  refine hlim.congr' ?_
  filter_upwards [hvar.eventually_ne one_ne_zero, hT, hS, horth, hconst] with n hn hTn hSn hon hcn
  have hT0 : Var[T n; μ n] ≠ 0 := fun h ↦ hn (by simp [h])
  have hS0 : Var[S n; μ n] ≠ 0 := fun h ↦ hn (by simp [h])
  exact (integral_sq_standardized_sub_of_isProjection (memLp_two_of_variance_ne_zero hTn hT0)
    hSn hon hcn hS0).symm

end TauCeti
