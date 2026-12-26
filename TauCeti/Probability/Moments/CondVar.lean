/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CondVar

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The conditional law of total variance

For σ-algebras $`m_1 \le m_2 \le m_0` and a square-integrable real random variable $`X`, the
conditional variance of $`X` given the coarser information $`m_1` splits into the expected residual
variance given the finer information $`m_2` and the variance of the finer conditional mean:

$`\operatorname{Var}[X \mid m_1] = E[\operatorname{Var}[X \mid m_2] \mid m_1] + \operatorname{Var}[E[X \mid m_2] \mid m_1]`
almost everywhere.

Square integrability of $`X` is assumed throughout, but no finiteness of the measure. Two junk cases
of Mathlib's conditional expectation then occur, and the identity holds in both. If the trim of the
measure to the coarser σ-algebra is not σ-finite, every conditional expectation given it is $`0`, so
all three terms vanish. If $`X` is square integrable but not integrable (on an infinite measure),
the conditional mean $`E[X | m]` is $`0`, while the conditional second moment $`E[X^2 | m]` of the
integrable $`X^2` need not vanish. On a probability space, the specialization $`m_1 = \bot`
corresponds to Mathlib's scalar law of total variance
{name (full := ProbabilityTheory.integral_condVar_add_variance_condExp)}`integral_condVar_add_variance_condExp`.

## Main statements

* {forward}`ProbabilityTheory.condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq`: the conditional
  variance is the conditional expectation of $`(X - Y)^2` whenever $`Y` is a.e. the conditional
  mean.
* {forward}`ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp'`:
  $`\operatorname{Var}[X \mid m] = E[X^2 \mid m] - E[X \mid m]^2` almost everywhere, for a
  square-integrable $`X` and an arbitrary measure.
* {forward}`ProbabilityTheory.condVar_ae_eq_condExp_condVar_add_condVar_condExp`: the conditional
  law of total variance for nested σ-algebras and a square-integrable $`X`.
* {forward}`ProbabilityTheory.variance_condExp_le`: on a probability space, conditioning does not
  increase variance.

## References

* R. J. A. Little and D. B. Rubin, _Statistical Analysis with Missing Data_, 3rd ed., Wiley, 2019,
  equations (10.9)–(10.10), p. 233 (the specialization to observed and complete data).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {X : Ω → ℝ}

/-- If the conditional mean of {lean}`X` is almost everywhere equal to {lean}`Y`, then the
conditional variance of {lean}`X` is the conditional expectation of the squared deviation
$`(X - Y)^2`, almost everywhere. -/
theorem condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq {Y : Ω → ℝ} (h : μ[X | m] =ᵐ[μ] Y) :
    Var[X; μ | m] =ᵐ[μ] μ[(X - Y) ^ 2 | m] := by
  -- `condVar` is by definition `μ[(X - μ[X | m]) ^ 2 | m]`.
  rw [condVar]
  exact condExp_congr_ae (h.mono fun ω hω ↦ by simp only [Pi.pow_apply, Pi.sub_apply, hω])

/-- The conditional variance of a square-integrable {lean}`X` is the conditional second moment minus
the square of the conditional mean, {lean}`μ`-almost everywhere, for an arbitrary measure {lean}`μ`.
This is Mathlib's {name}`condVar_ae_eq_condExp_sq_sub_sq_condExp` without its finiteness assumption
on {lean}`μ`. -/
theorem condVar_ae_eq_condExp_sq_sub_sq_condExp' (hm : m ≤ m₀) (hX : MemLp X 2 μ) :
    Var[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 := by
  by_cases hσ : SigmaFinite (μ.trim hm); swap
  · simp [condVar_of_not_sigmaFinite hσ, condExp_of_not_sigmaFinite hm hσ]
  by_cases hXi : Integrable X μ; swap
  -- Then `μ[X | m] = 0`, so both sides are `μ[X ^ 2 | m]`.
  · filter_upwards [condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq (m := m)
      (Y := 0) (condExp_of_not_integrable hXi).eventuallyEq] with ω hω
    simp [hω, condExp_of_not_integrable hXi]
  -- On each finite-measure spanning set of `μ.trim hm`, apply Mathlib's finite-measure identity.
  have hsq : Integrable ((X - μ[X | m]) ^ 2) μ := (hX.sub (hX.condExp one_le_two)).integrable_sq
  refine (isCountablySpanning_spanningSets (μ.trim hm)).null_of_forall_restrict_null ?_ ?_ <;>
    rintro - ⟨n, rfl⟩
  · exact hm _ (measurableSet_spanningSets (μ.trim hm) n)
  have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) := inferInstance
  set s := spanningSets (μ.trim hm) n
  have hs : MeasurableSet[m] s := measurableSet_spanningSets _ n
  have hmean := condExp_restrict_ae_eq_restrict hm hs hXi
  have hvar : Var[X; μ.restrict s | m] =ᵐ[μ.restrict s] Var[X; μ | m] :=
    (condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq hmean).trans
      (condExp_restrict_ae_eq_restrict hm hs hsq)
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hm (hX.restrict s), hmean, hvar,
    condExp_restrict_ae_eq_restrict (f := X ^ 2) hm hs hX.integrable_sq] with ω h₁ h₂ h₃ h₄
  rw [Pi.sub_apply, Pi.pow_apply] at h₁ ⊢
  rw [← h₃, h₁, h₂, h₄]

/-- *Conditional law of total variance*: for nested σ-algebras $`m_1 \le m_2 \le m_0` and a
square-integrable {lean}`X`, {lean}`μ`-almost everywhere, the conditional variance given {lean}`m₁`
is the conditional expectation given {lean}`m₁` of the conditional variance given {lean}`m₂`, plus
the conditional variance given {lean}`m₁` of the conditional expectation given {lean}`m₂`. The
measure {lean}`μ` is arbitrary.

With {lean}`m₂` the complete-data and {lean}`m₁` the observed-data σ-algebra of a missing-data
model, this is the variance decomposition of Little and Rubin, _Statistical Analysis with Missing
Data_, 3rd ed., equations (10.9)–(10.10), p. 233. -/
theorem condVar_ae_eq_condExp_condVar_add_condVar_condExp
    (h₁₂ : m₁ ≤ m₂) (h₂₀ : m₂ ≤ m₀) (hX : MemLp X 2 μ) :
    Var[X; μ | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁] := by
  have h₁₀ := h₁₂.trans h₂₀
  by_cases hσ : SigmaFinite (μ.trim h₁₀); swap
  · simp [condVar_of_not_sigmaFinite hσ, condExp_of_not_sigmaFinite h₁₀ hσ]
  have : SigmaFinite (μ.trim h₂₀) := sigmaFiniteTrim_mono h₂₀ h₁₂
  have hY : MemLp μ[X | m₂] 2 μ := hX.condExp one_le_two
  have hYsq : Integrable (μ[X | m₂] ^ 2) μ := hY.integrable_sq
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp' h₁₀ hX,
    condVar_ae_eq_condExp_sq_sub_sq_condExp' h₁₀ hY,
    condExp_congr_ae (m := m₁) (condVar_ae_eq_condExp_sq_sub_sq_condExp' h₂₀ hX),
    condExp_sub (m := m₁) (integrable_condExp (f := X ^ 2)) hYsq,
    condExp_condExp_of_le (f := X ^ 2) h₁₂ h₂₀, condExp_condExp_of_le (f := X) h₁₂ h₂₀]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- Conditioning does not increase variance: on a probability space, the variance of the
conditional expectation of a square-integrable {lean}`X` is at most the variance of {lean}`X`. -/
theorem variance_condExp_le [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    Var[μ[X | m]; μ] ≤ Var[X; μ] := by
  by_cases hm : m ≤ m₀; swap
  · simp [condExp_of_not_le hm, variance_nonneg]
  have htotal := integral_condVar_add_variance_condExp hm hX
  have hcondVar : 0 ≤ μ[Var[X; μ | m]] :=
    integral_nonneg_of_ae (condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _))
  linarith

end ProbabilityTheory
