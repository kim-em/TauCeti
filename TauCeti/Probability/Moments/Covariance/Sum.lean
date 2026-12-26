/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import scripts.DocRoles

set_option doc.verso true

/-!
# The variance of a sum with few correlated pairs

For square-integrable $`X` and $`Y` under a finite measure,
$`|\operatorname{cov}[X, Y]| \le (\operatorname{Var} X + \operatorname{Var} Y) / 2`, since both
$`\operatorname{Var}(X + Y)` and $`\operatorname{Var}(X - Y)` are nonnegative.

Consequently, if a finite family $`(Y k)_{k \in s}` is such that $`Y(k)` is uncorrelated with every
$`Y(l)` with $`l \notin t k`, then
$`\operatorname{Var}(\sum_k Y_k) \le \sum_k |t(k)| \operatorname{Var} Y_k`: expanding the variance
into covariances, each pair $`(k, l)` with nonzero covariance has $`l \in t k` and $`k \in t l`, and
its covariance is charged half to $`Y(k)` and half to $`Y(l)`. This is the variance bound behind
normal approximation under local dependence, where $`t(k)` is a neighbourhood of $`k` outside of
which the variables are independent of $`Y(k)`.

## Main results

* {forward}`TauCeti.abs_covariance_le_add_variance`:
  $`|\operatorname{cov}[X, Y]| \le (\operatorname{Var} X + \operatorname{Var} Y) / 2`;
* {forward}`TauCeti.variance_sum_le_sum_card_mul_variance`: the bound
  $`\operatorname{Var}(\sum_k Y_k) \le \sum_k |t(k)| \operatorname{Var} Y_k`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The covariance of two square-integrable random variables is at most the mean of their
variances in absolute value. -/
theorem abs_covariance_le_add_variance [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : |cov[X, Y; μ]| ≤ (Var[X; μ] + Var[Y; μ]) / 2 := by
  have hadd := variance_add hX hY
  have hsub := variance_sub hX hY
  have h₁ := variance_nonneg (X + Y) μ
  have h₂ := variance_nonneg (X - Y) μ
  rw [abs_le]
  constructor <;> linarith

/-- *The variance of a sum with few correlated pairs.* If $`Y(k)` is uncorrelated with $`Y(l)`
whenever $`k, l \in s` and $`l \notin t k`, then
$`\operatorname{Var}(\sum_{k \in s} Y(k)) \le \sum_{k \in s} |t(k)| \operatorname{Var}(Y(k))`. -/
theorem variance_sum_le_sum_card_mul_variance [IsFiniteMeasure μ] {κ : Type*} {s : Finset κ}
    {Y : κ → Ω → ℝ} (hY : ∀ k ∈ s, MemLp (Y k) 2 μ) (t : κ → Finset κ)
    (ht : ∀ k ∈ s, ∀ l ∈ s, l ∉ t k → cov[Y k, Y l; μ] = 0) :
    Var[fun ω ↦ ∑ k ∈ s, Y k ω; μ] ≤ ∑ k ∈ s, ((t k).card : ℝ) * Var[Y k; μ] := by
  classical
  -- each covariance is charged half to each of its two variables
  have hterm : ∀ k ∈ s, ∀ l ∈ s, cov[Y k, Y l; μ] ≤
      (if l ∈ t k then Var[Y k; μ] / 2 else 0) + (if k ∈ t l then Var[Y l; μ] / 2 else 0) := by
    intro k hk l hl
    by_cases hlk : l ∈ t k
    · by_cases hkl : k ∈ t l
      · simp only [hlk, hkl, ite_true]
        linarith [le_abs_self cov[Y k, Y l; μ], abs_covariance_le_add_variance (hY k hk) (hY l hl)]
      · rw [covariance_comm, ht l hl k hk hkl]
        positivity
    · rw [ht k hk l hl hlk]
      positivity
  have hhalf : ∀ k ∈ s, ∑ l ∈ s, (if l ∈ t k then Var[Y k; μ] / 2 else 0) ≤
      (t k).card * Var[Y k; μ] / 2 := by
    intro k _
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    gcongr
    exact Finset.inter_subset_right
  calc Var[fun ω ↦ ∑ k ∈ s, Y k ω; μ] = ∑ k ∈ s, ∑ l ∈ s, cov[Y k, Y l; μ] :=
        variance_fun_sum' hY
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, ((if l ∈ t k then Var[Y k; μ] / 2 else 0) +
          (if k ∈ t l then Var[Y l; μ] / 2 else 0)) :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm k hk l hl
    _ = ∑ k ∈ s, ∑ l ∈ s, (if l ∈ t k then Var[Y k; μ] / 2 else 0) +
          ∑ l ∈ s, ∑ k ∈ s, (if k ∈ t l then Var[Y l; μ] / 2 else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ k ∈ s, ((t k).card * Var[Y k; μ] / 2) + ∑ l ∈ s, ((t l).card * Var[Y l; μ] / 2) :=
        add_le_add (Finset.sum_le_sum hhalf) (Finset.sum_le_sum hhalf)
    _ = ∑ k ∈ s, ((t k).card : ℝ) * Var[Y k; μ] := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TauCeti
