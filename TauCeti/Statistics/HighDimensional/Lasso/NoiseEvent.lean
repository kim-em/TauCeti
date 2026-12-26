/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Probability.Moments.SubGaussian.Vector
public import TauCeti.Statistics.HighDimensional.Lasso.Rates
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import scripts.DocRoles

set_option doc.verso true

/-!
# The probability of the lasso noise event

For a design $`X \in \operatorname{Matrix}(\operatorname{Fin}(n), \iota, \mathbb{R})` with $`p`
columns and a random noise vector $`\varepsilon`, the lasso noise event
{name}`TauCeti.LassoNoiseEvent` X ε λ (written
$`\operatorname{LassoNoiseEvent}(X, \varepsilon, \lambda)`) says that
$`2 |\langle X_j, \varepsilon \rangle| / n \le \lambda` for every column $`X_j`; on it the lasso
rates of {module}`TauCeti.Statistics.HighDimensional.Lasso.Rates` hold. This file bounds its
probability: if the coordinates $`\varepsilon_i` are independent with sub-Gaussian variance proxy
$`\sigma^2` and every column satisfies $`\|X_j\|^2 / n \le b`, then at

$`\lambda = 2\sigma \sqrt{2b (\log p + t) / n}`

the noise event has probability at least $`1 - 2 e^{-t}`. Each $`\langle X_j, \varepsilon \rangle`
has variance proxy $`\sum_i X_{ij}^2 \sigma^2 \le n b \sigma^2`, and the maximal inequality
{name}`TauCeti.measure_max_abs_gt_le` (a union bound over the $`p` columns) concludes. Gaussian
noise $`\varepsilon \sim N(0, \sigma^2 I_n)` is the case of independent $`N(0, \sigma^2)`
coordinates, which have proxy $`\sigma^2`. Column normalization is $`b = 1`.

## Main results

* {forward}`TauCeti.measure_lassoNoiseEvent_ge_of_isSubgaussianVector`: the noise event for a
  sub-Gaussian noise vector.
* {forward}`TauCeti.measure_lassoNoiseEvent_ge`: the noise event for noise with independent
  sub-Gaussian coordinates.
* {forward}`TauCeti.measure_lassoNoiseEvent_ge_of_hasLaw_gaussianReal`: the noise event for Gaussian
  noise.

## References

* M. J. Wainwright, _High-Dimensional Statistics: A Non-Asymptotic Viewpoint_, Cambridge
  University Press, 2019, Example 7.14, p. 211 (with $`b = C^2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal RealInnerProductSpace Matrix

namespace TauCeti

variable {n : ℕ} {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- *The noise event for a sub-Gaussian noise vector*: if the noise {lean}`ε` is a sub-Gaussian
vector with variance proxy $`\sigma^2` (every $`\langle u, \varepsilon \rangle` has proxy
$`\sigma^2 \|u\|^2`), every column of the design satisfies $`\|X_j\|^2 / n \le b`, and
$`\lambda = 2\sigma \sqrt{2b (\log p + t) / n}` with $`p` the number of columns, then the noise
event $`\forall j,\ 2 |\langle X_j, \varepsilon \rangle| / n \le \lambda` has probability at least
$`1 - 2 e^{-t}`. The bound is trivial for $`\log p + t < 0`, so {lean}`t` is any real number; with
$`n = 0` or no columns the event is sure. -/
theorem measure_lassoNoiseEvent_ge_of_isSubgaussianVector [IsProbabilityMeasure μ]
    {X : Matrix (Fin n) ι ℝ} {b : ℝ} (hX : ∀ j, ‖X.designCol j‖ ^ 2 / n ≤ b)
    {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0} (hε : IsSubgaussianVector ε (σ ^ 2) μ) (t : ℝ) :
    1 - 2 * Real.exp (-t) ≤ μ.real {ω | LassoNoiseEvent X (ε ω)
      (2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n))} := by
  set lam := 2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n)
  set E := {ω | LassoNoiseEvent X (ε ω) lam}
  -- `1 = μ(E ∪ Eᶜ) ≤ μ E + μ Eᶜ`, so it suffices to bound the complement
  have hcompl : 1 - μ.real Eᶜ ≤ μ.real E := by
    have h := measureReal_union_le (μ := μ) E Eᶜ
    rw [Set.union_compl_self, probReal_univ] at h
    linarith
  refine le_trans ?_ hcompl
  -- with no columns or no observations the event is sure
  by_cases hι : IsEmpty ι ∨ n = 0
  · have hE : Eᶜ = ∅ := by
      rcases hι with hι | rfl <;> ext ω <;> simp [E, lassoNoiseEvent_def, lam]
    rw [hE, measureReal_empty]
    linarith [Real.exp_pos (-t)]
  obtain ⟨hι, hn⟩ : Nonempty ι ∧ 0 < n := by
    simpa [not_or, not_isEmpty_iff, Nat.pos_iff_ne_zero] using hι
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ b := le_trans (by positivity) (hX (Classical.arbitrary ι))
  set c : ℝ≥0 := σ ^ 2 * (n * b).toNNReal
  have hc : (c : ℝ) = σ ^ 2 * (n * b) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_pow]
  -- each `(Xᵀε)ⱼ = ⟪X_j, ε⟫` has variance proxy `σ² ‖X_j‖² ≤ σ² n b`
  have hZ : ∀ j ∈ (univ : Finset ι),
      HasSubgaussianMGF (fun ω ↦ Matrix.toEuclideanLin Xᵀ (ε ω) j) c μ := by
    intro j _
    refine ((hε.hasSubgaussianMGF_inner (X.designCol j)).congr
      (Filter.Eventually.of_forall fun ω ↦ Matrix.inner_designCol X j (ε ω))).mono ?_
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, coe_nnNorm]
    have hj := hX j
    rw [div_le_iff₀ hn'] at hj
    gcongr
    linarith
  have hmax := measure_max_abs_gt_le univ_nonempty hZ t
  rw [card_univ] at hmax
  refine sub_le_sub_left ((measureReal_mono fun ω hω ↦ ?_).trans hmax) 1
  simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, lassoNoiseEvent_def, not_forall,
    not_le] at hω
  obtain ⟨j, hj⟩ := hω
  rw [Set.mem_ofPred_eq, Finset.lt_sup'_iff]
  refine ⟨j, mem_univ _, ?_⟩
  -- the threshold `√(2 c (log p + t))` is `n λ / 2`
  rw [show 2 * (c : ℝ) * (Real.log (Fintype.card ι) + t) =
      (σ * n) ^ 2 * (2 * b * (Real.log (Fintype.card ι) + t) / n) by rw [hc]; field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [lt_div_iff₀ hn'] at hj
  linarith

/-- *The noise event for sub-Gaussian noise*: if the coordinates $`\varepsilon_i` of the noise are
independent with variance proxy $`\sigma^2`, every column of the design satisfies
$`\|X_j\|^2 / n \le b`, and $`\lambda = 2\sigma \sqrt{2b (\log p + t) / n}` with $`p` the number of
columns, then the noise event $`\forall j,\ 2 |\langle X_j, \varepsilon \rangle| / n \le \lambda`
has probability at least $`1 - 2 e^{-t}`, for every real {lean}`t`. -/
theorem measure_lassoNoiseEvent_ge {X : Matrix (Fin n) ι ℝ} {b : ℝ}
    (hX : ∀ j, ‖X.designCol j‖ ^ 2 / n ≤ b) {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hind : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ ε ω i) (σ ^ 2) μ) (t : ℝ) :
    1 - 2 * Real.exp (-t) ≤ μ.real {ω | LassoNoiseEvent X (ε ω)
      (2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n))} :=
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  measure_lassoNoiseEvent_ge_of_isSubgaussianVector hX (hind.isSubgaussianVector hsub) t

/-- *The noise event for Gaussian noise*: if the coordinates of the noise are independent
$`N(0, \sigma^2)` variables (that is, $`\varepsilon \sim N(0, \sigma^2 I_n)`), every column of the
design satisfies $`\|X_j\|^2 / n \le b`, and $`\lambda = 2\sigma \sqrt{2b (\log p + t) / n}`, then
the noise event has probability at least $`1 - 2 e^{-t}`. -/
theorem measure_lassoNoiseEvent_ge_of_hasLaw_gaussianReal {X : Matrix (Fin n) ι ℝ} {b : ℝ}
    (hX : ∀ j, ‖X.designCol j‖ ^ 2 / n ≤ b) {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hind : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (σ ^ 2)) μ) (t : ℝ) :
    1 - 2 * Real.exp (-t) ≤ μ.real {ω | LassoNoiseEvent X (ε ω)
      (2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n))} :=
  measure_lassoNoiseEvent_ge hX hind (fun i ↦ (hlaw i).hasSubgaussianMGF) t

end TauCeti
