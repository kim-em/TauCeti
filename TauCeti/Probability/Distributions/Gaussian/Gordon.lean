/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Product
import TauCeti.Probability.Distributions.Gaussian.Interpolation
import TauCeti.Probability.StochasticOrder.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Gordon's inequality

Let $`S` and $`T` be positive semidefinite matrices indexed by pairs
$`(u, t) \in \kappa \times \iota`, thought of as the covariances of two centred Gaussian families
arranged in rows $`u`. Suppose that they have equal diagonals, that within each row the increments
of $`N(0, S)` are dominated by those of $`N(0, T)`,
$`S (u, t) (u, t) + S (u, s) (u, s) - 2 S (u, t) (u, s) \le` the same expression for $`T`, and that
across distinct rows the increments of $`N(0, T)` are dominated by those of $`N(0, S)`. Then for
every real $`\tau`, the $`N(0, S)`-probability that every row has a coordinate at least $`\tau`,
that is $`\min_u \max_t x (u, t) \ge \tau`, is at most the same $`N(0, T)`-probability.

For a single row this is Slepian's lemma,
{name (scope := "TauCeti.Probability.Distributions.Gaussian.Slepian")}`TauCeti.Probability.slepian`.

## Main statements

* {forward}`TauCeti.Probability.sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg`:
  for the smooth cutoff $`x \mapsto \prod_u \left(1 - \prod_t \psi(c(\tau - x(u, t)))\right)`, the
  sum $`\sum_p \sum_q (T_{pq} - S_{pq}) \, \partial_p \partial_q f` of the Gaussian interpolation
  formula is nonnegative under the hypotheses of Gordon's inequality.
* {forward}`TauCeti.Probability.gordon`: Gordon's inequality for tails.
* {forward}`TauCeti.Probability.gordon_integral`: Gordon's inequality for expectations,
  $`\int \min_u \max_t x(u, t) \, dN(0, S) \le \int \min_u \max_t x(u, t) \, dN(0, T)`.

## Implementation notes

Write {forward_lean}`ψ = Real.smoothTransition` and $`h s = \psi (c (\tau - s))` with $`c > 0`, a
smooth nonincreasing cutoff. The cutoff $`f(x) = \prod_u \left(1 - \prod_t h(x(u, t))\right)` is a
separated product over the rows $`u`, each factor depending on the row $`x (u, \cdot)` only, so its
second partial derivatives are given by
{name}`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase` and
{name}`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase`. For distinct
coordinates $`(u, t) \ne (u, s)` within a row, $`\partial\partial f \le 0`, since the mixed partial
derivatives of $`\prod_t h(x(u, t))` are nonnegative
({name}`TauCeti.fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg`); the diagonal terms
$`p = q` carry the factor $`T_{pp} - S_{pp} = 0` and cancel under equal variances. Across distinct
rows, $`\partial\partial f \ge 0`, as a product of two first partial derivatives of the sign of $`c`
({name}`TauCeti.fderiv_prod_smoothTransition_apply_single`). Under equal variances the hypotheses
say $`S - T \ge 0` between distinct coordinates of a row and $`S - T \le 0` across rows, so the
comparison principle
{name}`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg` applied with the
roles of $`S` and $`T` exchanged gives $`\int f \, dN(0, S) \le \int f \, dN(0, T)`. For
$`c = n + 1 \to \infty`, $`f` tends pointwise to the indicator of
$`\{x \mid \forall u, \exists t, \tau \le x(u, t)\}`, with $`|f| \le 1`, and dominated convergence
concludes ({name}`MeasureTheory.Measure.tendsto_integral_prod_one_sub_prod_smoothTransition`); the
second derivative of $`f` is bounded by
{name}`TauCeti.exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le`.

For the expectations, the tail inequality for all real $`\tau` says that
$`Z = \min_u \max_t x (u, t)` is stochastically larger under $`N(0, T)` than under $`N(0, S)`, which
orders its expectations
({name}`MeasureTheory.Integrable.integral_le_integral_of_forall_measureReal_le`); $`Z` is
integrable, as $`|Z x| \le \|x\|`.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, Exercise 7.2.14 (pp. 167–168), stated there for
  $`\tau \ge 0`; the proof does not use the sign of $`\tau`.
* Yehoram Gordon, _Some inequalities for Gaussian processes and applications_, Israel Journal of
  Mathematics 50 (1985), 265–289.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- *The Gordon sign condition for a product of smooth cutoffs.* If {lean}`S` and {lean}`T` have
equal diagonals, the increments of {lean}`S` within each row are dominated by those of {lean}`T`,
and the increments of {lean}`T` across distinct rows are dominated by those of {lean}`S`, then for
every real {lean}`c` the cutoff $`f(x) = \prod_u \left(1 - \prod_t \psi(c(\tau - x(u, t)))\right)`
satisfies $`\sum_p \sum_q (T_{pq} - S_{pq}) \, \partial_p \partial_q f(x) \ge 0` at every {lean}`x`.
-/
theorem sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg
    [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s))
    (c τ : ℝ) (x : EuclideanSpace ℝ (κ × ι)) :
    0 ≤ ∑ p, ∑ q, (T p q - S p q) * iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ (κ × ι) ↦
        ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ - x (u, t))))) x
        ![EuclideanSpace.single p 1, EuclideanSpace.single q 1] := by
  set Φ : (ι → ℝ) → ℝ := fun y ↦ 1 - ∏ k, Real.smoothTransition (c * (τ - y k))
  -- The coordinates of `x`, arranged in rows, so that the cutoff is a separated product of rows.
  let e : EuclideanSpace ℝ (κ × ι) ≃L[ℝ] (κ → ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ × ι ↦ ℝ).trans
      (LinearEquiv.curry ℝ ℝ κ ι).toContinuousLinearEquiv
  have hfe : (fun x : EuclideanSpace ℝ (κ × ι) ↦
      ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ - x (u, t))))) =
      (fun z : κ → ι → ℝ ↦ ∏ u, Φ (z u)) ∘ e := funext fun x ↦ by simp [e, Φ]
  have he (p : κ × ι) : e (EuclideanSpace.single p 1) = Pi.single p.1 (Pi.single p.2 1) := by
    ext v s
    by_cases hv : v = p.1 <;> by_cases hs : s = p.2 <;> simp [e, Prod.ext_iff, hv, hs]
  have hΦ : ContDiff ℝ 2 Φ := contDiff_const.sub (contDiff_prod fun t _ ↦
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun y : ι → ℝ ↦ c * (τ - y t)))
  have hΦ₀ (y : ι → ℝ) : 0 ≤ Φ y :=
    sub_nonneg.2 (Finset.prod_le_one₀ (fun _ _ ↦ Real.smoothTransition.nonneg _)
      fun _ _ ↦ Real.smoothTransition.le_one _)
  have hDΦ : fderiv ℝ Φ = fun y ↦
      -fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ - z k))) y :=
    funext fun y ↦ fderiv_const_sub _
  -- The first partial derivatives of a row factor are `c` times these nonnegative numbers.
  have hD₀ (y : ι → ℝ) (t : ι) : 0 ≤ deriv Real.smoothTransition (c * (τ - y t)) *
      ∏ k ∈ Finset.univ.erase t, Real.smoothTransition (c * (τ - y k)) :=
    mul_nonneg (Real.smoothTransition.deriv_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Real.smoothTransition.nonneg _)
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
  obtain ⟨u, t⟩ := p
  obtain ⟨v, s⟩ := q
  rw [iteratedFDeriv_two_apply, hfe]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply, he, he]
  rcases eq_or_ne u v with rfl | huv
  · -- Within a row: `S - T ≥ 0` and the mixed partial derivative of the row factor is `≤ 0`.
    rcases eq_or_ne t s with rfl | hts
    · simp [hdiag]
    rw [fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase
      (fun _ ↦ hΦ.contDiffAt), hDΦ, fderiv_fun_neg, neg_apply, neg_apply]
    exact mul_nonneg_of_nonpos_of_nonpos
      (by linarith [hrow u t s, hdiag (u, t), hdiag (u, s)])
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg c τ _ hts))
        (Finset.prod_nonneg fun _ _ ↦ hΦ₀ _))
  · -- Across rows: `S - T ≤ 0` and the mixed partial derivative is a product of two first
    -- partial derivatives of the sign of `c`.
    rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase
      (fun _ ↦ hΦ.contDiffAt) huv, hDΦ, neg_apply, neg_apply,
      fderiv_prod_smoothTransition_apply_single, fderiv_prod_smoothTransition_apply_single]
    refine mul_nonneg (by linarith [hcross u v huv t s, hdiag (u, t), hdiag (v, s)])
      (mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ hΦ₀ _))
    nlinarith [mul_nonneg (mul_nonneg (hD₀ (e x u) t) (hD₀ (e x v) s)) (sq_nonneg c)]

/-- *Gordon's inequality.* Let two centred Gaussian families indexed by $`\kappa \times \iota`,
arranged in rows $`u \in \kappa`, have equal variances; suppose that within each row the increments
of the first are dominated by those of the second, and across distinct rows the increments of the
second are dominated by those of the first. Then for every real {lean}`τ` the probability that every
row of the first family has a coordinate at least {lean}`τ` is at most the same probability for the
second (Vershynin, _High-Dimensional Probability_, Exercise 7.2.14; Gordon 1985). -/
theorem gordon [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s)) (τ : ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ u, ∃ t, τ ≤ x (u, t)} ≤
      (multivariateGaussian 0 T).real {x | ∀ u, ∃ t, τ ≤ x (u, t)} := by
  have hf (u : κ) (t : ι) : Measurable fun x : EuclideanSpace ℝ (κ × ι) ↦ x (u, t) := by
    fun_prop
  refine le_of_tendsto_of_tendsto'
    (Measure.tendsto_integral_prod_one_sub_prod_smoothTransition _ hf τ)
    (Measure.tendsto_integral_prod_one_sub_prod_smoothTransition _ hf τ) fun n ↦ ?_
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le
    (fun u t ↦ (EuclideanSpace.proj (u, t) : StrongDual ℝ (EuclideanSpace ℝ (κ × ι))))
    ((n : ℝ) + 1) τ 2
  exact integral_le_integral_multivariateGaussian_of_sum_nonneg hT hS
    (contDiff_prod fun u _ ↦ contDiff_const.sub
      (contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop)))
    ⟨C, fun x ↦ by simpa using hC 2 le_rfl x⟩
    (sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg hdiag hrow hcross
      _ τ)

/-- *Gordon's inequality for expectations.* Under the hypotheses of Gordon's inequality
{name}`TauCeti.Probability.gordon`, with both index types nonempty, the expected min–max
$`E \min_u \max_t X (u, t)` of the first family is at most that of the second (Vershynin,
_High-Dimensional Probability_, Exercise 7.2.14, (7.12)). -/
theorem gordon_integral [DecidableEq κ] [DecidableEq ι] [Nonempty κ] [Nonempty ι]
    {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s)) :
    ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 S ≤
      ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 T := by
  set Z : EuclideanSpace ℝ (κ × ι) → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
  have hZ : Continuous Z :=
    Continuous.finset_inf'_apply _ fun u _ ↦ Continuous.finset_sup'_apply _ fun t _ ↦ by fun_prop
  -- The min–max is integrable, since it is bounded by the norm.
  have hint (A : Matrix (κ × ι) (κ × ι) ℝ) : Integrable Z (multivariateGaussian 0 A) := by
    refine IsGaussian.integrable_id.norm.mono' hZ.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    obtain ⟨u₀⟩ := ‹Nonempty κ›
    obtain ⟨t₀⟩ := ‹Nonempty ι›
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨Finset.le_inf' _ _ fun u _ ↦ ?_, (Finset.inf'_le _ (Finset.mem_univ u₀)).trans
      (Finset.sup'_le _ _ fun t _ ↦ (le_abs_self _).trans (PiLp.norm_apply_le x (u₀, t)))⟩
    exact (neg_le.1 ((neg_le_abs _).trans (PiLp.norm_apply_le x (u, t₀)))).trans
      (Finset.le_sup' (fun t ↦ x (u, t)) (Finset.mem_univ t₀))
  refine (hint S).integral_le_integral_of_forall_measureReal_le (hint T) fun τ ↦ ?_
  -- The event of Gordon's inequality is `{τ ≤ Z}`.
  have hA : {x : EuclideanSpace ℝ (κ × ι) | τ ≤ Z x} = {x | ∀ u, ∃ t, τ ≤ x (u, t)} := by
    ext x
    simp [Z, Finset.le_inf'_iff, Finset.le_sup'_iff]
  rw [hA]
  exact gordon hS hT hdiag hrow hcross τ

end TauCeti.Probability
