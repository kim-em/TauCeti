/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecificLimits.RegularizedInverse
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import scripts.DocRoles

set_option doc.verso true

/-!
# The James–Stein estimator

For $`X \sim N(\theta, I)` on $`\mathbb{R}^p` with $`p \ge 3`, the James–Stein estimator
$`\delta(X) = \left(1 - \frac{p - 2}{\|X\|^2}\right) X` has squared-error risk

$`E\|\delta(X) - \theta\|^2 = p - (p - 2)^2 E\|X\|^{-2}`,

which is strictly less than the risk $`p` of $`X` itself, at every $`\theta`. So $`X` is
inadmissible for the mean of a Gaussian vector in dimension at least $`3`.

The proof applies Stein's identity ({name}`TauCeti.Probability.gaussian_integration_by_parts`) to
the bounded fields $`x \mapsto (\|x\|^2 + \varepsilon)^{-1} x`, which gives the risk of
$`x - c (\|x\|^2 + \varepsilon)^{-1} x` for every $`\varepsilon > 0`, and lets $`\varepsilon \to 0`
by dominated convergence. The dominating function is integrable because $`\|x\|^{-2}` is
({name}`TauCeti.Probability.integrable_inv_norm_sq_multivariateGaussian`).

## Main results

* {forward}`TauCeti.james_stein_risk_eq_and_lt`: the risk of the James–Stein estimator, and its
  strict domination of $`X`.

## References

* M. J. Schervish, _Theory of Statistics_, Springer, 1995, Theorem 3.50, p. 163, and (3.54),
  pp. 164–165.
* W. James and C. Stein, _Estimation with quadratic loss_, Proc. Fourth Berkeley Symp. Math.
  Statist. Probab. 1 (1961), 361–379.

The proofs are adapted from the lean-CKSD project ({url}`https://github.com/bjbraams/lean-CKSD`),
file
[CKSD/Inference/Gaussian.lean](https://github.com/bjbraams/lean-CKSD/blob/HEAD/CKSD/Inference/Gaussian.lean).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology

namespace TauCeti

variable {p : ℕ}

/-- The regularized shrinkage field $`y \mapsto (\|y\|^2 + \varepsilon)^{-1} y`, $`\varepsilon > 0`,
is differentiable, and its diagonal partial derivatives are
$`\partial_i g_i(x) = (\|x\|^2 + \varepsilon)^{-1} - \frac{2 x_i^2}{(\|x\|^2 + \varepsilon)^2}`. -/
private theorem differentiable_and_fderiv_inv_norm_sq_add_smul {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin p) ↦ (‖y‖ ^ 2 + ε)⁻¹ • y) ∧
      ∀ (i : Fin p) (x : EuclideanSpace ℝ (Fin p)),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin p) ↦ (‖y‖ ^ 2 + ε)⁻¹ • y) x
          (EuclideanSpace.single i 1) i =
          (‖x‖ ^ 2 + ε)⁻¹ - 2 * x i ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 := by
  have hgd (x : EuclideanSpace ℝ (Fin p)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ (‖y‖ ^ 2 + ε)⁻¹ • y)
        ((‖x‖ ^ 2 + ε)⁻¹ • ContinuousLinearMap.id ℝ _ + ((-((‖x‖ ^ 2 + ε) ^ 2)⁻¹) •
          (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _))).smulRight x) x :=
    ((hasDerivAt_inv (by positivity)).comp_hasFDerivAt x
      (((hasFDerivAt_id x).norm_sq).add_const ε)).smul (hasFDerivAt_id x)
  refine ⟨fun x ↦ (hgd x).differentiableAt, fun i x ↦ ?_⟩
  rw [(hgd x).fderiv]
  simp only [ContinuousLinearMap.comp_id, neg_smul, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    coe_innerSL_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, mul_one,
    PiLp.neg_apply]
  ring

/-- The diagonal partial derivatives of the regularized shrinkage field are bounded by
$`3 / \varepsilon`. -/
private theorem abs_inv_norm_sq_add_sub_le {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin p))
    (i : Fin p) : |(‖x‖ ^ 2 + ε)⁻¹ - 2 * x i ^ 2 / (‖x‖ ^ 2 + ε) ^ 2| ≤ 3 / ε := by
  have h1 : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
  have ha : (‖x‖ ^ 2 + ε)⁻¹ ≤ 1 / ε := by
    rw [one_div]
    exact inv_anti₀ hε (by nlinarith [sq_nonneg ‖x‖])
  have hb : 2 * x i ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 ≤ 2 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε]
    nlinarith [sq_nonneg (x i), sq_nonneg ‖x‖]
  have hb0 : 0 ≤ 2 * x i ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 := by positivity
  have ha0 : 0 ≤ (‖x‖ ^ 2 + ε)⁻¹ := by positivity
  have h3 : 3 / ε = 1 / ε + 2 / ε := by ring
  rw [abs_le, h3]
  constructor <;> linarith

/-- The regularized shrinkage field $`y \mapsto (\|y\|^2 + \varepsilon)^{-1} y`, $`\varepsilon > 0`,
is in $`L^2` of $`N(\theta, I)`. -/
private theorem memLp_inv_norm_sq_add_smul (θ : EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun y : EuclideanSpace ℝ (Fin p) ↦ (‖y‖ ^ 2 + ε)⁻¹ • y) 2
      (multivariateGaussian θ 1) := by
  refine MemLp.of_le ((IsGaussian.memLp_two_id (μ := multivariateGaussian θ 1)).const_smul ε⁻¹)
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < ‖x‖ ^ 2 + ε := by positivity
  simp only [norm_smul, Pi.smul_apply, id, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
    abs_of_pos (inv_pos.2 hε)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (by linarith [sq_nonneg ‖x‖])) (norm_nonneg _)

/-- The squared norm of the regularized shrinkage field:
$`\|(\|x\|^2 + e)^{-1} x\|^2 = \frac{\|x\|^2}{(\|x\|^2 + e)^2}`. -/
private theorem norm_inv_norm_sq_add_smul_sq (x : EuclideanSpace ℝ (Fin p)) (e : ℝ) :
    ‖(‖x‖ ^ 2 + e)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / (‖x‖ ^ 2 + e) ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_mul_inv, mul_comm]

/-- Stein's identity for the regularized shrinkage field $`g(x) = (\|x\|^2 + \varepsilon)^{-1} x`
under $`N(\theta, I)`:
$`E\langle X - \theta, g(X)\rangle = E\left[p (\|X\|^2 + \varepsilon)^{-1} - \frac{2 \|X\|^2}{(\|X\|^2 + \varepsilon)^2}\right]`.
-/
private theorem integral_inner_sub_inv_norm_sq_add_smul (θ : EuclideanSpace ℝ (Fin p)) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x, inner ℝ (x - θ) ((‖x‖ ^ 2 + ε)⁻¹ • x) ∂multivariateGaussian θ 1 =
      ∫ x, ((p : ℝ) * (‖x‖ ^ 2 + ε)⁻¹ - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2)
        ∂multivariateGaussian θ 1 := by
  set P := multivariateGaussian θ (1 : Matrix (Fin p) (Fin p) ℝ)
  have hP : multivariateGaussian θ ((1 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) = P := by
    rw [one_smul]
  set g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ (‖y‖ ^ 2 + ε)⁻¹ • y
  obtain ⟨hgd, hfd⟩ := differentiable_and_fderiv_inv_norm_sq_add_smul (p := p) hε
  have hgL2 : MemLp g 2 P := memLp_inv_norm_sq_add_smul θ hε
  have hdint (i : Fin p) : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      (‖x‖ ^ 2 + ε)⁻¹ - 2 * x i ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) P := by
    refine Integrable.of_bound (by fun_prop) (3 / ε) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_inv_norm_sq_add_sub_le hε x i
  have hstein (i : Fin p) := gaussian_integration_by_parts zero_le_one hgd (hP ▸ hgL2) i
    (by simp_rw [hP, hfd]; exact hdint i)
  simp only [one_mul, hfd, hP] at hstein
  have hrhs (x : EuclideanSpace ℝ (Fin p)) :
      (p : ℝ) * (‖x‖ ^ 2 + ε)⁻¹ - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 =
        ∑ i, ((‖x‖ ^ 2 + ε)⁻¹ - 2 * x i ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
    simp
  have hlhs (x : EuclideanSpace ℝ (Fin p)) :
      inner ℝ (x - θ) ((‖x‖ ^ 2 + ε)⁻¹ • x) = ∑ i, (x i - θ i) * g x i := by
    simp [g, PiLp.inner_apply, mul_comm]
  simp_rw [hlhs, hrhs]
  rw [integral_finsetSum (f := fun i x ↦ (x i - θ i) * g x i) _
      fun i _ ↦ integrable_sub_mul_apply_of_memLp hgL2 θ i,
    integral_finsetSum _ fun i _ ↦ hdint i]
  exact Finset.sum_congr rfl fun i _ ↦ hstein i

/-- The risk of the regularized James–Stein rule $`x - c (\|x\|^2 + \varepsilon)^{-1} x` under
$`N(\theta, I)`. -/
private theorem integral_norm_sub_sub_smul_inv_norm_sq_add_smul_sq
    (θ : EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∫ x, ‖x - θ - c • ((‖x‖ ^ 2 + ε)⁻¹ • x)‖ ^ 2 ∂multivariateGaussian θ 1 =
      p - 2 * c * ∫ x, ((p : ℝ) * (‖x‖ ^ 2 + ε)⁻¹ - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2)
        ∂multivariateGaussian θ 1 +
      c ^ 2 * ∫ x, ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 ∂multivariateGaussian θ 1 := by
  set P := multivariateGaussian θ (1 : Matrix (Fin p) (Fin p) ℝ)
  have hsub : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x - θ) 2 P :=
    (IsGaussian.memLp_two_id (μ := P)).sub (memLp_const _)
  have hgL2 := memLp_inv_norm_sq_add_smul θ hε
  have hqint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) P := by
    simpa only [norm_inv_norm_sq_add_smul_sq] using hgL2.integrable_norm_pow (by norm_num)
  have hinner : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      inner ℝ (x - θ) ((‖x‖ ^ 2 + ε)⁻¹ • x)) P :=
    hsub.integrable_inner hgL2
  have hexp (x : EuclideanSpace ℝ (Fin p)) : ‖x - θ - c • ((‖x‖ ^ 2 + ε)⁻¹ • x)‖ ^ 2 =
      ‖x - θ‖ ^ 2 - 2 * c * inner ℝ (x - θ) ((‖x‖ ^ 2 + ε)⁻¹ • x) +
        c ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_inv_norm_sq_add_smul_sq, inner_smul_right]
    ring
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x - θ‖ ^ 2) P :=
    hsub.integrable_norm_pow (by norm_num)
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      ‖x - θ‖ ^ 2 - 2 * c * inner ℝ (x - θ) ((‖x‖ ^ 2 + ε)⁻¹ • x)) P :=
    hsq.sub (hinner.const_mul _)
  simp_rw [hexp]
  rw [integral_add h1 (hqint.const_mul _),
    integral_sub hsq (hinner.const_mul _), integral_const_mul, integral_const_mul,
    integral_norm_sub_sq_multivariateGaussian Matrix.PosSemidef.one,
    integral_inner_sub_inv_norm_sq_add_smul θ hε, Matrix.trace_one, Fintype.card_fin]

variable {ε : ℕ → ℝ}

/-- The regularized weights $`(\|x\|^2 + \varepsilon_n)^{-1}` converge to $`\|x\|^{-2}` at every
$`x \ne 0`. -/
private theorem tendsto_inv_norm_sq_add (hεlim : Tendsto ε atTop (𝓝 0))
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    Tendsto (fun n ↦ (‖x‖ ^ 2 + ε n)⁻¹) atTop (𝓝 (‖x‖ ^ 2)⁻¹) := by
  have h := (tendsto_const_nhds (x := ‖x‖ ^ 2)).add hεlim
  rw [add_zero] at h
  exact h.inv₀ (by positivity)

/-- The risks of the regularized rules $`x - c (\|x\|^2 + \varepsilon_n)^{-1} x` converge to the
risk of the rule $`\left(1 - \frac{c}{\|x\|^2}\right) x` as $`\varepsilon_n \to 0`, given that
$`\|x\|^{-2}` is integrable. -/
private theorem tendsto_integral_norm_sub_sub_smul_inv_norm_sq_add_smul_sq
    (θ : EuclideanSpace ℝ (Fin p)) (c : ℝ) (hε0 : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hJi : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2)⁻¹) (multivariateGaussian θ 1)) :
    Tendsto (fun n ↦ ∫ x, ‖x - θ - c • ((‖x‖ ^ 2 + ε n)⁻¹ • x)‖ ^ 2
        ∂multivariateGaussian θ 1) atTop
      (𝓝 (∫ x, ‖(1 - c / ‖x‖ ^ 2) • x - θ‖ ^ 2 ∂multivariateGaussian θ 1)) := by
  set P := multivariateGaussian θ (1 : Matrix (Fin p) (Fin p) ℝ)
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x - θ‖ ^ 2) P :=
    ((IsGaussian.memLp_two_id (μ := P)).sub (memLp_const θ)).integrable_norm_pow (by norm_num)
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ 2 * ‖x - θ‖ ^ 2 + 2 * c ^ 2 * (‖x‖ ^ 2)⁻¹)
    (fun n ↦ Measurable.aestronglyMeasurable (by fun_prop))
    ((hsq.const_mul 2).add (hJi.const_mul _)) (fun n ↦ ?_) ?_
  · refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hg : ‖c • ((‖x‖ ^ 2 + ε n)⁻¹ • x)‖ ^ 2 ≤ c ^ 2 * (‖x‖ ^ 2)⁻¹ := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_inv_norm_sq_add_smul_sq]
      exact mul_le_mul_of_nonneg_left (Real.div_add_sq_le_inv (sq_nonneg _) (hε0 n).le)
        (sq_nonneg _)
    have h1 := TauCeti.norm_sub_sq_le_two_mul (x - θ) (c • ((‖x‖ ^ 2 + ε n)⁻¹ • x)) 0
    simp only [sub_zero] at h1
    linarith
  · refine ae_of_all _ fun x ↦ ?_
    -- At `x = 0` every regularized rule and the limit rule take the value `-θ`.
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hδ : (1 - c / ‖x‖ ^ 2) • x - θ = x - θ - c • ((‖x‖ ^ 2)⁻¹ • x) := by
      rw [sub_smul, one_smul, div_eq_mul_inv, mul_smul]
      abel
    rw [hδ]
    exact ((continuous_norm.tendsto _).comp ((tendsto_const_nhds (x := x - θ)).sub
      (((tendsto_inv_norm_sq_add hεlim hx).smul_const x).const_smul c))).pow 2

/-- The two regularized integrals in the risk converge, to $`E\|X\|^{-2}` and
$`(p - 2) E\|X\|^{-2}`. -/
private theorem tendsto_integrals_inv_norm_sq_add [Nonempty (Fin p)] (θ : EuclideanSpace ℝ (Fin p))
    (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hJi : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2)⁻¹) (multivariateGaussian θ 1)) :
    Tendsto (fun n ↦ ∫ x, ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n) ^ 2 ∂multivariateGaussian θ 1) atTop
        (𝓝 (∫ x, (‖x‖ ^ 2)⁻¹ ∂multivariateGaussian θ 1)) ∧
      Tendsto (fun n ↦ ∫ x, ((p : ℝ) * (‖x‖ ^ 2 + ε n)⁻¹ - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n) ^ 2)
        ∂multivariateGaussian θ 1) atTop
        (𝓝 (((p : ℝ) - 2) * ∫ x, (‖x‖ ^ 2)⁻¹ ∂multivariateGaussian θ 1)) := by
  have hne := ae_ne_zero_multivariateGaussian Matrix.PosDef.one θ
  -- The quadratic weight `‖x‖² / (‖x‖² + ε)²` and the inverse weight `(‖x‖² + ε)⁻¹` are both
  -- dominated by `(‖x‖²)⁻¹`; the first converges to it everywhere, the second off the origin.
  have hB_le (n : ℕ) : ∀ᵐ x ∂multivariateGaussian θ 1,
      ‖‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n) ^ 2‖ ≤ (‖x‖ ^ 2)⁻¹ := by
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.div_add_sq_le_inv (sq_nonneg _) (hε0 n).le
  have hA_le (n : ℕ) : ∀ᵐ x ∂multivariateGaussian θ 1, ‖(‖x‖ ^ 2 + ε n)⁻¹‖ ≤ (‖x‖ ^ 2)⁻¹ := by
    filter_upwards [hne] with x hx
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith [hε0 n, sq_nonneg ‖x‖]))]
    exact inv_anti₀ (pow_pos (norm_pos_iff.2 hx) 2) (by linarith [hε0 n])
  have hBm (n : ℕ) : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin p) ↦
      ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n) ^ 2) (multivariateGaussian θ 1) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hAm (n : ℕ) : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin p) ↦
      (‖x‖ ^ 2 + ε n)⁻¹) (multivariateGaussian θ 1) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hB := tendsto_integral_of_dominated_convergence _ hBm hJi hB_le
    (ae_of_all _ fun x ↦ (Real.tendsto_div_add_sq_nhds_zero _).comp hεlim)
  have hA := tendsto_integral_of_dominated_convergence _ hAm hJi hA_le
    (by filter_upwards [hne] with x hx using tendsto_inv_norm_sq_add hεlim hx)
  refine ⟨hB, ?_⟩
  have heq (n : ℕ) : ∫ x, ((p : ℝ) * (‖x‖ ^ 2 + ε n)⁻¹ - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n) ^ 2)
        ∂multivariateGaussian θ 1 =
      (p : ℝ) * ∫ x, (‖x‖ ^ 2 + ε n)⁻¹ ∂multivariateGaussian θ 1 -
        2 * ∫ x, ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n) ^ 2 ∂multivariateGaussian θ 1 := by
    simp_rw [mul_div_assoc]
    rw [integral_sub (((hJi.mono' (hAm n) (hA_le n))).const_mul _)
        ((hJi.mono' (hBm n) (hB_le n)).const_mul _), integral_const_mul, integral_const_mul]
  simp_rw [heq, sub_mul]
  exact (hA.const_mul _).sub (hB.const_mul 2)

/-- *The James–Stein estimator.* For $`X \sim N(\theta, I)` on $`\mathbb{R}^p` with $`p \ge 3`, the
estimator $`\left(1 - \frac{p - 2}{\|X\|^2}\right) X` has risk $`p - (p - 2)^2 E\|X\|^{-2}`, which
is strictly less than the risk {lean}`p` of $`X`. -/
theorem james_stein_risk_eq_and_lt (hp : 3 ≤ p) (θ : EuclideanSpace ℝ (Fin p)) :
    ∫ x, ‖(1 - ((p : ℝ) - 2) / ‖x‖ ^ 2) • x - θ‖ ^ 2 ∂multivariateGaussian θ 1 =
        p - ((p : ℝ) - 2) ^ 2 * ∫ x, (‖x‖ ^ 2)⁻¹ ∂multivariateGaussian θ 1 ∧
      ∫ x, ‖(1 - ((p : ℝ) - 2) / ‖x‖ ^ 2) • x - θ‖ ^ 2 ∂multivariateGaussian θ 1 < p := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  set c : ℝ := (p : ℝ) - 2
  set J := ∫ x, (‖x‖ ^ 2)⁻¹ ∂multivariateGaussian θ (1 : Matrix (Fin p) (Fin p) ℝ)
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε0 (n : ℕ) : 0 < ε n := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hJi : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2)⁻¹)
      (multivariateGaussian θ 1) := by
    simpa using integrable_inv_norm_sq_multivariateGaussian (by simpa using hp) 1 θ
  obtain ⟨hB, hA⟩ := tendsto_integrals_inv_norm_sq_add θ hε0 hεlim hJi
  have hlim := (tendsto_const_nhds (x := (p : ℝ))).sub (hA.const_mul (2 * c)) |>.add
    (hB.const_mul (c ^ 2))
  simp_rw [← integral_norm_sub_sub_smul_inv_norm_sq_add_smul_sq θ (hε0 _)] at hlim
  have heq := tendsto_nhds_unique
    (tendsto_integral_norm_sub_sub_smul_inv_norm_sq_add_smul_sq θ c hε0 hεlim hJi) hlim
  have hJpos : 0 < J := by
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2)⁻¹) =
        {x | x ≠ 0} := by
      ext x
      simp
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hJi, hsupp,
      (ae_iff_prob_eq_one (by fun_prop)).1 (ae_ne_zero_multivariateGaussian Matrix.PosDef.one θ)]
    exact one_pos
  have hc1 : 1 ≤ c := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  refine ⟨by rw [heq]; ring, ?_⟩
  rw [heq]
  nlinarith [mul_pos (by nlinarith : 0 < c ^ 2) hJpos]

end TauCeti
