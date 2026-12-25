/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.MarketImpact.FeedbackVolatility
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Finance.LogSpot
import TauCeti.Topology.Algebra.Module.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Feedback prices in log-price coordinates

Program traders hedging finitely many claims $`i` with deterministic weights $`q_i(t)` demand
$`H = \sum_j q_j(t) \partial_x C_j` units of the asset, and each price $`C_i(x, t)` solves the
coupled feedback pricing equation whose residual is {name}`TauCeti.Finance.linearFeedbackResidual`.
In the log price $`z = \log x`, with $`v_i(z, t) = C_i(e^z, t)`, the chain rules
$`\partial_x C_i = e^{-z} \partial_z v_i` and
$`\partial_{xx} C_i = e^{-2z} (\partial_{zz} v_i - \partial_z v_i)` turn the system into

$`\partial_t v_i + \frac{\sigma^2}{2} A (\partial_{zz} v_i - \partial_z v_i) + r (\partial_z v_i - v_i) = 0`,

$`A = \left(\frac{1 - \sum_j q_j e^{-z} \partial_z v_j}{1 - \sum_j q_j e^{-z} \partial_{zz} v_j}\right)^2`,

with the common coefficient $`A` ({forward}`TauCeti.Finance.logPriceFeedbackCoefficient`). Its
residual is {forward}`TauCeti.Finance.logPriceFeedbackResidual`; the two residuals agree at
corresponding points
({forward}`TauCeti.Finance.linearFeedbackResidual_exp_eq_logPriceFeedbackResidual`, and in the other
direction {forward}`TauCeti.Finance.linearFeedbackResidual_eq_logPriceFeedbackResidual_log`). The
denominator of $`A` is the clearing denominator $`1 - H - x \partial_x H`, and the first-order terms
combine to the log-price drift $`r - \sigma^2 A / 2`.

Freezing the deltas, write $`c = 1 - H` and let $`\Gamma = (\partial_{xx} C_i)_i` be the vector of
gammas. The diffusion terms of the system are $`\sigma^2 x^2 / 2` times the _normalized principal
part_, the map $`\Gamma \mapsto A \Gamma` with $`A = c^2 / d^2` and
$`d = c - x \sum_j q_j \Gamma_j`. Its Jacobian ({forward}`TauCeti.Finance.feedbackGammaJacobian`) is
the rank-one perturbation $`J = A I + 2 x c^2 \Gamma q^T / d^3` of a multiple of the identity
({forward}`TauCeti.Finance.hasFDerivAt_feedbackGamma`). It acts as $`A` on the kernel of $`q^T` and
maps $`\Gamma` to $`\lambda \Gamma` with $`\lambda = c^2 (c + x \sum_j q_j \Gamma_j) / d^3`, so for
$`\Gamma \ne 0` the vector $`\Gamma` is an eigenvector with eigenvalue $`\lambda`. For a single
claim, $`\sigma^2 x^2 / 2` times $`\lambda` is the derivative of the scalar diffusion term computed
in {name}`TauCeti.Finance.hasDerivAt_linearFeedbackVolatility_sq_div_two_mul`. When $`c`, $`d` and
$`c + x \sum_j q_j \Gamma_j` are nonzero the Jacobian is invertible, with the explicit rank-one
inverse {forward}`TauCeti.Finance.feedbackGammaJacobianInv`. Positivity of $`d` alone does not make
the system normally elliptic: for $`c = 1` and $`x \sum_j q_j \Gamma_j = -2` the second eigenvalue
is $`-1 / 27`.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, (2.27) and
  §5.1, (5.1)–(5.2).
-/

public section

noncomputable section

open Real Filter Topology

namespace TauCeti.Finance

variable {ι : Type*} [Fintype ι]

/-! ### The log-price feedback equation -/

/-- The diffusion factor $`A` of the feedback system in log-price coordinates: for prices
$`v_j(z, t)` of the log price {lean}`z` and program-trader weights $`q_j(t)`,

$`A = \left(\frac{1 - \sum_j q_j e^{-z} \partial_z v_j}{1 - \sum_j q_j e^{-z} \partial_{zz} v_j}\right)^2`.

It is the square of the ratio of $`1 - H` to the clearing denominator $`1 - H - x \partial_x H` for
the demand $`H = \sum_j q_j \partial_x C_j` of the spot prices $`C_j(x, t) = v_j(\log x, t)`. -/
def logPriceFeedbackCoefficient (q : ι → ℝ → ℝ) (v : ι → ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  ((1 - ∑ j, q j t * (exp (-z) * deriv (fun y ↦ v j y t) z)) /
    (1 - ∑ j, q j t * (exp (-z) * deriv (deriv fun y ↦ v j y t) z))) ^ 2

/-- Unfold the log-price diffusion factor. -/
theorem logPriceFeedbackCoefficient_def (q : ι → ℝ → ℝ) (v : ι → ℝ → ℝ → ℝ) (z t : ℝ) :
    logPriceFeedbackCoefficient q v z t =
      ((1 - ∑ j, q j t * (exp (-z) * deriv (fun y ↦ v j y t) z)) /
        (1 - ∑ j, q j t * (exp (-z) * deriv (deriv fun y ↦ v j y t) z))) ^ 2 :=
  (rfl)

/-- Without program trading the log-price diffusion factor is $`1`. -/
@[simp]
theorem logPriceFeedbackCoefficient_zero (v : ι → ℝ → ℝ → ℝ) (z t : ℝ) :
    logPriceFeedbackCoefficient (fun _ _ ↦ 0) v z t = 1 := by
  simp [logPriceFeedbackCoefficient_def]

/-- The residual of the feedback pricing equation of claim {lean}`i` in log-price coordinates,

$`\partial_t v_i + \frac{\sigma^2}{2} A (\partial_{zz} v_i - \partial_z v_i) + r (\partial_z v_i - v_i)`,

where $`A` is the common diffusion factor {name}`TauCeti.Finance.logPriceFeedbackCoefficient`. -/
def logPriceFeedbackResidual (r σ : ℝ) (q : ι → ℝ → ℝ) (v : ι → ℝ → ℝ → ℝ) (i : ι) (z t : ℝ) :
    ℝ :=
  deriv (fun u ↦ v i z u) t +
    σ ^ 2 / 2 * logPriceFeedbackCoefficient q v z t *
      (deriv (deriv fun y ↦ v i y t) z - deriv (fun y ↦ v i y t) z) +
    r * (deriv (fun y ↦ v i y t) z - v i z t)

/-- Unfold the log-price feedback residual. -/
theorem logPriceFeedbackResidual_def (r σ : ℝ) (q : ι → ℝ → ℝ) (v : ι → ℝ → ℝ → ℝ) (i : ι)
    (z t : ℝ) :
    logPriceFeedbackResidual r σ q v i z t =
      deriv (fun u ↦ v i z u) t +
        σ ^ 2 / 2 * logPriceFeedbackCoefficient q v z t *
          (deriv (deriv fun y ↦ v i y t) z - deriv (fun y ↦ v i y t) z) +
        r * (deriv (fun y ↦ v i y t) z - v i z t) :=
  (rfl)

/-- The log-price feedback residual has diffusion $`\sigma^2 A / 2`, drift $`r - \sigma^2 A / 2` and
potential $`-r`. -/
theorem logPriceFeedbackResidual_eq (r σ : ℝ) (q : ι → ℝ → ℝ) (v : ι → ℝ → ℝ → ℝ) (i : ι)
    (z t : ℝ) :
    logPriceFeedbackResidual r σ q v i z t =
      deriv (fun u ↦ v i z u) t +
        σ ^ 2 * logPriceFeedbackCoefficient q v z t / 2 * deriv (deriv fun y ↦ v i y t) z +
        (r - σ ^ 2 * logPriceFeedbackCoefficient q v z t / 2) * deriv (fun y ↦ v i y t) z -
        r * v i z t := by
  rw [logPriceFeedbackResidual_def]
  ring

/-- *The feedback system in log-price coordinates.* For spot prices $`C_j(x, t)` whose spot
derivatives are differentiable at $`x = e^z`, the feedback residual of claim {lean}`i` at
$`(e^z, t)`, with demand $`\sum_j q_j(t) \partial_x C_j`, is the log-price feedback residual of
$`v_j(y, t) = C_j(e^y, t)` at $`(z, t)`. -/
theorem linearFeedbackResidual_exp_eq_logPriceFeedbackResidual {r σ z t : ℝ} {q : ι → ℝ → ℝ}
    {C : ι → ℝ → ℝ → ℝ} (i : ι)
    (hC : ∀ j, DifferentiableAt ℝ (deriv fun x ↦ C j x t) (exp z)) :
    linearFeedbackResidual r σ (fun x u ↦ ∑ j, q j u * deriv (fun y ↦ C j y u) x) (C i)
        (exp z) t =
      logPriceFeedbackResidual r σ q (fun j y u ↦ C j (exp y) u) i z t := by
  have he : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h₁ (j : ι) : deriv (fun y ↦ C j (exp y) t) z = exp z * deriv (fun x ↦ C j x t) (exp z) :=
    deriv_comp_exp (f := fun x ↦ C j x t)
  have h₂ (j : ι) := deriv_deriv_comp_exp (f := fun x ↦ C j x t) (hC j)
  have hH : HasDerivAt (fun x ↦ ∑ j, q j t * deriv (fun y ↦ C j y t) x)
      (∑ j, q j t * deriv (deriv fun y ↦ C j y t) (exp z)) (exp z) :=
    HasDerivAt.fun_sum fun j _ ↦ (hC j).hasDerivAt.const_mul (q j t)
  have hs₁ : ∑ j, q j t * (exp (-z) * (exp z * deriv (fun x ↦ C j x t) (exp z))) =
      ∑ j, q j t * deriv (fun x ↦ C j x t) (exp z) :=
    Finset.sum_congr rfl fun j _ ↦ by
      linear_combination q j t * deriv (fun x ↦ C j x t) (exp z) * he
  have hs₂ : ∑ j, q j t * (exp (-z) * (exp z * deriv (fun x ↦ C j x t) (exp z) +
        exp z ^ 2 * deriv (deriv fun x ↦ C j x t) (exp z))) =
      ∑ j, q j t * deriv (fun x ↦ C j x t) (exp z) +
        exp z * ∑ j, q j t * deriv (deriv fun x ↦ C j x t) (exp z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linear_combination (q j t * deriv (fun x ↦ C j x t) (exp z) +
        q j t * exp z * deriv (deriv fun x ↦ C j x t) (exp z)) * he
  -- The common diffusion factor is the squared feedback ratio at `(e^z, t)`.
  have hA : logPriceFeedbackCoefficient q (fun j y u ↦ C j (exp y) u) z t =
      ((1 - ∑ j, q j t * deriv (fun x ↦ C j x t) (exp z)) /
        (1 - ∑ j, q j t * deriv (fun x ↦ C j x t) (exp z) -
          exp z * ∑ j, q j t * deriv (deriv fun x ↦ C j x t) (exp z))) ^ 2 := by
    rw [logPriceFeedbackCoefficient_def]
    simp only [h₁, h₂, hs₁, hs₂, sub_add_eq_sub_sub]
  -- The remaining terms are the linear pricing operator in log-spot coordinates.
  rw [linearFeedbackResidual_def, hH.deriv, logPriceFeedbackResidual_def, hA,
    linearFeedbackVolatility_def]
  linear_combination (pde_comp_exp (y := z)
    (σ * ((1 - ∑ j, q j t * deriv (fun x ↦ C j x t) (exp z)) /
      (1 - ∑ j, q j t * deriv (fun x ↦ C j x t) (exp z) -
        exp z * ∑ j, q j t * deriv (deriv fun x ↦ C j x t) (exp z)))) r (hC i)).symm

/-- *The feedback system in spot coordinates.* For log-price functions $`v_j(y, t)` whose log-price
derivatives are differentiable at {lean}`log x`, with $`x > 0`, the feedback residual at $`(x, t)`
of claim {lean}`i` of the spot prices $`C_j(x, t) = v_j(\log x, t)`, with demand
$`\sum_j q_j(t) \partial_x C_j`, is the log-price feedback residual of {lean}`v` at
{lean}`(log x, t)`. -/
theorem linearFeedbackResidual_eq_logPriceFeedbackResidual_log {r σ x t : ℝ} {q : ι → ℝ → ℝ}
    {v : ι → ℝ → ℝ → ℝ} (i : ι) (hv : ∀ j, DifferentiableAt ℝ (deriv fun y ↦ v j y t) (log x))
    (hx : 0 < x) :
    linearFeedbackResidual r σ (fun y u ↦ ∑ j, q j u * deriv (fun z ↦ v j (log z) u) y)
        (fun y u ↦ v i (log y) u) x t =
      logPriceFeedbackResidual r σ q v i (log x) t := by
  -- Near `x`, the spot derivative of `vⱼ ∘ log` is `y ↦ y⁻¹ ∂_z vⱼ(log y)`.
  have hC (j : ι) : DifferentiableAt ℝ (deriv fun y ↦ v j (log y) t) x := by
    have hd : (fun y ↦ y⁻¹ * deriv (fun z ↦ v j z t) (log y)) =ᶠ[𝓝 x]
        deriv fun y ↦ v j (log y) t := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy₀ : y ≠ 0 := ne_of_gt hy
      rw [← mul_deriv_comp_log (v := fun z ↦ v j z t) hy₀, ← mul_assoc, inv_mul_cancel₀ hy₀,
        one_mul]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hd.symm
    exact (differentiableAt_inv hx.ne').mul ((hv j).comp x (differentiableAt_log hx.ne'))
  have h := linearFeedbackResidual_exp_eq_logPriceFeedbackResidual (r := r) (σ := σ)
    (z := log x) (t := t) (q := q) (C := fun j y u ↦ v j (log y) u) i (by
      rw [exp_log hx]
      exact hC)
  simp only [exp_log hx, log_exp] at h
  exact h

/-! ### The rank-one Jacobian of the normalized principal part -/

/-- The Jacobian at the gamma vector {lean}`Γ` of the normalized principal part
$`\Gamma \mapsto (c / d)^2 \Gamma`, $`d = c - x \sum_j q_j \Gamma_j`, of the feedback system with
frozen deltas, $`c = 1 - H`, whose product with $`\sigma^2 x^2 / 2` is the diffusion term: the
rank-one perturbation

$`J v = (c / d)^2 v + (2 x c^2 / d^3) \left(\sum_j q_j v_j\right) \Gamma`

of a multiple of the identity. -/
def feedbackGammaJacobian (c x : ℝ) (q Γ : ι → ℝ) : (ι → ℝ) →L[ℝ] ι → ℝ :=
  (c / (c - x * q ⬝ᵥ Γ)) ^ 2 • ContinuousLinearMap.id ℝ (ι → ℝ) +
    ((2 * x * c ^ 2 / (c - x * q ⬝ᵥ Γ) ^ 3) •
      dotProductCLM q).smulRight Γ

/-- The action of the Jacobian of the normalized principal part of the feedback system. -/
@[simp]
theorem feedbackGammaJacobian_apply (c x : ℝ) (q Γ v : ι → ℝ) :
    feedbackGammaJacobian c x q Γ v = (c / (c - x * q ⬝ᵥ Γ)) ^ 2 • v +
      (2 * x * c ^ 2 / (c - x * q ⬝ᵥ Γ) ^ 3 * q ⬝ᵥ v) • Γ := by
  simp [feedbackGammaJacobian, dotProduct]

/-- *The Jacobian of the normalized principal part.* Where the clearing denominator
$`d = c - x \sum_j q_j \Gamma_j` is nonzero, the map $`\Gamma \mapsto (c / d)^2 \Gamma` has the
derivative {lean}`TauCeti.Finance.feedbackGammaJacobian c x q Γ`. -/
theorem hasFDerivAt_feedbackGamma {c x : ℝ} {q Γ : ι → ℝ} (hd : c - x * q ⬝ᵥ Γ ≠ 0) :
    HasFDerivAt (fun Γ : ι → ℝ ↦ (c / (c - x * q ⬝ᵥ Γ)) ^ 2 • Γ)
      (feedbackGammaJacobian c x q Γ) Γ := by
  -- The scalar factor `s ↦ (c / (c - x s))²`, evaluated along the linear form `∑ⱼ qⱼ Γⱼ`.
  have hψ (s : ℝ) (hs : c - x * s ≠ 0) :
      HasDerivAt (fun s ↦ (c / (c - x * s)) ^ 2) (2 * x * c ^ 2 / (c - x * s) ^ 3) s := by
    have hden : HasDerivAt (fun s ↦ c - x * s) (-(x * 1)) s :=
      ((hasDerivAt_id _).const_mul x).const_sub c
    refine (((hasDerivAt_const _ c).div hden hs).pow 2).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    linear_combination 2 * c ^ 2 * x * mul_inv_cancel₀ hs
  have hL : HasFDerivAt (fun Γ : ι → ℝ ↦ q ⬝ᵥ Γ) (dotProductCLM q) Γ :=
    (dotProductCLM q).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun v ↦ (dotProductCLM_apply q v).symm)
  exact ((hψ _ hd).comp_hasFDerivAt Γ hL).smul (hasFDerivAt_id Γ)

/-- On the kernel of $`q^T` the Jacobian of the normalized principal part acts as the diffusion
factor $`(c / d)^2`. -/
theorem feedbackGammaJacobian_apply_of_sum_eq_zero (c x : ℝ) (q Γ : ι → ℝ) {v : ι → ℝ}
    (hv : q ⬝ᵥ v = 0) :
    feedbackGammaJacobian c x q Γ v = (c / (c - x * q ⬝ᵥ Γ)) ^ 2 • v := by
  simp [hv]

/-- The Jacobian of the normalized principal part maps the gamma vector {lean}`Γ` to
$`(c^2 (c + x \sum_j q_j \Gamma_j) / d^3) \Gamma`, where $`d = c - x \sum_j q_j \Gamma_j`; for
$`\Gamma \ne 0`, {lean}`Γ` is thus an eigenvector with this eigenvalue. -/
theorem feedbackGammaJacobian_apply_self (c x : ℝ) (q Γ : ι → ℝ) :
    feedbackGammaJacobian c x q Γ Γ =
      (c ^ 2 * (c + x * q ⬝ᵥ Γ) / (c - x * q ⬝ᵥ Γ) ^ 3) • Γ := by
  rw [feedbackGammaJacobian_apply, ← add_smul]
  rcases eq_or_ne (c - x * q ⬝ᵥ Γ) 0 with hd | hd
  · simp [hd]
  congr 1
  field_simp
  ring

/-- The inverse of the Jacobian of the normalized principal part,

$`J^{-1} w = (d / c)^2 \left(w - \left(2 x \sum_j q_j w_j / (c + x \sum_j q_j \Gamma_j)\right) \Gamma\right)`,

with $`d = c - x \sum_j q_j \Gamma_j`. It inverts
{lean}`TauCeti.Finance.feedbackGammaJacobian c x q Γ` when {lean}`c`, $`d` and
$`c + x \sum_j q_j \Gamma_j` are nonzero. -/
def feedbackGammaJacobianInv (c x : ℝ) (q Γ : ι → ℝ) : (ι → ℝ) →L[ℝ] ι → ℝ :=
  ((c - x * q ⬝ᵥ Γ) / c) ^ 2 • (ContinuousLinearMap.id ℝ (ι → ℝ) -
    ((2 * x / (c + x * q ⬝ᵥ Γ)) •
      dotProductCLM q).smulRight Γ)

/-- The action of the inverse of the Jacobian of the normalized principal part. -/
@[simp]
theorem feedbackGammaJacobianInv_apply (c x : ℝ) (q Γ w : ι → ℝ) :
    feedbackGammaJacobianInv c x q Γ w = ((c - x * q ⬝ᵥ Γ) / c) ^ 2 •
      (w - (2 * x / (c + x * q ⬝ᵥ Γ) * q ⬝ᵥ w) • Γ) := by
  simp [feedbackGammaJacobianInv, dotProduct]

/-- {name}`TauCeti.Finance.feedbackGammaJacobianInv` is a right inverse of the Jacobian of the
principal part. -/
theorem feedbackGammaJacobian_comp_feedbackGammaJacobianInv {c x : ℝ} {q Γ : ι → ℝ} (hc : c ≠ 0)
    (hd : c - x * q ⬝ᵥ Γ ≠ 0) (he : c + x * q ⬝ᵥ Γ ≠ 0) :
    (feedbackGammaJacobian c x q Γ).comp (feedbackGammaJacobianInv c x q Γ) =
      ContinuousLinearMap.id ℝ (ι → ℝ) := by
  ext1 w
  set s := q ⬝ᵥ Γ
  set m := q ⬝ᵥ w
  have hinv : feedbackGammaJacobianInv c x q Γ w =
      ((c - x * s) / c) ^ 2 • w + (-(((c - x * s) / c) ^ 2 * (2 * x / (c + x * s) * m))) • Γ := by
    rw [feedbackGammaJacobianInv_apply, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, feedbackGammaJacobian_apply,
    hinv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_add,
    smul_smul, smul_smul, add_assoc, ← add_smul]
  have h₁ : (c / (c - x * s)) ^ 2 * ((c - x * s) / c) ^ 2 = 1 := by
    field_simp
  have h₂ : (c / (c - x * s)) ^ 2 * -(((c - x * s) / c) ^ 2 * (2 * x / (c + x * s) * m)) +
      2 * x * c ^ 2 / (c - x * s) ^ 3 * (((c - x * s) / c) ^ 2 * m +
        -(((c - x * s) / c) ^ 2 * (2 * x / (c + x * s) * m)) * s) = 0 := by
    field_simp
    ring
  rw [h₁, h₂, one_smul, zero_smul, add_zero]

/-- {name}`TauCeti.Finance.feedbackGammaJacobianInv` is a left inverse of the Jacobian of the
principal part. -/
theorem feedbackGammaJacobianInv_comp_feedbackGammaJacobian {c x : ℝ} {q Γ : ι → ℝ} (hc : c ≠ 0)
    (hd : c - x * q ⬝ᵥ Γ ≠ 0) (he : c + x * q ⬝ᵥ Γ ≠ 0) :
    (feedbackGammaJacobianInv c x q Γ).comp (feedbackGammaJacobian c x q Γ) =
      ContinuousLinearMap.id ℝ (ι → ℝ) := by
  ext1 v
  set s := q ⬝ᵥ Γ
  set m := q ⬝ᵥ v
  have hJ : feedbackGammaJacobian c x q Γ v =
      (c / (c - x * s)) ^ 2 • v + (2 * x * c ^ 2 / (c - x * s) ^ 3 * m) • Γ :=
    feedbackGammaJacobian_apply c x q Γ v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hJ,
    feedbackGammaJacobianInv_apply, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, add_sub_assoc, ← sub_smul, smul_add, smul_smul, smul_smul]
  have h₁ : ((c - x * s) / c) ^ 2 * (c / (c - x * s)) ^ 2 = 1 := by
    field_simp
  have h₂ : ((c - x * s) / c) ^ 2 * (2 * x * c ^ 2 / (c - x * s) ^ 3 * m -
      2 * x / (c + x * s) * ((c / (c - x * s)) ^ 2 * m +
        2 * x * c ^ 2 / (c - x * s) ^ 3 * m * s)) = 0 := by
    field_simp
    ring
  rw [h₁, h₂, one_smul, zero_smul, add_zero]

/-- *Invertibility of the Jacobian of the normalized principal part.* When {lean}`c`, the clearing
denominator $`c - x \sum_j q_j \Gamma_j` and the parabolic factor $`c + x \sum_j q_j \Gamma_j` are
nonzero, the Jacobian of the normalized principal part of the feedback system is a linear
isomorphism, with inverse {name}`TauCeti.Finance.feedbackGammaJacobianInv`. -/
def feedbackGammaJacobianEquiv {c x : ℝ} {q Γ : ι → ℝ} (hc : c ≠ 0)
    (hd : c - x * q ⬝ᵥ Γ ≠ 0) (he : c + x * q ⬝ᵥ Γ ≠ 0) :
    (ι → ℝ) ≃L[ℝ] ι → ℝ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (feedbackGammaJacobian c x q Γ)
    (feedbackGammaJacobianInv c x q Γ)
    (feedbackGammaJacobian_comp_feedbackGammaJacobianInv hc hd he)
    (feedbackGammaJacobianInv_comp_feedbackGammaJacobian hc hd he)

/-- The isomorphism {name}`TauCeti.Finance.feedbackGammaJacobianEquiv` is the Jacobian of the
principal part. -/
@[simp]
theorem coe_feedbackGammaJacobianEquiv {c x : ℝ} {q Γ : ι → ℝ} (hc : c ≠ 0)
    (hd : c - x * q ⬝ᵥ Γ ≠ 0) (he : c + x * q ⬝ᵥ Γ ≠ 0) :
    (feedbackGammaJacobianEquiv hc hd he : (ι → ℝ) →L[ℝ] ι → ℝ) = feedbackGammaJacobian c x q Γ :=
  (rfl)

/-- The inverse of {name}`TauCeti.Finance.feedbackGammaJacobianEquiv` is
{name}`TauCeti.Finance.feedbackGammaJacobianInv`. -/
@[simp]
theorem coe_feedbackGammaJacobianEquiv_symm {c x : ℝ} {q Γ : ι → ℝ} (hc : c ≠ 0)
    (hd : c - x * q ⬝ᵥ Γ ≠ 0) (he : c + x * q ⬝ᵥ Γ ≠ 0) :
    ((feedbackGammaJacobianEquiv hc hd he).symm : (ι → ℝ) →L[ℝ] ι → ℝ) =
      feedbackGammaJacobianInv c x q Γ :=
  (rfl)

end TauCeti.Finance
