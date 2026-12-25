/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Exp.Elimination
public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Delta
import scripts.DocRoles

set_option doc.verso true

/-!
# Eliminating a logarithm from Yu's auxiliary function

In Yu's $`p`-adic method the auxiliary function of the main inductive argument is

$`\varphi(z, \tau) = \sum_\lambda p(\lambda) \Lambda(z, \tau) \prod_j (\beta_j^N \zeta^{r_j})^{\lambda_j z}`,

where $`\beta j` are the algebraic numbers of the linear form (Yu's $`\alpha j`), $`N = p^{\kappa}`,
and $`\zeta` is a root of unity chosen so that each $`\beta j^N \zeta^r j` lies in the exponential
disc, and

$`\Lambda(z, \tau) = \Delta(q^{-J} z + \lambda_{-1}; L_{-1} + 1, \lambda_0 + 1, \tau_0) \prod_j \Delta(b_n \lambda_j - b_j \lambda_n; \tau_j)`

is a product of Baker's binomial polynomials and their divided derivatives. Yu's Lemma 2.2 compares
$`\varphi` with the function $`f` in which the logarithm of the distinguished number $`\beta_n` is
eliminated through $`\gamma_j = \lambda_j - (b_j / b_n) \lambda_n`: if
$`\Theta = \prod_j \beta_j^{b_j} - 1`, then

$`v_p(\varphi(y, \tau) - f(y, \tau)) \ge v_p(\Theta) - T \log (L_{-1} + 1) / \log p - v_p(b_n)`

for every $`p`-adic integer $`y`. This file proves this estimate in norm form,
$`\|\varphi(y, \tau) - f(y, \tau)\| \le (L_{-1} + 1)^{\tau}_0 \|\Theta\| / \|b_n\|`
({forward}`Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`).
It combines three inputs:

* the exponential comparison {name}`Finset.norm_sum_mul_exp_sub_sum_mul_exp_eliminate_log_le`, which
  bounds the change by $`\|\prod_j (\beta_j^N \zeta^{r_j})^{b_j} - 1\| / \|b_n\|`;
* {name}`Finset.norm_prod_pow_mul_pow_zpow_sub_one_le`: this product differs from $`1` by at most
  $`\|\Theta\|`, because the root of unity $`\zeta^{\sum_j r_j b_j}` in it is $`1` when $`\Theta` is
  small;
* the $`p`-adic size bound {name}`PadicInt.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le` for
  $`\Lambda(y, \tau)`, whose first factor is evaluated at the $`p`-adic integer
  $`q^{-J} y + \lambda_{-1}`.

The polynomial factors are stated at arbitrary $`p`-adic integer points, and the coefficients
$`p(\lambda)` may be any elements bounded by $`C`; in Yu's application $`C = 1`.

## Main results

* {forward}`Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`:
  Yu's Lemma 2.2.

## References

* K. Yu, _Linear forms in p-adic logarithms. II_, Compositio Math. 74 (1990), 15–113,
  (2.21)–(2.24), (2.50), (2.71)–(2.73) and Lemma 2.2.
-/

public section

open Finset NormedSpace Polynomial

namespace TauCeti

namespace Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {ι : Type*} [Fintype ι]

/-- *Yu's Lemma 2.2.* Let {lean}`ζ` be a root of unity such that each
$`\alpha j = \beta j^N \zeta^r j` lies in the exponential disc, let
{lean}`∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖` with {lean}`(b none : K) ≠ 0` and
$`\Theta = \prod_j \beta_j^{b_j} - 1`, and let $`\|y\| \le 1`. Consider the sum over
$`\lambda \in s` of $`p(\lambda) \Lambda(\lambda) \prod_j \alpha(j)^{\lambda(j) y}`, where
$`\|p(\lambda)\| \le C` and

$`\Lambda(\lambda) = \Delta(x(\lambda); M, e(\lambda), \tau_0) \prod_j \Delta(z(\lambda, j); \tau(j))`

at {lean}`p`-adic integer points $`x(\lambda)` and $`z(\lambda, j)`. Replacing the exponents
$`\lambda(j)` by
$`\gamma(j) = \lambda(j) - (b(j) / b(\operatorname{none})) \lambda(\operatorname{none})` for
{forward_lean}`j ≠ none` changes it by at most
$`C M^{\tau_0} \|\Theta\| / \|b(\operatorname{none})\|`.

In Yu's notation (with $`C = 1`), {name}`none` is the index $`n`, $`N = p^{\kappa}`,
$`M = L_{-1} + 1`, $`e(\lambda) = \lambda_0 + 1`, $`x(\lambda) = q^{-J} y + \lambda_{-1}` and
$`z(\lambda, j) = b_n \lambda(j) - b(j) \lambda_n`. Then this is
$`v_p(\varphi_{J,t}(y, \tau) - f_{J,t}(y, \tau)) \ge v_p(\Theta) - T \log (L_{-1} + 1) / \log p - v_p(b_n)`,
since $`\tau_0 \le T`. -/
theorem _root_.Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le
    {κ : Type*} (s : Finset κ)
    {β : Option ι → K} {ζ : K} (hζ : IsOfFinOrder ζ) {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖β j ^ N * ζ ^ r j - 1‖ < amiceRadius p 0) (b : Option ι → ℤ)
    (hb : (b none : K) ≠ 0) (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {c : κ → K} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ C) (M τ₀ : ℕ) (τ : ι → ℕ) (e : κ → ℕ) (x : κ → ℤ_[p])
    (z : κ → ι → ℤ_[p]) (l : κ → Option ι → ℤ) {y : K} (hy : ‖y‖ ≤ 1) :
    ‖(∑ i ∈ s, c i * algebraMap ℚ_[p] K
          (aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
            ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp (y * ∑ j, (l i j : K) * log (β j ^ N * ζ ^ r j))) -
        ∑ i ∈ s, c i * algebraMap ℚ_[p] K
          (aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
            ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp (y * ∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
            (l i none : K)) * log (β (some j) ^ N * ζ ^ r (some j)))‖ ≤
      C * M ^ τ₀ * ‖∏ j, β j ^ b j - 1‖ / ‖(b none : K)‖ := by
  have hΛ (i : κ) : ‖aeval (x i : ℚ_[p])
      (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
        ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))‖ ≤ (M : ℝ) ^ τ₀ := by
    rw [norm_mul, norm_prod, ← mul_one ((M : ℝ) ^ τ₀)]
    refine mul_le_mul ((x i).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le M (e i) τ₀)
      (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_) (by positivity) (by positivity)
    simpa using (z i j).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (τ j) 1 0
  have h := s.norm_sum_mul_exp_sub_sum_mul_exp_eliminate_log_le hα b hb hb_le l
    (c := fun i ↦ c i * algebraMap ℚ_[p] K
      (aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
        ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))))
    (C := C * M ^ τ₀) (by positivity) (fun i hi ↦ by
      rw [norm_mul, norm_algebraMap']
      exact mul_le_mul (hc i hi) (hΛ i) (norm_nonneg _) hC) hy
  refine h.trans ?_
  gcongr
  exact univ.norm_prod_pow_mul_pow_zpow_sub_one_le hζ N r b (fun j _ ↦ hα j)

end Yu

end TauCeti
