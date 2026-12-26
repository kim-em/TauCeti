/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovRandomField.Coding
import TauCeti.Probability.Distributions.Gaussian.Likelihood
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximum pseudolikelihood for the one-parameter Gaussian conditional autoregression

Let $`S` be a finite set of sites and $`W` a real matrix of weights. The one-parameter Gaussian
conditional autoregression has the full conditionals $`x_i \mid x_{-i} \sim N(b (W x)_i, k)`, with
parameters $`b \in \mathbb{R}` and $`k > 0`; for these to be full conditionals $`W` must have zero
diagonal. Its pseudolikelihood at a configuration $`x` is the product of the densities
$`\prod_i \operatorname{gaussianPDFReal}(b (W x)_i, k, x(i))`. Unlike the likelihood, it does not
contain the determinant of the precision matrix, and it has an explicit maximizer, that of the
least-squares regression of $`x` on $`W x`:
$`\hat{b} = \langle x, W x\rangle / \langle W x, W x\rangle`,
$`\hat{k} = (\langle x, x\rangle - \langle x, W x\rangle^2 / \langle W x, W x\rangle) / |S|`.

## Main results

* {forward}`TauCeti.pseudoLikelihood_eq_ofReal_prod_gaussianPDFReal`: the pseudolikelihood of a
  density with Gaussian full conditionals is the product of the real Gaussian densities.
* {forward}`TauCeti.gaussianCAR_pseudoLikelihood_le_max`: $`(\hat{b}, \hat{k})` maximizes the
  product of the Gaussian densities over all $`b` and $`k`, and is the only maximizer, provided that
  $`x` is not a multiple of $`W x` and $`W x \ne 0`. The zero diagonal of $`W` is not needed for
  this.

## References

* C. Gaetan and X. Guyon, _Spatial Statistics and Modeling_, Springer, 2010, p. 193. The variance
  estimator printed there has $`x^T W x` in place of the denominator $`x^T W^2 x`, which is
  $`\langle W x, W x\rangle` for symmetric $`W`.
* J. Besag, _Spatial interaction and the statistical analysis of lattice systems_, Journal of the
  Royal Statistical Society, Series B 36 (1974), 192–236, for conditional autoregressions.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal

namespace TauCeti

variable {S : Type*}

/-- If the full conditional at each site $`i` of the window {lean}`D`, evaluated at $`x(i)`, is the
density of $`N(m(i), v(i))` there, then the pseudolikelihood over {lean}`D` at {lean}`x` is the
product of these Gaussian densities. -/
theorem pseudoLikelihood_eq_ofReal_prod_gaussianPDFReal [DecidableEq S] {π : (S → ℝ) → ℝ≥0}
    {D : Finset S} {x m : S → ℝ} {v : S → ℝ≥0}
    (h : ∀ i ∈ D, fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x (x i) =
      gaussianPDF (m i) (v i) (x i)) :
    pseudoLikelihood (E := fun _ ↦ ℝ) (fun _ ↦ volume) π D x =
      ENNReal.ofReal (∏ i ∈ D, gaussianPDFReal (m i) (v i) (x i)) := by
  rw [pseudoLikelihood_def, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _]
  exact prod_congr rfl h

/-- *Maximum pseudolikelihood for the one-parameter Gaussian conditional autoregression.* For the
conditional laws $`N(b (W x)_i, k)` at all sites, if $`W x \ne 0` and
$`\langle x, x\rangle - \langle x, W x\rangle^2 / \langle W x, W x\rangle > 0`, that is, if
{lean}`x` is not a multiple of $`W x \ne 0`, the product of the conditional densities at {lean}`x`
is largest at $`\hat{b} = \langle x, W x\rangle / \langle W x, W x\rangle`,
$`\hat{k} = (\langle x, x\rangle - \langle x, W x\rangle^2 / \langle W x, W x\rangle) / |S|`, and
only there. This holds for every matrix {lean}`W`; a zero diagonal is what makes the factors full
conditionals. For $`k = 0` the densities are $`0` by convention. -/
theorem gaussianCAR_pseudoLikelihood_le_max [Fintype S] (W : Matrix S S ℝ) (x : S → ℝ)
    (hv : W *ᵥ x ≠ 0)
    (hk : 0 < x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) (b : ℝ) (k : ℝ≥0) :
    (∏ i, gaussianPDFReal (b * (W *ᵥ x) i) k (x i)) ≤
        ∏ i, gaussianPDFReal (x ⬝ᵥ (W *ᵥ x) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) * (W *ᵥ x) i)
          ((x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) /
            Fintype.card S).toNNReal (x i) ∧
      ((∏ i, gaussianPDFReal (b * (W *ᵥ x) i) k (x i)) =
          ∏ i, gaussianPDFReal (x ⬝ᵥ (W *ᵥ x) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) * (W *ᵥ x) i)
            ((x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) /
              Fintype.card S).toNNReal (x i) ↔
        b = x ⬝ᵥ (W *ᵥ x) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) ∧
          (k : ℝ) = (x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) /
            Fintype.card S) := by
  generalize W *ᵥ x = y at hv hk ⊢
  have hy : y ⬝ᵥ y ≠ 0 := dotProduct_self_eq_zero.not.2 hv
  have hy' : 0 < y ⬝ᵥ y := lt_of_le_of_ne (sum_nonneg fun i _ ↦ mul_self_nonneg (y i)) hy.symm
  set r := x ⬝ᵥ x - (x ⬝ᵥ y) ^ 2 / (y ⬝ᵥ y) with hr
  set β := x ⬝ᵥ y / (y ⬝ᵥ y) with hβ
  -- the residual sum of squares is a quadratic polynomial in `b` with vertex `(β, r)`
  have hrss (b : ℝ) : ∑ i, (x i - b * y i) ^ 2 = r + (b - β) ^ 2 * (y ⬝ᵥ y) := by
    have hexpand : ∑ i, (x i - b * y i) ^ 2 = x ⬝ᵥ x - 2 * b * (x ⬝ᵥ y) + b ^ 2 * (y ⬝ᵥ y) := by
      simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hexpand, hr, hβ]
    field_simp
    ring
  have hrssβ : ∑ i, (x i - β * y i) ^ 2 = r := by rw [hrss, sub_self]; ring
  have hcoe : ((r / Fintype.card S).toNNReal : ℝ) = r / Fintype.card S :=
    Real.coe_toNNReal _ (by positivity)
  have hpos : 0 < ∑ i, (x i - β * y i) ^ 2 := hrssβ ▸ hk
  have hvar : ((r / Fintype.card S).toNNReal : ℝ) =
      (∑ i, (x i - β * y i) ^ 2) / #(univ : Finset S) := by rw [hcoe, hrssβ, card_univ]
  have hle : ∑ i, (x i - β * y i) ^ 2 ≤ ∑ i, (x i - b * y i) ^ 2 := by
    rw [hrssβ, hrss]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨Probability.prod_gaussianPDFReal_le hpos hvar hle, ?_⟩
  rw [Probability.prod_gaussianPDFReal_eq_iff hpos hvar hle, hrssβ, hrss]
  simp [hy, sub_eq_zero, ← NNReal.coe_inj, hcoe]

end TauCeti
