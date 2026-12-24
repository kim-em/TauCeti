/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.NeuralNetwork.Robustness.ProductBound
public import TauCeti.Examples.Analysis.NeuralNetwork.Robustness.ExactRadius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Bipartite
import scripts.DocRoles

set_option doc.verso true

/-!
# The product Lipschitz bound for a two-neuron ReLU network

Let $`f`, the realization {name}`TauCeti.Neuromanifold.MLPSpec.realize` of
{name}`TauCeti.Examples.ExactRadius.spec` at {name}`TauCeti.Examples.ExactRadius.params`, be the
depth-two ReLU network of {module}`TauCeti.Examples.Analysis.NeuralNetwork.Robustness.ExactRadius`,
$`f(x) = W_2 \operatorname{relu}(W_1 x)` with $`W_1 = [[1, 0], [1, 1]]`, $`W_2 = [[1, -1], [0, 0]]`
and zero biases, on the Euclidean plane. At $`x_0 = (1, -1)` the logits are $`(1, 0)`, so $`f`
predicts the class $`0` with margin $`1`.

The $`\mathcal{l}^2` operator norms of the weights are $`\|W_1\|_2 = \varphi`, the golden ratio, and
$`\|W_2\|_2 = \sqrt{2}`. For $`W_1`, $`W_1^T W_1 = [[2, 1], [1, 1]]` has largest eigenvalue
$`\varphi^2 = (3 + \sqrt{5}) / 2`, with eigenvector $`(\varphi, 1)`; for $`W_2`, the only nonzero
row is $`(1, -1)`. The ReLU is $`1`-Lipschitz, so the product bound for multilayer perceptrons,
{name}`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_toLp_realize_prod`, bounds the Lipschitz constant
of $`f` by the product $`\|W_1\|_2 \cdot \|W_2\|_2 = \varphi \cdot \sqrt{2}`. The Lipschitz-margin
certificate {name}`TauCeti.certifiedOn_ball_of_lipschitzWith` then certifies the open Euclidean ball
of radius $`1 / (2 \cdot \varphi)` about $`x_0`, since
$`\sqrt{2} \cdot (\sqrt{2} \cdot \varphi) \cdot (1 / (2 \cdot \varphi)) = 1`.

The product constant is not sharp here. The gap $`x \mapsto f x 0 - f x 1` is
$`\operatorname{relu}(x(0)) - \operatorname{relu}(x(0) + x(1))`, whose gradient on each of its
linear pieces has length at most $`\sqrt{2}`; a Lipschitz constant $`\sqrt{2}` for the gap would
give the per-pair radius $`1 / \sqrt{2}`, and $`1 / (2 \cdot \varphi) < 1 / \sqrt{2}`.

## Main declarations

* {forward}`TauCeti.Examples.ProductBound.l2_opNorm_eq_goldenRatio`: $`\|W_1\|_2 = \varphi`.
* {forward}`TauCeti.Examples.ProductBound.l2_opNorm_eq_sqrt_two`: $`\|W_2\|_2 = \sqrt{2}`.
* {forward}`TauCeti.Examples.ProductBound.lipschitzWith_sqrt_two_mul_goldenRatio`: $`f` is
  $`\sqrt{2} \cdot \varphi`-Lipschitz.
* {forward}`TauCeti.Examples.ProductBound.certifiedOn_ball`: the certificate on the open ball of
  radius $`1 / (2 \cdot \varphi)` about $`(1, -1)`.
* {forward}`TauCeti.Examples.ProductBound.one_div_two_mul_goldenRatio_lt_one_div_sqrt_two`:
  $`1 / (2 \cdot \varphi) < 1 / \sqrt{2}`.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  _Intriguing properties of neural networks_, ICLR 2014, arXiv:1312.6199, §4.3, for the product
  of layerwise operator norms.
* Y. Tsuzuku, I. Sato and M. Sugiyama, *Lipschitz-margin training: scalable certification of
  perturbation invariance for deep neural networks*, NeurIPS 2018, arXiv:1802.04034,
  Proposition 1, for the Lipschitz-margin certificate.
-/

public section

open Matrix Metric WithLp
open scoped NNReal goldenRatio Matrix.Norms.L2Operator

namespace TauCeti.Examples.ProductBound

open ExactRadius

/-- *$`\|W_1\|_2 = \varphi`.* The weight matrix $`W_1 = [[1, 0], [1, 1]]` has $`\mathcal{l}^2`
operator norm the golden ratio $`\varphi`:
$`\|W_1 a\|^2 = a_0^2 + (a_0 + a_1)^2 \le \varphi^2 \|a\|^2`, with equality at the eigenvector
$`a = (\varphi, 1)` of $`W_1^T W_1`. -/
theorem l2_opNorm_eq_goldenRatio : ‖!![(1 : ℝ), 0; 1, 1]‖ = φ := by
  have hφ := Real.goldenRatio_pos
  -- `W₁ᵀ (W₁ (φ, 1)) = (2φ + 1, φ + 1) = φ² (φ, 1)`, because `φ² = φ + 1`.
  have hβ : !![(1 : ℝ), 0; 1, 1]ᵀ *ᵥ (!![(1 : ℝ), 0; 1, 1] *ᵥ ![φ, 1]) = φ ^ 2 • ![φ, 1] := by
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -Real.goldenRatio_sq
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
  have h := eq_l2_opNorm_sq_of_transpose_mulVec_mulVec_eq_smul
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two, hφ]) hβ
  exact (pow_left_inj₀ (norm_nonneg _) hφ.le two_ne_zero).1 h.symm

/-- *$`\|W_2\|_2 = \sqrt{2}`.* The weight matrix $`W_2 = [[1, -1], [0, 0]]` has $`\mathcal{l}^2`
operator norm $`\sqrt{2}`: $`\|W_2 a\|^2 = (a_0 - a_1)^2 \le 2 \|a\|^2`, with equality at
$`a = (1, -1)`. -/
theorem l2_opNorm_eq_sqrt_two : ‖!![(1 : ℝ), -1; 0, 0]‖ = √2 := by
  have h : !![(1 : ℝ), -1; 0, 0] * !![(1 : ℝ), -1; 0, 0]ᴴ = single 0 0 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Real.sqrt_mul_self (norm_nonneg _), ← l2_opNorm_mul_conjTranspose_self, h,
    l2_opNorm_single, Real.norm_two]

/-- *The product Lipschitz bound.* The network {lean}`spec.realize params`,
$`x \mapsto W_2 \operatorname{relu}(W_1 x)` with $`W_1 = [[1, 0], [1, 1]]` and
$`W_2 = [[1, -1], [0, 0]]`, is $`\sqrt{2} \cdot \varphi`-Lipschitz between Euclidean planes. This is
the product bound {name}`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_toLp_realize_prod` for the
$`1`-Lipschitz ReLU, whose constant is $`\|W_1\|_2 \cdot \|W_2\|_2 = \varphi \cdot \sqrt{2}`. -/
theorem lipschitzWith_sqrt_two_mul_goldenRatio :
    LipschitzWith (√2 * φ).toNNReal fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 (spec.realize params (ofLp x)) := by
  have h := spec.lipschitzWith_toLp_realize_prod params (K := fun _ ↦ 1)
    fun _ ↦ LipschitzWith.id.const_max 0
  have hK : (∏ i, ‖(params i).1‖₊) * ∏ _ : Fin 1, (1 : ℝ≥0) = (√2 * φ).toNNReal := by
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    simp [l2_opNorm_eq_sqrt_two, l2_opNorm_eq_goldenRatio, mul_comm]
  rwa [hK] at h

/-- *The certificate from the product bound.* The network {lean}`spec.realize params`,
$`x \mapsto W_2 \operatorname{relu}(W_1 x)` with $`W_1 = [[1, 0], [1, 1]]` and
$`W_2 = [[1, -1], [0, 0]]`, predicts the class $`0` on the open Euclidean ball of radius
$`1 / (2 \cdot \varphi)` about $`(1, -1)`. This is the Lipschitz-margin certificate for the margin
$`1` at $`(1, -1)` and the product Lipschitz constant $`\sqrt{2} \cdot \varphi`. -/
theorem certifiedOn_ball :
    CertifiedOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ spec.realize params (ofLp x))
      (ball (toLp 2 center) (1 / (2 * φ))) 0 := by
  have h := certifiedOn_ball_of_lipschitzWith (x := toLp 2 center) (i := 0) (ε := 1 / (2 * φ))
    lipschitzWith_sqrt_two_mul_goldenRatio one_pos ?gap ?radius
  · simpa only [WithLp.ofLp_toLp] using h
  case gap =>
    intro j hj
    obtain rfl := Fin.eq_one_of_ne_zero j hj
    simp [realize_params_center]
  case radius =>
    -- `√2 * (√2 * φ) * (1 / (2 * φ)) = 1`.
    rw [Real.coe_toNNReal _ (by positivity), ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    exact (mul_one_div_cancel (by positivity)).le

/-- The radius $`1 / (2 \cdot \varphi)` of the product-bound certificate is strictly less than
$`1 / \sqrt{2}`. -/
theorem one_div_two_mul_goldenRatio_lt_one_div_sqrt_two : 1 / (2 * φ) < 1 / √2 := by
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [Real.one_lt_goldenRatio]

end TauCeti.Examples.ProductBound
