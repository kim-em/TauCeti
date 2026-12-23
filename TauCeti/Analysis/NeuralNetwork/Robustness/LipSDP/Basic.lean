/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.NeuralNetwork.Robustness.SlopeRestricted
import TauCeti.Analysis.InnerProductSpace.Euclidean.Lipschitz
import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import Mathlib.Algebra.Order.Star.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# LipSDP for one hidden layer

Let $`f(x) = W_2 \sigma(W_1 x + b_1) + b_2` be a network with one hidden layer, whose activation
$`\sigma` acts coordinatewise and is slope-restricted in $`[\alpha, \beta]`. For
$`\rho : \mathbb{R}` and weights $`t : m \to \mathbb{R}` on the hidden neurons, with
$`T = \operatorname{diagonal}(t)`, the LipSDP matrix is the symmetric block matrix

$`M(\rho, t) = [[\rho \cdot 1 + (2 \cdot \alpha \cdot \beta) \cdot W_1^T(T, W_1), -(\alpha + \beta) \cdot W_1^T(T)], [-(\alpha + \beta) \cdot T(W_1), 2 \cdot T - W_2^T(W_2)]]`.

Below, $`\|v\|_2` is the Euclidean norm $`\sqrt{\sum_i v(i)^2}` of a vector $`v`, and $`\sqrt{\rho}`
is {forward_lean}`Real.sqrt ρ`, which is $`0` for $`\rho < 0`. For every block vector $`(x, y)`, the
quadratic form of $`M(\rho, t)` at $`(x, y)` is $`\rho \|x\|_2^2 - \|W_2 y\|_2^2` minus the weighted
incremental quadratic term
$`\sum_p 2 \cdot t(p) \cdot (y(p) - \alpha \cdot u(p)) \cdot (\beta \cdot u(p) - y(p))` at
$`u = W_1 x` ({forward}`TauCeti.dotProduct_mulVec_lipSDPMatrix`). If $`M(\rho, t)` is positive
semidefinite, then its hidden block $`2 \cdot T - W_2^T W_2` forces $`0 \le t`. Take $`x` an input
difference $`x_1 - x_2` and $`y` the activation difference at the two inputs. Then
{name}`TauCeti.SlopeRestricted.sum_nonneg` makes the weighted term nonnegative, and the quadratic
form is nonnegative. Their sum gives $`\|f(x_1) - f(x_2)\|_2^2 \le \rho \|x_1 - x_2\|_2^2`, so $`f`
is $`\sqrt{\rho}`-Lipschitz in $`\mathcal{l}^2`.

For the matrix parameters $`\alpha = 0` and $`\rho > 0`, the Schur complement of the positive
definite block $`\rho \cdot 1` reduces the positive semidefiniteness test from the
$`(n + m) \times (n + m)` matrix $`M(\rho, t)` to an $`m \times m` matrix. The entries of this
$`m \times m` matrix still depend on the input weights, through $`W_1 W_1^T`. Each activation that
is slope-restricted in $`[0, \beta]`, such as the ReLU for $`\beta = 1`, can use these parameters.

## Main declarations

* {forward}`TauCeti.lipSDPMatrix`: the LipSDP matrix $`M(\rho, t)`.
* {forward}`TauCeti.toBlocks₁₁_lipSDPMatrix` and the other block lemmas,
  {forward}`TauCeti.isSymm_lipSDPMatrix`: the blocks of $`M(\rho, t)`, which is symmetric. The four
  block lemmas with {name}`Matrix.fromBlocks_toBlocks` give the full block formula.
* {forward}`TauCeti.lipSDPMatrix_eq_of_transpose_mul_self_eq`: $`M(\rho, t)` depends on $`W_2` only
  through $`W_2^T W_2`.
* {forward}`Matrix.PosSemidef.lipSDPMatrix_weights_nonneg`: the weights of a feasible point are
  nonnegative.
* {forward}`TauCeti.dotProduct_mulVec_lipSDPMatrix`: the quadratic form of $`M(\rho, t)` at a block
  vector.
* {forward}`TauCeti.sum_sub_sq_le_of_posSemidef_lipSDPMatrix`: soundness,
  $`\|f(x) - f(x')\|_2^2 \le \rho \|x - x'\|_2^2` when $`M(\rho, t)` is positive semidefinite.
* {forward}`TauCeti.lipschitzWith_of_posSemidef_lipSDPMatrix`: the network is then
  $`\sqrt{\rho}`-Lipschitz between Euclidean spaces (with $`\sqrt{\rho} = 0` for $`\rho < 0`), by
  {name}`EuclideanSpace.lipschitzWith_toLp_of_sum_sub_sq_le`.
* {forward}`TauCeti.lipschitzWith_gap_of_posSemidef_lipSDPMatrix`: the per-pair form, a Lipschitz
  constant for the gap $`x \mapsto f x i - f x j` from the LipSDP matrix of the row
  $`W_2 i - W_2 j`.
* {forward}`TauCeti.posSemidef_lipSDPMatrix_iff`: the Schur form for the matrix parameters
  $`\alpha = 0` and $`\rho > 0`.
* {forward}`TauCeti.posSemidef_lipSDPMatrix_product_bound`: for the matrix parameters $`\alpha = 0`
  and $`\beta`, the point $`\rho = \beta^2 \cdot \|W_1\|^2 \cdot \|W_2\|^2`,
  $`t = (p \mapsto \|W_2\|^2)` of the product of the $`\mathcal{l}^2` operator norms is feasible.
  Its per-layer inequality is {forward}`TauCeti.sum_two_mul_mul_mulVec_le`.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate estimation
  of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893, Theorem 1, eq.
  (10), p. 5. The source assumes $`0 \le \alpha < \beta` and $`\rho > 0`; the soundness here holds
  for all real $`\alpha`, $`\beta` and $`\rho`, by the same quadratic-form identity. The Schur form
  is a specialization of Mathlib's {name}`Matrix.PosDef.fromBlocks₁₁`. The feasibility of the
  product point and the per-pair form are proved here.
-/

public section

open Matrix

namespace TauCeti

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n]

/-- The LipSDP matrix $`M(\rho, t)` of the one-hidden-layer network
$`x \mapsto W_2 \sigma(W_1 x + b_1) + b_2` with an activation slope-restricted in
$`[\alpha, \beta]`: with $`T = \operatorname{diagonal}(t)`, it is the block matrix
$`[[\rho \cdot 1 + (2 \cdot \alpha \cdot \beta) \cdot W_1^T(T, W_1), -(\alpha + \beta) \cdot W_1^T(T)], [-(\alpha + \beta) \cdot T(W_1), 2 \cdot T - W_2^T(W_2)]]`
on the input and hidden coordinates. -/
noncomputable def lipSDPMatrix (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (α β ρ : ℝ) (t : m → ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (ρ • 1 + (2 * α * β) • (W₁ᵀ * diagonal t * W₁)) (-(α + β) • (W₁ᵀ * diagonal t))
    (-(α + β) • (diagonal t * W₁)) ((2 : ℝ) • diagonal t - W₂ᵀ * W₂)

variable {W₁ : Matrix m n ℝ} {W₂ : Matrix o m ℝ} {α β ρ : ℝ} {t : m → ℝ}

omit [Fintype n] in
/-- The input block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₁₁_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₁₁ = ρ • 1 + (2 * α * β) • (W₁ᵀ * diagonal t * W₁) :=
  toBlocks_fromBlocks₁₁ ..

omit [Fintype n] in
/-- The upper off-diagonal block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₁₂_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₁₂ = -(α + β) • (W₁ᵀ * diagonal t) :=
  toBlocks_fromBlocks₁₂ ..

omit [Fintype n] in
/-- The lower off-diagonal block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₂₁_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₂₁ = -(α + β) • (diagonal t * W₁) :=
  toBlocks_fromBlocks₂₁ ..

omit [Fintype n] in
/-- The hidden block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₂₂_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₂₂ = (2 : ℝ) • diagonal t - W₂ᵀ * W₂ :=
  toBlocks_fromBlocks₂₂ ..

omit [Fintype n] in
/-- The LipSDP matrix is symmetric. -/
@[simp]
theorem isSymm_lipSDPMatrix : (lipSDPMatrix W₁ W₂ α β ρ t).IsSymm := by
  have h := isHermitian_iff_isSymm.1 (isHermitian_conjTranspose_mul_mul W₁ (isHermitian_diagonal t))
  rw [conjTranspose_eq_transpose_of_trivial] at h
  refine IsSymm.fromBlocks ((isSymm_one.smul ρ).add (h.smul _)) ?_
    (((isSymm_diagonal t).smul _).sub (isSymm_transpose_mul_self W₂))
  simp [transpose_smul]

omit [Fintype n] in
/-- The LipSDP matrix is its own transpose. -/
@[simp]
theorem transpose_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t)ᵀ = lipSDPMatrix W₁ W₂ α β ρ t :=
  isSymm_lipSDPMatrix.eq

omit [Fintype n] in
/-- For $`W_2 = 0`, $`\rho = 0` and $`t = 0` the LipSDP matrix vanishes. -/
@[simp]
theorem lipSDPMatrix_zero_zero_zero (W₁ : Matrix m n ℝ) (α β : ℝ) :
    lipSDPMatrix W₁ (0 : Matrix o m ℝ) α β 0 0 = 0 := by
  simp [lipSDPMatrix]

omit [Fintype n] in
/-- The LipSDP matrix depends on the output weights {lean}`W₂` only through their Gram matrix
$`W_2^T W_2`: output matrices with the same Gram matrix, possibly with different numbers of outputs,
have the same LipSDP matrix. -/
theorem lipSDPMatrix_eq_of_transpose_mul_self_eq {o' : Type*} [Fintype o'] {W₂' : Matrix o' m ℝ}
    (h : W₂ᵀ * W₂ = W₂'ᵀ * W₂') : lipSDPMatrix W₁ W₂ α β ρ t = lipSDPMatrix W₁ W₂' α β ρ t := by
  rw [lipSDPMatrix, lipSDPMatrix, h]

omit [Fintype n] in
/-- The weights of a positive semidefinite LipSDP matrix are nonnegative: the diagonal entry
$`2 \cdot t(p) - \sum_k W_2(k, p)^2` of its hidden block is nonnegative. -/
theorem _root_.Matrix.PosSemidef.lipSDPMatrix_weights_nonneg
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) : 0 ≤ t := fun p ↦ by
  have h := hM.diag_nonneg (i := Sum.inr p)
  simp only [lipSDPMatrix, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
    diagonal_apply_eq, smul_eq_mul] at h
  have : 0 ≤ (W₂ᵀ * W₂) p p := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W₂).diag_nonneg (i := p)
  simp only [Pi.zero_apply]
  linarith

/-- The quadratic form of the LipSDP matrix at the block vector $`(x, y)` is
{lean}`ρ * (x ⬝ᵥ x) - (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y)` minus the incremental quadratic term
$`\sum_p 2 \cdot t(p) \cdot (y(p) - \alpha \cdot u(p)) \cdot (\beta \cdot u(p) - y(p))` at
$`u = W_1 x`. -/
theorem dotProduct_mulVec_lipSDPMatrix (x : n → ℝ) (y : m → ℝ) :
    Sum.elim x y ⬝ᵥ (lipSDPMatrix W₁ W₂ α β ρ t *ᵥ Sum.elim x y) =
      ρ * (x ⬝ᵥ x) - (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y) -
        ∑ p, 2 * t p * (y p - α * (W₁ *ᵥ x) p) * (β * (W₁ *ᵥ x) p - y p) := by
  have h₁ : x ⬝ᵥ ((W₁ᵀ * diagonal t * W₁) *ᵥ x) =
      (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ (W₁ *ᵥ x)) :=
    dotProduct_transpose_mul_mul_mulVec W₁ (diagonal t) W₁ x x
  have h₂ : x ⬝ᵥ ((W₁ᵀ * diagonal t) *ᵥ y) = (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec W₁ x (diagonal t *ᵥ y), dotProduct_comm]
  have h₃ : y ⬝ᵥ ((diagonal t * W₁) *ᵥ x) = (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y) := by
    rw [← mulVec_mulVec, (isSymm_diagonal t).dotProduct_mulVec_comm]
  have h₄ : y ⬝ᵥ ((W₂ᵀ * W₂) *ᵥ y) = (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y) := by
    simpa only [star_trivial, conjTranspose_eq_transpose_of_trivial] using
      star_dotProduct_conjTranspose_mul_mulVec W₂ W₂ y y
  have hT : ∑ p, 2 * t p * (y p - α * (W₁ *ᵥ x) p) * (β * (W₁ *ᵥ x) p - y p) =
      2 * (α + β) * ((W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y)) - 2 * (y ⬝ᵥ (diagonal t *ᵥ y)) -
        2 * α * β * ((W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ (W₁ *ᵥ x))) := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [lipSDPMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, h₁, h₂, h₃, h₄, hT]
  ring

/-- *LipSDP soundness for one hidden layer.* If {lean}`σ` is slope-restricted in $`[\alpha, \beta]`
and the LipSDP matrix $`M(\rho, t)` is positive semidefinite, then the network
$`f(x) = W_2 \sigma(W_1 x + b_1) + b_2` satisfies $`\|f(x) - f(x')\|_2^2 \le \rho \|x - x'\|_2^2`,
with $`\|\cdot\|_2` the Euclidean norm. -/
theorem sum_sub_sq_le_of_posSemidef_lipSDPMatrix {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) (b₁ : m → ℝ) (b₂ : o → ℝ) (x x' : n → ℝ) :
    ∑ p, ((W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) p -
        (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x' + b₁) q)) + b₂) p) ^ 2 ≤
      ρ * ∑ q, (x q - x' q) ^ 2 := by
  set u := W₁ *ᵥ x + b₁
  set u' := W₁ *ᵥ x' + b₁
  have hu : W₁ *ᵥ (x - x') = u - u' := by simp [u, u', mulVec_sub]
  have hq := hM.dotProduct_mulVec_nonneg
    (Sum.elim (x - x') ((fun q ↦ σ (u q)) - fun q ↦ σ (u' q)))
  rw [star_trivial, dotProduct_mulVec_lipSDPMatrix, hu] at hq
  have hc := hσ.sum_nonneg hM.lipSDPMatrix_weights_nonneg u u'
  have hv : (W₂ *ᵥ (fun q ↦ σ (u q)) + b₂) - (W₂ *ᵥ (fun q ↦ σ (u' q)) + b₂) =
      W₂ *ᵥ ((fun q ↦ σ (u q)) - fun q ↦ σ (u' q)) := by
    simp [mulVec_sub]
  have hf : ∀ p, (W₂ *ᵥ (fun q ↦ σ (u q)) + b₂) p - (W₂ *ᵥ (fun q ↦ σ (u' q)) + b₂) p =
      (W₂ *ᵥ ((fun q ↦ σ (u q)) - fun q ↦ σ (u' q))) p := fun p ↦ by
    simpa only [Pi.sub_apply] using congrFun hv p
  have e₁ : ∀ v : o → ℝ, ∑ p, v p ^ 2 = v ⬝ᵥ v := fun v ↦ by simp [dotProduct, sq]
  have e₂ : ∑ q, (x q - x' q) ^ 2 = (x - x') ⬝ᵥ (x - x') := by simp [dotProduct, sq]
  simp only [hf]
  rw [e₁, e₂]
  simp only [Pi.sub_apply] at hq hc ⊢
  linarith

/-- *LipSDP Lipschitz bound.* If {lean}`σ` is slope-restricted in $`[\alpha, \beta]` and
$`M(\rho, t)` is positive semidefinite, then the network $`x \mapsto W_2 \sigma(W_1 x + b_1) + b_2`
is $`\sqrt{\rho}`-Lipschitz between the Euclidean spaces on {lean}`n` and {lean}`o`, with
{lean}`√ρ = Real.sqrt ρ`, which is $`0` for $`\rho < 0`. -/
theorem lipschitzWith_of_posSemidef_lipSDPMatrix {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) (b₁ : m → ℝ) (b₂ : o → ℝ) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦
      WithLp.toLp 2 (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) :=
  EuclideanSpace.lipschitzWith_toLp_of_sum_sub_sq_le
    (f := fun x ↦ W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂)
    (sum_sub_sq_le_of_posSemidef_lipSDPMatrix hσ hM b₁ b₂)

omit [Fintype o] in
/-- *Per-pair LipSDP.* If {lean}`σ` is slope-restricted in $`[\alpha, \beta]` and the LipSDP matrix
$`M(\rho, t)` of the single output row {lean}`W₂ i - W₂ j` is positive semidefinite, then the gap
$`x \mapsto f x i - f x j` of the network $`f(x) = W_2 \sigma(W_1 x + b_1) + b_2` is
$`\sqrt{\rho}`-Lipschitz on the Euclidean space on {lean}`n`, with {lean}`√ρ = Real.sqrt ρ`, which
is $`0` for $`\rho < 0`. -/
theorem lipschitzWith_gap_of_posSemidef_lipSDPMatrix {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    {i j : o} (hM : (lipSDPMatrix W₁ (replicateRow Unit (W₂ i - W₂ j)) α β ρ t).PosSemidef)
    (b₁ : m → ℝ) (b₂ : o → ℝ) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦
      (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) i -
        (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) j := by
  have h := lipschitzWith_of_posSemidef_lipSDPMatrix hσ hM b₁ fun _ ↦ b₂ i - b₂ j
  have key : ∀ s : m → ℝ, (W₂ *ᵥ s + b₂) i - (W₂ *ᵥ s + b₂) j =
      ((replicateRow Unit (W₂ i - W₂ j)) *ᵥ s + fun _ ↦ b₂ i - b₂ j : Unit → ℝ) () := fun s ↦ by
    refine (congrFun (of_sub_mulVec_add_sub W₂ b₂ s i) j).symm.trans ?_
    simp only [Pi.add_apply, replicateRow_mulVec_eq_const, Function.const_apply, mulVec, of_apply]
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  simp only [key]
  simpa only [PiLp.toLp_apply] using
    (PiLp.dist_apply_le (WithLp.toLp 2 _) (WithLp.toLp 2 _) ()).trans (h.dist_le_mul x x')

/-- The per-pair LipSDP constants feed the per-pair certificate
`TauCeti.iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap` directly. For instance, if `σ` is
slope-restricted in `[α, β]` and, for each class `j ≠ i`, the LipSDP matrix `M(ρ j, t j)` of the
output row `W₂ i - W₂ j` is positive semidefinite, then the certified radius of the network
`f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` on the Euclidean space on `n`, at `x` with class `i`, is at
least the infimum over `j ≠ i` of the ratios `ENNReal.ofReal (f x i - f x j) / √(ρ j)` in `ℝ≥0∞`,
which is `⊤` when there is no rival class. -/
example {σ : ℝ → ℝ}
    (hσ : SlopeRestricted α β σ) {i : o} {ρ : o → ℝ} {t : o → m → ℝ}
    (hM : ∀ j, j ≠ i →
      (lipSDPMatrix W₁ (replicateRow Unit (W₂ i - W₂ j)) α β (ρ j) (t j)).PosSemidef)
    (b₁ : m → ℝ) (b₂ : o → ℝ) (x : EuclideanSpace ℝ n) :
    ⨅ (j) (_ : j ≠ i), ENNReal.ofReal
        ((W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) i -
          (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) j) / NNReal.sqrt (ρ j).toNNReal ≤
      certifiedRadius (fun x : EuclideanSpace ℝ n ↦ W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂)
        x i :=
  iInf_ofReal_div_le_certifiedRadius_of_lipschitzWith_gap
    (fun j hj ↦ lipschitzWith_gap_of_posSemidef_lipSDPMatrix hσ (hM j hj) b₁ b₂) x

/-- *Schur form of LipSDP.* For the matrix parameters $`\alpha = 0` and $`\rho > 0`, the LipSDP
matrix $`M(\rho, t)` is positive semidefinite if and only if the $`m \times m` matrix
$`2 \cdot T - W_2^T(W_2) - (\beta^2 \cdot \rho^{-1}) \cdot T(W_1, W_1^T, T)` is, where
$`T = \operatorname{diagonal}(t)`. This is Mathlib's {name}`Matrix.PosDef.fromBlocks₁₁` for the
positive definite input block $`\rho \cdot 1`. -/
theorem posSemidef_lipSDPMatrix_iff (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (hρ : 0 < ρ)
    (t : m → ℝ) :
    (lipSDPMatrix W₁ W₂ 0 β ρ t).PosSemidef ↔
      ((2 : ℝ) • diagonal t - W₂ᵀ * W₂ -
        (β ^ 2 * ρ⁻¹) • (diagonal t * W₁ * W₁ᵀ * diagonal t)).PosSemidef := by
  have hA : (ρ • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hρ
  have hinv : (ρ • (1 : Matrix n n ℝ))⁻¹ = ρ⁻¹ • 1 := by
    let _ := invertibleOfNonzero hρ.ne'
    rw [Matrix.inv_smul (A := (1 : Matrix n n ℝ)) ρ (by rw [det_one]; exact isUnit_one),
      invOf_eq_inv, inv_one]
  let _ := hA.isUnit.invertible
  have hM : lipSDPMatrix W₁ W₂ 0 β ρ t =
      fromBlocks (ρ • 1) (-β • (W₁ᵀ * diagonal t)) (-β • (W₁ᵀ * diagonal t))ᴴ
        ((2 : ℝ) • diagonal t - W₂ᵀ * W₂) := by
    simp [lipSDPMatrix, conjTranspose_eq_transpose_of_trivial, transpose_smul]
  rw [hM, PosDef.fromBlocks₁₁ _ _ hA, hinv]
  simp [conjTranspose_eq_transpose_of_trivial, transpose_smul, Matrix.mul_assoc, smul_smul, sq,
    mul_assoc, mul_comm ρ⁻¹ β]

section L2Operator

open scoped Matrix.Norms.L2Operator

omit [DecidableEq m] in
/-- One layer of the product point: for $`0 \le c` and any {lean}`β`, {lean}`W`, {lean}`x` and
{lean}`y`, the $`\alpha = 0` incremental quadratic term
{lean}`∑ a, 2 * c * y a * (β * (W *ᵥ x) a - y a)` is at most
{lean}`β ^ 2 * ‖W‖ ^ 2 * c * (x ⬝ᵥ x) - c * (y ⬝ᵥ y)`, where $`\|W\|` is the $`\mathcal{l}^2`
operator norm. -/
theorem sum_two_mul_mul_mulVec_le {c : ℝ} (hc : 0 ≤ c) (β : ℝ) (W : Matrix m n ℝ) (x : n → ℝ)
    (y : m → ℝ) :
    ∑ a, 2 * c * y a * (β * (W *ᵥ x) a - y a) ≤
      β ^ 2 * ‖W‖ ^ 2 * c * (x ⬝ᵥ x) - c * (y ⬝ᵥ y) := by
  have h₁ := mul_le_mul_of_nonneg_left (W.mulVec_dotProduct_mulVec_self_le x)
    (mul_nonneg hc (sq_nonneg β))
  have h₂ := mul_nonneg hc
    (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ sq_nonneg (β * (W *ᵥ x) a - y a))
  have e : ∑ a, 2 * c * y a * (β * (W *ᵥ x) a - y a) =
      c * β ^ 2 * ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) - c * ∑ a, (β * (W *ᵥ x) a - y a) ^ 2 -
        c * (y ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [e]
  ring_nf at h₁ h₂ ⊢
  linarith

/-- *LipSDP is never worse than the product bound.* For the matrix parameters $`\alpha = 0` and
{lean}`β`, the point $`\rho = \beta^2 \cdot \|W_1\|^2 \cdot \|W_2\|^2`, $`t = (p \mapsto \|W_2\|^2)`
is feasible, where $`\|\cdot\|` is the $`\mathcal{l}^2` operator norm. -/
theorem posSemidef_lipSDPMatrix_product_bound (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (β : ℝ) :
    (lipSDPMatrix W₁ W₂ 0 β (β ^ 2 * ‖W₁‖ ^ 2 * ‖W₂‖ ^ 2) fun _ ↦ ‖W₂‖ ^ 2).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 isSymm_lipSDPMatrix) fun v ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr v, dotProduct_mulVec_lipSDPMatrix]
  simp only [zero_mul, sub_zero]
  have h₁ := W₂.mulVec_dotProduct_mulVec_self_le (v ∘ Sum.inr)
  have h₂ := sum_two_mul_mul_mulVec_le (sq_nonneg ‖W₂‖) β W₁ (v ∘ Sum.inl) (v ∘ Sum.inr)
  linarith

end L2Operator

end TauCeti
