/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Quantization
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Completion
public import TauCeti.Analysis.Pseudodifferential.Symbol.ConicLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the external product of two elliptic operators

Concrete computations testing the conventions of the product of two elliptic operators $`P` and $`Q`
acting on the two factors of a product: the sign of the external product block
$`[[\sigma_P \otimes 1, -(1 \otimes \sigma_Q^*)], [1 \otimes \sigma_Q, \sigma_P^* \otimes 1]]`
({name}`ContinuousLinearMap.externalProductBlock`), the conic cutoffs that make it smooth
({name}`TauCeti.HomogeneousSymbol.externalProduct`) and the cutoffs near an axis used to approximate
the product operator ({name}`TauCeti.conicLiftCutoff`), and the dimension count behind the product
formula for the index ({name}`ContinuousLinearMap.index_externalProductBlockCompletion`).

* *The sign of the block.* Take the scalar principal symbols $`\sigma_P(x, \xi) = \xi` and
  $`\sigma_Q(y, \eta) = \eta` on $`\mathbb{R}`
  ({forward (full := TauCeti.ProductIndexExample.scalarSymbol)}`scalarSymbol`), normalized by
  $`\sigma^* \sigma = \sigma \sigma^* = \|\xi\|^2`
  ({forward (full := TauCeti.ProductIndexExample.adjoint_comp_coefficient_scalarSymbol)}`adjoint_comp_coefficient_scalarSymbol`).
  In the basis $`1 \otimes 1` of each of the four lines $`\mathbb{C} \otimes \mathbb{C}`, their
  external product block is the matrix $`[[\xi, -\eta], [\eta, \xi]]`
  ({forward (full := TauCeti.ProductIndexExample.externalProductBlock_scalarSymbol_apply_inl)}`externalProductBlock_scalarSymbol_apply_inl`,
  {forward (full := TauCeti.ProductIndexExample.externalProductBlock_scalarSymbol_apply_inr)}`externalProductBlock_scalarSymbol_apply_inr`),
  and $`A^* A = A A^* = \xi^2 + \eta^2`. At $`(\xi, \eta) = (3, 4)` this is $`25`
  ({forward (full := TauCeti.ProductIndexExample.adjoint_comp_externalProductBlock_scalarSymbol_three_four)}`adjoint_comp_externalProductBlock_scalarSymbol_three_four`).
  With a plus sign in the upper-right entry, $`A^* A` would have the off-diagonal entries
  $`2 \xi \eta = 24`
  ({forward (full := TauCeti.ProductIndexExample.conjTranspose_mul_self_plusSignMatrix_three_four)}`conjTranspose_mul_self_plusSignMatrix_three_four`).
* *The cut-off product on the unit cosphere.* On $`\xi^2 + \eta^2 = 1` one of $`\xi^2` and $`\eta^2`
  is at least $`1 / 2`, so one of the two conic cutoffs is $`1`
  ({forward (full := TauCeti.ProductIndexExample.apply_sq_eq_one_or_apply_sq_eq_one)}`apply_sq_eq_one_or_apply_sq_eq_one`),
  and the cut-off product of the scalar symbols satisfies $`\|w\|^2 \le 2 \|A_{\chi} w\|^2`, that is
  $`A_{\chi}^* A_{\chi} \ge 1 / 2`
  ({forward (full := TauCeti.ProductIndexExample.norm_sq_le_two_mul_norm_coefficient_externalProduct_scalarSymbol_sq)}`norm_sq_le_two_mul_norm_coefficient_externalProduct_scalarSymbol_sq`).
  At $`(1, 0)` it is exactly the identity
  ({forward (full := TauCeti.ProductIndexExample.adjoint_comp_coefficient_externalProduct_scalarSymbol_one_zero)}`adjoint_comp_coefficient_externalProduct_scalarSymbol_one_zero`).
* *Cutoff values at $`(2, 16)` and $`(3, 16)`.* On the torus $`\mathbb{R}^2 / 2\pi\mathbb{Z}^2`, let
  $`P = e^{i x_1} D_{x_1}`, with left symbol $`e^{i x_1} \xi_1`, act on the first factor, and cut it
  off near the axis $`\xi_1 = 0` by
  {forward_lean (ns := TauCeti.ProductIndexExample)}`c = conicLiftCutoff` with
  $`\varepsilon = 1 / 4`, $`R = 4` and the projection onto the first frequency
  ({forward (full := TauCeti.ProductIndexExample.firstFrequency)}`firstFrequency`). The frequencies
  $`(2, 16)` and $`(3, 16)` have radius more than $`2 R = 8`, and angular arguments
  $`\|\xi_1\|^2 / (\varepsilon^2 \|\xi\|^2)` equal to $`16 / 65 < 1 / 4` and $`144 / 265 > 1 / 2`
  ({forward (full := TauCeti.ProductIndexExample.angularArgument_two_sixteen)}`angularArgument_two_sixteen`,
  {forward (full := TauCeti.ProductIndexExample.angularArgument_three_sixteen)}`angularArgument_three_sixteen`),
  so $`c(2, 16) = 0` and $`c(3, 16) = 1`
  ({forward (full := TauCeti.ProductIndexExample.conicLiftCutoff_two_sixteen)}`conicLiftCutoff_two_sixteen`,
  {forward (full := TauCeti.ProductIndexExample.conicLiftCutoff_three_sixteen)}`conicLiftCutoff_three_sixteen`),
  hence the real numbers $`c(3, 16) (3 - 1) = 2` and $`c(2, 16) \cdot 2 = 0` differ
  ({forward (full := TauCeti.ProductIndexExample.conicLiftCutoff_mul_ne_conicLiftCutoff_mul)}`conicLiftCutoff_mul_ne_conicLiftCutoff_mul`).
* *Identical cutoffs do not preserve formal adjunction.* Read the torus as
  $`\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2` through $`x \mapsto 2\pi x`, so that the modes are
  $`e_k =` {name}`UnitAddTorus.mFourier` $`k`, $`k \in \mathbb{Z}^2`. The left quantization of a
  symbol $`a(x, k)` on trigonometric polynomials ({name}`TauCeti.UnitAddTorus.quantize`) sends
  $`e_k` to $`a(\cdot, k) e_k`. For a symbol $`b(k) e_{\nu}(x)` with one spatial frequency $`\nu`,
  the formal adjoint for the $`L^2` pairing is the quantization of
  $`\operatorname{conj}(b(k - \nu)) e_{-\nu}(x)`
  ({name}`TauCeti.UnitAddTorus.inner_quantize_smul_mFourier`): the frequency is shifted by $`\nu`.
  So $`P = e^{i x_1} D_{x_1}` and $`P^* = e^{-i x_1} (D_{x_1} - 1)`, with symbols $`e^{i x_1} \xi_1`
  and $`e^{-i x_1} (\xi_1 - 1)`, are formally adjoint
  ({forward (full := TauCeti.ProductIndexExample.inner_quantize_pSymbol)}`inner_quantize_pSymbol`).
  Cutting off both symbols by the same $`c(\xi)` breaks this: the cut-off $`P^*` sends
  $`e_{(3, 16)}` to $`c(3, 16) (3 - 1) e_{(2, 16)} = 2 e_{(2, 16)}`
  ({forward (full := TauCeti.ProductIndexExample.quantize_cutPAdjointSymbol_single_three_sixteen)}`quantize_cutPAdjointSymbol_single_three_sixteen`),
  whereas the formal adjoint of the cut-off $`P` is the quantization of
  $`c(\xi - e_1) e^{-i x_1} (\xi_1 - 1)`
  ({forward (full := TauCeti.ProductIndexExample.inner_quantize_cutPSymbol)}`inner_quantize_cutPSymbol`),
  with the cutoff at the shifted frequency, which sends it to $`c(2, 16) \cdot 2 e_{(2, 16)} = 0`,
  since the cut-off $`P` kills $`e_{(2, 16)}`
  ({forward (full := TauCeti.ProductIndexExample.quantize_cutPSymbol_single_two_sixteen)}`quantize_cutPSymbol_single_two_sixteen`).
  Hence the two cut-off operators are not formally adjoint
  ({forward (full := TauCeti.ProductIndexExample.not_forall_inner_quantize_cutPSymbol_eq)}`not_forall_inner_quantize_cutPSymbol_eq`).
* *The dimension count.* For Fredholm factors whose kernels and cokernels have dimensions $`(2, 1)`
  and $`(3, 2)`, the completed external product block has kernel of dimension
  $`2 \cdot 3 + 1 \cdot 2 = 8` and cokernel of dimension $`1 \cdot 3 + 2 \cdot 2 = 7`, hence index
  $`1 = (2 - 1) (3 - 2)`
  ({forward (full := TauCeti.ProductIndexExample.finrank_ker_externalProductBlockCompletion_eq_eight)}`finrank_ker_externalProductBlockCompletion_eq_eight`,
  {forward (full := TauCeti.ProductIndexExample.finrank_ker_adjoint_externalProductBlockCompletion_eq_seven)}`finrank_ker_adjoint_externalProductBlockCompletion_eq_seven`,
  {forward (full := TauCeti.ProductIndexExample.index_externalProductBlockCompletion_eq_one)}`index_externalProductBlockCompletion_eq_one`).
  The zero maps $`\mathbb{C}^2 \to \mathbb{C}` and $`\mathbb{C}^3 \to \mathbb{C}^2` realize these
  dimensions
  ({forward (full := TauCeti.ProductIndexExample.index_externalProductBlockCompletion_zero_zero)}`index_externalProductBlockCompletion_zero_zero`).
  The identity of $`\mathbb{C}` has kernel and cokernel $`0` and index $`0`, so its product with any
  Fredholm operator has index $`0`
  ({forward (full := TauCeti.ProductIndexExample.index_externalProductBlockCompletion_id)}`index_externalProductBlockCompletion_id`).

## References

* M. Ruzhansky and V. Turunen, _Pseudo-Differential Operators and Symmetries_, Birkhäuser, 2010,
  Chapter 4 (toroidal quantization of symbols on the torus).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9 (the product of two elliptic
  operators).
-/

public section

noncomputable section

open ContinuousLinearMap Module
open scoped TensorProduct InnerProductSpace Matrix

namespace TauCeti.ProductIndexExample

/-! ### The sign of the external product block -/

section Sign

/-- The frequency $`\xi \in \mathbb{R}` acting on $`\mathbb{C}` by multiplication, as a real-linear
function of $`\xi`. -/
def scalarFrequency : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

/-- The scalar principal symbol $`\sigma(x, \xi) = \xi` on $`\mathbb{R}`, homogeneous of degree
$`1`: the Fourier principal symbol of $`D = -i \partial_x`. -/
def scalarSymbol : HomogeneousSymbol ℝ ℝ ℂ ℂ 1 :=
  HomogeneousSymbol.ofLinear ℝ scalarFrequency

@[simp]
theorem coefficient_scalarSymbol (x ξ : ℝ) :
    scalarSymbol.coefficient (x, ξ) = (ξ : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  simp [scalarSymbol, scalarFrequency, ← Complex.coe_smul]

/-- The scalar symbol is normalized: $`\sigma^* \sigma = \|\xi\|^2`. -/
theorem adjoint_comp_coefficient_scalarSymbol (x ξ : ℝ) :
    (scalarSymbol.coefficient (x, ξ)).adjoint ∘L scalarSymbol.coefficient (x, ξ) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [coefficient_scalarSymbol, map_smulₛₗ, adjoint_one, Complex.conj_ofReal]
  ext
  simp [Real.norm_eq_abs, sq]

/-- The scalar symbol is normalized: $`\sigma \sigma^* = \|\xi\|^2`. -/
theorem coefficient_scalarSymbol_comp_adjoint (x ξ : ℝ) :
    scalarSymbol.coefficient (x, ξ) ∘L (scalarSymbol.coefficient (x, ξ)).adjoint =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [coefficient_scalarSymbol, map_smulₛₗ, adjoint_one, Complex.conj_ofReal]
  ext
  simp [Real.norm_eq_abs, sq]

/-- The external product block of the scalar symbols at $`(\xi, \eta)` sends the first basis vector
$`(1 \otimes 1, 0)` to $`(\xi (1 \otimes 1), \eta (1 \otimes 1))`: the first column of
$`[[\xi, -\eta], [\eta, \xi]]`. -/
theorem externalProductBlock_scalarSymbol_apply_inl (x y ξ η : ℝ) :
    externalProductBlock (scalarSymbol.coefficient (x, ξ)) (scalarSymbol.coefficient (y, η))
        (WithLp.toLp 2 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ), 0)) =
      WithLp.toLp 2 ((ξ : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)), (η : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) := by
  rw [externalProductBlock_apply]
  simp [TensorProduct.smul_tmul']

/-- The external product block of the scalar symbols at $`(\xi, \eta)` sends the second basis vector
$`(0, 1 \otimes 1)` to $`(-\eta (1 \otimes 1), \xi (1 \otimes 1))`: the second column of
$`[[\xi, -\eta], [\eta, \xi]]`. -/
theorem externalProductBlock_scalarSymbol_apply_inr (x y ξ η : ℝ) :
    externalProductBlock (scalarSymbol.coefficient (x, ξ)) (scalarSymbol.coefficient (y, η))
        (WithLp.toLp 2 (0, (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
      WithLp.toLp 2 (-((η : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))), (ξ : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) := by
  rw [externalProductBlock_apply]
  -- Unlike in the first column, `η` now enters through the right factor (`1 ⊗ σ_Q`), and simp
  -- leaves `1 ⊗ η` and `η ⊗ 1` apart, so move the scalar across the tensor sign by hand.
  have h : (1 : ℂ) ⊗ₜ[ℂ] (η : ℂ) = (η : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    simpa using (TensorProduct.smul_tmul (η : ℂ) (1 : ℂ) (1 : ℂ)).symm
  simp [map_smulₛₗ, adjoint_one, TensorProduct.smul_tmul', h]

/-- For the scalar symbols, $`A^* A = \xi^2 + \eta^2`. -/
theorem adjoint_comp_externalProductBlock_scalarSymbol (x y ξ η : ℝ) :
    (externalProductBlock (scalarSymbol.coefficient (x, ξ))
        (scalarSymbol.coefficient (y, η))).adjoint ∘L
      externalProductBlock (scalarSymbol.coefficient (x, ξ)) (scalarSymbol.coefficient (y, η)) =
      ((ξ ^ 2 + η ^ 2 : ℝ) : ℂ) • 1 := by
  rw [adjoint_externalProductBlock_comp_self_of_eq_smul (adjoint_comp_coefficient_scalarSymbol x ξ)
    (coefficient_scalarSymbol_comp_adjoint x ξ) (adjoint_comp_coefficient_scalarSymbol y η)
    (coefficient_scalarSymbol_comp_adjoint y η)]
  simp [Real.norm_eq_abs, sq_abs]

/-- For the scalar symbols at $`(\xi, \eta) = (3, 4)`, {forward_lean}`A* A = 25`. -/
theorem adjoint_comp_externalProductBlock_scalarSymbol_three_four (x y : ℝ) :
    (externalProductBlock (scalarSymbol.coefficient (x, 3))
        (scalarSymbol.coefficient (y, 4))).adjoint ∘L
      externalProductBlock (scalarSymbol.coefficient (x, 3)) (scalarSymbol.coefficient (y, 4)) =
      (25 : ℂ) • 1 := by
  rw [adjoint_comp_externalProductBlock_scalarSymbol]
  norm_num

/-- For the scalar symbols at $`(\xi, \eta) = (3, 4)`, $`A A^* = 25`. -/
theorem externalProductBlock_scalarSymbol_comp_adjoint_three_four (x y : ℝ) :
    externalProductBlock (scalarSymbol.coefficient (x, 3)) (scalarSymbol.coefficient (y, 4)) ∘L
      (externalProductBlock (scalarSymbol.coefficient (x, 3))
        (scalarSymbol.coefficient (y, 4))).adjoint =
      (25 : ℂ) • 1 := by
  rw [externalProductBlock_comp_adjoint_of_eq_smul (adjoint_comp_coefficient_scalarSymbol x 3)
    (coefficient_scalarSymbol_comp_adjoint x 3) (adjoint_comp_coefficient_scalarSymbol y 4)
    (coefficient_scalarSymbol_comp_adjoint y 4)]
  norm_num

/-- The matrix $`[[3, -4], [4, 3]]` of the block of the scalar symbols at $`(3, 4)`, read off from
{name}`externalProductBlock_scalarSymbol_apply_inl` and
{name}`externalProductBlock_scalarSymbol_apply_inr`, satisfies {forward_lean}`A* A = 25`. -/
theorem conjTranspose_mul_self_productMatrix_three_four :
    (!![(3 : ℂ), -4; 4, 3])ᴴ * !![(3 : ℂ), -4; 4, 3] = (25 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- With a plus sign in the upper-right entry, the matrix $`[[3, 4], [4, 3]]` has
$`A^* A = [[25, 24], [24, 25]]`, which is not scalar. -/
theorem conjTranspose_mul_self_plusSignMatrix_three_four :
    (!![(3 : ℂ), 4; 4, 3])ᴴ * !![(3 : ℂ), 4; 4, 3] = !![25, 24; 24, 25] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

end Sign

/-! ### The cut-off product on the unit cosphere -/

section Cosphere

variable (χ : ConicCutoff)

/-- On the unit cosphere $`\xi^2 + \eta^2 = 1`, one of the two conic cutoffs $`\chi(\xi^2)` and
$`\chi(\eta^2)` equals $`1`, since one of $`\xi^2` and $`\eta^2` is at least $`1 / 2`. -/
theorem apply_sq_eq_one_or_apply_sq_eq_one {ξ η : ℝ} (h : ξ ^ 2 + η ^ 2 = 1) :
    χ (ξ ^ 2) = 1 ∨ χ (η ^ 2) = 1 := by
  rcases le_total (1 / 2) (ξ ^ 2) with hξ | hξ
  · exact .inl (χ.apply_eq_one_of_one_div_two_le hξ)
  · exact .inr (χ.apply_eq_one_of_one_div_two_le (by linarith))

/-- On the unit cosphere, the cut-off external product of the scalar symbols satisfies
$`\|w\|^2 \le 2 \|A_{\chi} w\|^2`, that is $`A_{\chi}^* A_{\chi} \ge 1 / 2`. -/
theorem norm_sq_le_two_mul_norm_coefficient_externalProduct_scalarSymbol_sq (x y : ℝ) {ξ η : ℝ}
    (h : ξ ^ 2 + η ^ 2 = 1) (w : WithLp 2 ((ℂ ⊗[ℂ] ℂ) × (ℂ ⊗[ℂ] ℂ))) :
    ‖w‖ ^ 2 ≤
      2 * ‖(scalarSymbol.externalProduct χ scalarSymbol).coefficient ((x, y), (ξ, η)) w‖ ^ 2 := by
  have := HomogeneousSymbol.le_two_mul_norm_coefficient_externalProduct_apply_sq χ x y ξ η
    (adjoint_comp_coefficient_scalarSymbol x ξ) (coefficient_scalarSymbol_comp_adjoint x ξ)
    (adjoint_comp_coefficient_scalarSymbol y η) (coefficient_scalarSymbol_comp_adjoint y η) w
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h, one_mul] at this

/-- At the covector $`(1, 0)` of the unit cosphere, the cut-off external product of the scalar
symbols satisfies $`A_{\chi}^* A_{\chi} = 1`. -/
theorem adjoint_comp_coefficient_externalProduct_scalarSymbol_one_zero (x y : ℝ) :
    ((scalarSymbol.externalProduct χ scalarSymbol).coefficient ((x, y), (1, 0))).adjoint ∘L
      (scalarSymbol.externalProduct χ scalarSymbol).coefficient ((x, y), (1, 0)) = 1 := by
  rw [HomogeneousSymbol.adjoint_comp_coefficient_externalProduct χ x y 1 0
    (adjoint_comp_coefficient_scalarSymbol x 1) (coefficient_scalarSymbol_comp_adjoint x 1)
    (adjoint_comp_coefficient_scalarSymbol y 0) (coefficient_scalarSymbol_comp_adjoint y 0)]
  simp [χ.apply_eq_one_of_one_div_two_le (t := 1) (by norm_num)]

end Cosphere

/-! ### Cutoff values at $`(2, 16)` and $`(3, 16)` -/

section Torus

/-- The projection $`\xi \mapsto \xi_1` of the frequencies of $`\mathbb{R}^2` onto the first factor.
-/
def firstFrequency : CoordinateSpace 2 →L[ℝ] CoordinateSpace 1 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1)

theorem norm_firstFrequency (ξ : CoordinateSpace 2) : ‖firstFrequency ξ‖ = |ξ 0| := by
  simp [firstFrequency, norm_smul, PiLp.norm_single]

/-- The squared norms entering the angular argument at a frequency $`(a, b)`. -/
private theorem sq_norm_firstFrequency_vec_and_sq_norm_vec (a b : ℝ) :
    ‖firstFrequency !₂[a, b]‖ ^ 2 = a ^ 2 ∧ ‖!₂[a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_firstFrequency, sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The angular argument of the cutoff at $`(2, 16)`, for $`\varepsilon = 1 / 4`, is
$`16 / 65 < 1 / 4`. -/
theorem angularArgument_two_sixteen :
    ‖firstFrequency !₂[2, 16]‖ ^ 2 / ((1 / 4) ^ 2 * ‖!₂[(2 : ℝ), 16]‖ ^ 2) = 16 / 65 := by
  simp [sq_norm_firstFrequency_vec_and_sq_norm_vec]
  norm_num

/-- The angular argument of the cutoff at $`(3, 16)`, for $`\varepsilon = 1 / 4`, is
$`144 / 265 > 1 / 2`. -/
theorem angularArgument_three_sixteen :
    ‖firstFrequency !₂[3, 16]‖ ^ 2 / ((1 / 4) ^ 2 * ‖!₂[(3 : ℝ), 16]‖ ^ 2) = 144 / 265 := by
  simp [sq_norm_firstFrequency_vec_and_sq_norm_vec]
  norm_num

variable (χ : ConicCutoff) (φ : FrequencyCutoff (CoordinateSpace 2))

/-- With $`\varepsilon = 1 / 4` and $`R = 4`, the cutoff near the axis $`\xi_1 = 0` vanishes at
$`(2, 16)`. -/
theorem conicLiftCutoff_two_sixteen :
    conicLiftCutoff firstFrequency χ φ (1 / 4) 4 !₂[2, 16] = 0 := by
  refine (conicLiftCutoff_eventuallyEq_zero (by norm_num) (by norm_num) ?_ ?_).eq_of_nhds
  · rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]
    simp [sq_norm_firstFrequency_vec_and_sq_norm_vec]
    norm_num
  · simp [sq_norm_firstFrequency_vec_and_sq_norm_vec]
    norm_num

/-- With $`\varepsilon = 1 / 4` and $`R = 4`, the cutoff near the axis $`\xi_1 = 0` equals $`1` at
$`(3, 16)`. -/
theorem conicLiftCutoff_three_sixteen :
    conicLiftCutoff firstFrequency χ φ (1 / 4) 4 !₂[3, 16] = 1 := by
  refine conicLiftCutoff_eq_one_of_le (by norm_num) ?_
  simp [sq_norm_firstFrequency_vec_and_sq_norm_vec]
  norm_num

/-- The real numbers $`c(3, 16) (3 - 1)` and $`c(2, 16) \cdot 2` differ, where $`c` is the cutoff
near the axis $`\xi_1 = 0` with $`\varepsilon = 1 / 4` and $`R = 4`: by
{name}`conicLiftCutoff_three_sixteen` and {name}`conicLiftCutoff_two_sixteen` they are $`2` and
$`0`. They are the coefficients of $`e_{(2, 16)}` in the images of $`e_{(3, 16)}` under the
quantization of the cut-off symbol $`c(\xi) e^{-i x_1} (\xi_1 - 1)` of $`P^*` and under the formal
adjoint of the cut-off $`P`, respectively ({forward}`not_forall_inner_quantize_cutPSymbol_eq`). -/
theorem conicLiftCutoff_mul_ne_conicLiftCutoff_mul :
    conicLiftCutoff firstFrequency χ φ (1 / 4) 4 !₂[3, 16] * (3 - 1) ≠
      conicLiftCutoff firstFrequency χ φ (1 / 4) 4 !₂[2, 16] * 2 := by
  rw [conicLiftCutoff_three_sixteen, conicLiftCutoff_two_sixteen]
  norm_num

end Torus

/-! ### Identical cutoffs do not preserve formal adjunction -/

section ToroidalQuantization

open MeasureTheory _root_.UnitAddTorus TauCeti.UnitAddTorus
-- The scope `TauCeti.UnitAddTorus.Haar` makes the volume the Haar probability measure on each
-- circle factor, for which the `L²` statements of the quantization hold.
open scoped TauCeti.UnitAddTorus.Haar

/-- The inclusion `C(𝕋ᵈ, ℂ) → L²(𝕋ᵈ)`. -/
local notation "ι" => ContinuousMap.toLp (E := ℂ) 2 volume ℂ

/-! On the torus $`\mathbb{R}^2 / 2\pi\mathbb{Z}^2`, read as
$`\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2` through $`x \mapsto 2\pi x`, the operator
$`P = e^{i x_1} D_{x_1}` has the left symbol $`e^{i x_1} \xi_1`, and $`e^{i x_1}` is the Fourier
mode $`e_{e_1}` for $`e_1 = (1, 0)`. -/

/-- The left symbol $`e^{i x_1} \xi_1` of $`P = e^{i x_1} D_{x_1}` on the torus. -/
def pSymbol (k : Fin 2 → ℤ) : C(UnitAddTorus (Fin 2), ℂ) :=
  (k 0 : ℂ) • mFourier (Pi.single 0 1)

/-- The left symbol $`e^{-i x_1} (\xi_1 - 1)` of the formal adjoint
$`P^* = e^{-i x_1} (D_{x_1} - 1)` of $`P = e^{i x_1} D_{x_1}` ({forward}`inner_quantize_pSymbol`).
-/
def pAdjointSymbol (k : Fin 2 → ℤ) : C(UnitAddTorus (Fin 2), ℂ) :=
  ((k 0 : ℂ) - 1) • mFourier (-Pi.single 0 1)

/-- The left quantizations of $`e^{i x_1} \xi_1` and $`e^{-i x_1} (\xi_1 - 1)` are formally adjoint
on trigonometric polynomials. -/
theorem inner_quantize_pSymbol (u v : (Fin 2 → ℤ) →₀ ℂ) :
    ⟪ι (quantize pSymbol u), ι (quantize 1 v)⟫_ℂ =
      ⟪ι (quantize 1 u), ι (quantize pAdjointSymbol v)⟫_ℂ := by
  have hp : pSymbol = fun k ↦ (k 0 : ℂ) • mFourier (Pi.single 0 1) := by
    funext k; simp [pSymbol]
  have hq : pAdjointSymbol = fun k ↦
      starRingEnd ℂ (((k - Pi.single 0 1 : Fin 2 → ℤ) 0 : ℤ) : ℂ) • mFourier (-Pi.single 0 1) := by
    funext k; simp [pAdjointSymbol]
  rw [hp, hq]
  exact inner_quantize_smul_mFourier _ _ u v

variable (χ : ConicCutoff) (φ : FrequencyCutoff (CoordinateSpace 2))

/-- The cutoff $`c` near the axis $`\xi_1 = 0`, with $`\varepsilon = 1 / 4` and $`R = 4`, at the
integer frequency {lean}`k`. -/
def torusCutoff (k : Fin 2 → ℤ) : ℝ :=
  conicLiftCutoff firstFrequency χ φ (1 / 4) 4 (WithLp.toLp 2 fun i ↦ (k i : ℝ))

/-- At an integer frequency $`(a, b)` the cutoff is the cutoff at the real frequency $`(a, b)`. -/
theorem torusCutoff_vecCons (a b : ℤ) :
    torusCutoff χ φ ![a, b] = conicLiftCutoff firstFrequency χ φ (1 / 4) 4 !₂[(a : ℝ), b] := by
  rw [torusCutoff]
  congr 3
  ext i
  fin_cases i <;> simp

/-- At the integer frequency $`(2, 16)` the cutoff vanishes ({name}`conicLiftCutoff_two_sixteen`).
-/
theorem torusCutoff_two_sixteen : torusCutoff χ φ ![2, 16] = 0 := by
  simpa [torusCutoff_vecCons] using conicLiftCutoff_two_sixteen χ φ

/-- At the integer frequency $`(3, 16)` the cutoff equals $`1`
({name}`conicLiftCutoff_three_sixteen`). -/
theorem torusCutoff_three_sixteen : torusCutoff χ φ ![3, 16] = 1 := by
  simpa [torusCutoff_vecCons] using conicLiftCutoff_three_sixteen χ φ

/-- The cut-off symbol $`c(\xi) e^{i x_1} \xi_1` of $`P`. -/
def cutPSymbol (k : Fin 2 → ℤ) : C(UnitAddTorus (Fin 2), ℂ) :=
  (torusCutoff χ φ k : ℂ) • pSymbol k

/-- The cut-off symbol $`c(\xi) e^{-i x_1} (\xi_1 - 1)` of $`P^*`, with the same cutoff $`c` as
{name}`cutPSymbol`. -/
def cutPAdjointSymbol (k : Fin 2 → ℤ) : C(UnitAddTorus (Fin 2), ℂ) :=
  (torusCutoff χ φ k : ℂ) • pAdjointSymbol k

/-- The formal adjoint of the cut-off $`P` is the left quantization of
$`c(\xi - e_1) e^{-i x_1} (\xi_1 - 1)`: the cutoff is evaluated at the shifted frequency, not at
$`\xi` as in {name}`cutPAdjointSymbol`. -/
theorem inner_quantize_cutPSymbol (u v : (Fin 2 → ℤ) →₀ ℂ) :
    ⟪ι (quantize (cutPSymbol χ φ) u), ι (quantize 1 v)⟫_ℂ =
      ⟪ι (quantize 1 u),
        ι (quantize (fun k ↦ (torusCutoff χ φ (k - Pi.single 0 1) : ℂ) • pAdjointSymbol k)
          v)⟫_ℂ := by
  have hp : cutPSymbol χ φ =
      fun k ↦ ((torusCutoff χ φ k : ℂ) * (k 0 : ℂ)) • mFourier (Pi.single 0 1) := by
    funext k; simp [cutPSymbol, pSymbol, smul_smul]
  have hq : (fun k ↦ (torusCutoff χ φ (k - Pi.single 0 1) : ℂ) • pAdjointSymbol k) =
      fun k ↦ starRingEnd ℂ ((torusCutoff χ φ (k - Pi.single 0 1) : ℂ) *
        (((k - Pi.single 0 1 : Fin 2 → ℤ) 0 : ℤ) : ℂ)) • mFourier (-Pi.single 0 1) := by
    funext k; simp [pAdjointSymbol, smul_smul]
  rw [hp, hq]
  exact inner_quantize_smul_mFourier _ _ u v

/-- The cut-off $`P^*` sends the mode $`e_{(3, 16)}` to $`2 e_{(2, 16)}`, since $`c(3, 16) = 1`. -/
theorem quantize_cutPAdjointSymbol_single_three_sixteen :
    quantize (cutPAdjointSymbol χ φ) (Finsupp.single ![3, 16] 1) =
      (2 : ℂ) • mFourier ![2, 16] := by
  have hq : cutPAdjointSymbol χ φ = fun k ↦
      ((torusCutoff χ φ k : ℂ) * ((k 0 : ℂ) - 1)) • mFourier (-Pi.single 0 1) := by
    funext k; simp [cutPAdjointSymbol, pAdjointSymbol, smul_smul]
  have hk : -Pi.single 0 1 + ![3, 16] = (![2, 16] : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> simp
  rw [hq, quantize_smul_mFourier_single, hk, torusCutoff_three_sixteen]
  norm_num

/-- The cut-off $`P` kills the mode $`e_{(2, 16)}`, since $`c(2, 16) = 0`. -/
theorem quantize_cutPSymbol_single_two_sixteen :
    quantize (cutPSymbol χ φ) (Finsupp.single ![2, 16] 1) = 0 := by
  ext x
  simp [quantize_single, cutPSymbol, torusCutoff_two_sixteen]

/-- *Identical symbol cutoffs do not preserve formal adjunction.* Although $`P = e^{i x_1} D_{x_1}`
and $`P^* = e^{-i x_1} (D_{x_1} - 1)` are formally adjoint ({name}`inner_quantize_pSymbol`), cutting
both symbols off by the same cutoff $`c(\xi)` near the axis $`\xi_1 = 0`, with
$`\varepsilon = 1 / 4` and $`R = 4`, gives operators that are not: pairing the cut-off $`P` of
$`e_{(2, 16)}` with $`e_{(3, 16)}` gives $`c(2, 16) \cdot 2 = 0`, whereas pairing $`e_{(2, 16)}`
with the cut-off $`P^*` of $`e_{(3, 16)}` gives $`c(3, 16) (3 - 1) = 2`. -/
theorem not_forall_inner_quantize_cutPSymbol_eq :
    ¬ ∀ u v : (Fin 2 → ℤ) →₀ ℂ,
      ⟪ι (quantize (cutPSymbol χ φ) u), ι (quantize 1 v)⟫_ℂ =
        ⟪ι (quantize 1 u), ι (quantize (cutPAdjointSymbol χ φ) v)⟫_ℂ := by
  intro h
  have h₂ := h (Finsupp.single ![2, 16] 1) (Finsupp.single ![3, 16] 1)
  rw [quantize_cutPSymbol_single_two_sixteen,
    quantize_cutPAdjointSymbol_single_three_sixteen] at h₂
  simp only [quantize_one_single, one_smul, map_smul, map_zero, inner_zero_left,
    inner_smul_right, inner_toLp_mFourier, ↓reduceIte] at h₂
  norm_num at h₂

end ToroidalQuantization

/-! ### The dimension count behind the product formula -/

section Index

variable {V₀ V₁ W₀ W₁ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
  {A : V₀ →L[ℂ] V₁} {B : W₀ →L[ℂ] W₁}

/-- Kernels and cokernels of dimensions $`(2, 1)` and $`(3, 2)`, being of positive finite rank, are
finite-dimensional. -/
private theorem finiteDimensional_kers (hA₀ : finrank ℂ A.ker = 2)
    (hA₁ : finrank ℂ A.adjoint.ker = 1) (hB₀ : finrank ℂ B.ker = 3)
    (hB₁ : finrank ℂ B.adjoint.ker = 2) :
    FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ A.adjoint.ker ∧
      FiniteDimensional ℂ B.ker ∧ FiniteDimensional ℂ B.adjoint.ker :=
  ⟨Module.finite_of_finrank_pos (hA₀ ▸ two_pos), Module.finite_of_finrank_pos (hA₁ ▸ one_pos),
    Module.finite_of_finrank_pos (hB₀ ▸ three_pos), Module.finite_of_finrank_pos (hB₁ ▸ two_pos)⟩

/-- If the kernels and cokernels of {lean}`A` and {lean}`B` have dimensions $`(2, 1)` and $`(3, 2)`,
the kernel of their external product block has dimension $`2 \cdot 3 + 1 \cdot 2 = 8`. -/
theorem finrank_ker_externalProductBlockCompletion_eq_eight (hA₀ : finrank ℂ A.ker = 2)
    (hA₁ : finrank ℂ A.adjoint.ker = 1) (hB₀ : finrank ℂ B.ker = 3)
    (hB₁ : finrank ℂ B.adjoint.ker = 2) :
    finrank ℂ (externalProductBlockCompletion A B).ker = 8 := by
  obtain ⟨_, _, _, _⟩ := finiteDimensional_kers hA₀ hA₁ hB₀ hB₁
  rw [finrank_ker_externalProductBlockCompletion, hA₀, hA₁, hB₀, hB₁]

/-- If the kernels and cokernels of {lean}`A` and {lean}`B` have dimensions $`(2, 1)` and $`(3, 2)`,
the kernel of the adjoint of their external product block, its cokernel, has dimension
$`1 \cdot 3 + 2 \cdot 2 = 7`. -/
theorem finrank_ker_adjoint_externalProductBlockCompletion_eq_seven (hA₀ : finrank ℂ A.ker = 2)
    (hA₁ : finrank ℂ A.adjoint.ker = 1) (hB₀ : finrank ℂ B.ker = 3)
    (hB₁ : finrank ℂ B.adjoint.ker = 2) :
    finrank ℂ (externalProductBlockCompletion A B).adjoint.ker = 7 := by
  obtain ⟨_, _, _, _⟩ := finiteDimensional_kers hA₀ hA₁ hB₀ hB₁
  rw [finrank_ker_adjoint_externalProductBlockCompletion, hA₀, hA₁, hB₀, hB₁]

/-- If the kernels and cokernels of {lean}`A` and {lean}`B` have dimensions $`(2, 1)` and $`(3, 2)`,
their external product block has index $`8 - 7 = 1 = (2 - 1) (3 - 2)`. -/
theorem index_externalProductBlockCompletion_eq_one (hA : A.IsFredholm) (hB : B.IsFredholm)
    (hA₀ : finrank ℂ A.ker = 2) (hA₁ : finrank ℂ A.adjoint.ker = 1)
    (hB₀ : finrank ℂ B.ker = 3) (hB₁ : finrank ℂ B.adjoint.ker = 2) :
    (externalProductBlockCompletion A B).index = 1 := by
  have hclosed := isClosed_range_externalProductBlockCompletion hA.isClosed_range
    hB.isClosed_range
  rw [index_eq_finrank_sub, (cokerEquivKerAdjoint _ hclosed).toLinearEquiv.finrank_eq,
    finrank_ker_externalProductBlockCompletion_eq_eight hA₀ hA₁ hB₀ hB₁,
    finrank_ker_adjoint_externalProductBlockCompletion_eq_seven hA₀ hA₁ hB₀ hB₁]
  norm_num

/-- The zero maps $`\mathbb{C}^2 \to \mathbb{C}` and $`\mathbb{C}^3 \to \mathbb{C}^2` have kernels
and cokernels of dimensions $`(2, 1)` and $`(3, 2)`, so their external product block has index $`1`.
-/
theorem index_externalProductBlockCompletion_zero_zero :
    (externalProductBlockCompletion (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1))
      (0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2))).index = 1 :=
  index_externalProductBlockCompletion_eq_one (isFredholm_of_finiteDimensional _)
    (isFredholm_of_finiteDimensional _) (by rw [LinearMap.ker_eq_top.2 (by simp)]; simp)
    (by rw [map_zero, LinearMap.ker_eq_top.2 (by simp)]; simp)
    (by rw [LinearMap.ker_eq_top.2 (by simp)]; simp)
    (by rw [map_zero, LinearMap.ker_eq_top.2 (by simp)]; simp)

/-- The identity of $`\mathbb{C}` has index $`0`, so its external product block with any Fredholm
operator has index $`0`. -/
theorem index_externalProductBlockCompletion_id (hB : B.IsFredholm) :
    (externalProductBlockCompletion (ContinuousLinearMap.id ℂ ℂ) B).index = 0 := by
  rw [index_externalProductBlockCompletion IsFredholm.id hB, index_def]
  simp

end Index

end TauCeti.ProductIndexExample
