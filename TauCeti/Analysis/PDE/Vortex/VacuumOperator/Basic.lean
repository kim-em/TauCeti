/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import scripts.DocRoles

set_option doc.verso true

/-!
# The gauge-fixed vortex operator at the vacuum

The vortex equations on the plane, for an imaginary connection $`a` on the trivial line bundle and a
section $`\alpha`, are $`\bar\partial_a \alpha = 0` and $`{*}iF_a = (1 - |\alpha|^2) / 8`; the gauge
group acts by $`(a, \alpha) \mapsto (a - u^{-1} du, u \alpha)`. Identify the plane with
$`\mathbb{C}`, with coordinates $`z = s + i t`, and write $`\partial_1 = \partial_{1}` and
$`\partial_2 = \partial_{I}` for the coordinate derivatives. A first-order deformation of the vacuum
$`(0, 1)` is written $`a = i (b_1 \, ds + b_2 \, dt)` and $`\alpha = 1 + 2 p + 2 i q`, so that the
coefficient metric $`|b|^2 + |\delta\alpha|^2 / 4` becomes the Euclidean metric on
$`x = (b_1, b_2, p, q) \in \mathbb{R}^4`. In these coordinates the gauge-fixed linearization of the
vortex equations at the vacuum is the first-order operator $`L_0 x = (G, C, H_1, H_2)` with

* $`G = \partial_1 b_1 + \partial_2 b_2 + q / 2` (the formal adjoint of the infinitesimal gauge
  action),
* $`C = -\partial_1 b_2 + \partial_2 b_1 + p / 2` (the linearized curvature equation),
* $`H_1 = \partial_1 p - \partial_2 q - b_2 / 2` and $`H_2 = \partial_1 q + \partial_2 p + b_1 / 2`
  (the real and imaginary parts of the linearized $`\bar\partial_a \alpha`).

This file defines $`L_0` and its formal $`L^2` adjoint $`L_0^*` as continuous linear operators on
$`\mathbb{R}^4`-valued Schwartz fields on $`\mathbb{C}`. It proves the Weitzenböck identities
$`L_0^* L_0 = L_0 L_0^* = -\Delta + 1 / 4` and the energy identities
$`\|L_0 x\|_2^2 = \|L_0^* x\|_2^2 = \|\nabla x\|_2^2 + \|x\|_2^2 / 4`, for any additive Haar measure
on $`\mathbb{C}`, together with their consequences $`\|x\|_2 \le 2 \|L_0 x\|_2`,
$`\|x\|_2 \le 2 \|L_0^* x\|_2` and the injectivity of $`L_0` and $`L_0^*` on Schwartz fields.
Combined with the inverse $`(-\Delta + 1 / 4)^{-1}` of the shifted Laplacian
({name}`SchwartzMap.laplacianResolvent`), the Weitzenböck identities show that $`L_0` and $`L_0^*`
are continuous linear automorphisms of the space of Schwartz fields, with inverses
$`L_0^{-1} = L_0^* (-\Delta + 1 / 4)^{-1}` and $`(L_0^*)^{-1} = L_0 (-\Delta + 1 / 4)^{-1}`. Since
$`(-\Delta + 1 / 4)^{-1}` multiplies the Fourier transform by $`(4\pi^2 |\xi|^2 + 1 / 4)^{-1}`, the
factor $`4\pi^2` coming from Mathlib's normalization of the Fourier transform, $`L_0^{-1}` inverts
the symbol of $`L_0` as $`L_0(\xi)^* / (4\pi^2 |\xi|^2 + 1 / 4)`. Both inverses are bounded by $`2`
in $`L^2`, the gap $`1 / 2` of the vacuum. These are the vacuum inputs for the linear analysis of
vortices, whose exterior regions are modelled on the vacuum.

## Main declarations

* {forward}`TauCeti.Vortex.vacuumOperator`: the vacuum gauge-fixed operator $`L_0`, characterized by
  the component formulas {forward}`TauCeti.Vortex.vacuumOperator_apply_zero` through
  {forward}`TauCeti.Vortex.vacuumOperator_apply_three`.
* {forward}`TauCeti.Vortex.vacuumAdjoint`: its formal adjoint $`L_0^*`, characterized by
  {forward}`TauCeti.Vortex.vacuumAdjoint_apply_zero` through
  {forward}`TauCeti.Vortex.vacuumAdjoint_apply_three`.
* {forward}`TauCeti.Vortex.integral_inner_vacuumOperator` and
  {forward}`TauCeti.Vortex.integral_inner_vacuumAdjoint`:
  $`\int \langle L_0 x, y \rangle = \int \langle x, L_0^* y \rangle` and
  $`\int \langle L_0^* x, y \rangle = \int \langle x, L_0 y \rangle`.
* {forward}`TauCeti.Vortex.vacuumAdjoint_vacuumOperator` and
  {forward}`TauCeti.Vortex.vacuumOperator_vacuumAdjoint`: $`L_0^* L_0 = -\Delta + 1 / 4` and
  $`L_0 L_0^* = -\Delta + 1 / 4`.
* {forward}`TauCeti.Vortex.integral_norm_sq_vacuumOperator`:
  $`\|L_0 x\|_2^2 = \|\partial_1 x\|_2^2 + \|\partial_2 x\|_2^2 + \|x\|_2^2 / 4`, and
  {forward}`TauCeti.Vortex.integral_norm_sq_vacuumAdjoint`: the same identity for $`L_0^*`.
* {forward}`TauCeti.Vortex.integral_norm_sq_le_four_mul_integral_norm_sq_vacuumOperator` and
  {forward}`TauCeti.Vortex.vacuumOperator_injective`: the resulting lower bound, and triviality of
  the kernel on Schwartz fields. Their analogues for $`L_0^*` are
  {forward}`TauCeti.Vortex.integral_norm_sq_le_four_mul_integral_norm_sq_vacuumAdjoint` and
  {forward}`TauCeti.Vortex.vacuumAdjoint_injective`.
* {forward}`TauCeti.Vortex.vacuumOperatorEquiv` and {forward}`TauCeti.Vortex.vacuumAdjointEquiv`:
  $`L_0` and $`L_0^*` as continuous linear automorphisms of the Schwartz fields, with inverses given
  by {forward}`TauCeti.Vortex.vacuumOperatorEquiv_symm_apply` and
  {forward}`TauCeti.Vortex.vacuumAdjointEquiv_symm_apply`.
* {forward}`TauCeti.Vortex.integral_norm_sq_vacuumOperatorEquiv_symm_le` and
  {forward}`TauCeti.Vortex.integral_norm_sq_vacuumAdjointEquiv_symm_le`:
  $`\|L_0^{-1} y\|_2 \le 2 \|y\|_2` and $`\|(L_0^*)^{-1} y\|_2 \le 2 \|y\|_2`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845--918.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open scoped SchwartzMap LineDeriv Laplacian RealInnerProductSpace
open Complex Matrix MeasureTheory SchwartzMap

/-- The coefficient matrix of $`\partial_1` in the vacuum operator, in the coordinates
$`(b_1, b_2, p, q)`.
-/
private def coeffOne : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The coefficient matrix of $`\partial_2` in the vacuum operator. -/
private def coeffI : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The zeroth-order coefficient matrix of the vacuum operator. -/
private def coeffZero : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1 / 2; 0, 0, 1 / 2, 0; 0, -1 / 2, 0, 0; 1 / 2, 0, 0, 0]

/-- The constant-coefficient operator $`A_1 \partial_1 + A_2 \partial_2 + B` on
$`\mathbb{R}^4`-valued Schwartz fields.
-/
private def firstOrder (A₁ A₂ B : Matrix (Fin 4) (Fin 4) ℝ) :
    𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) →L[ℝ] 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  (postcompCLM (toEuclideanCLM (𝕜 := ℝ) A₁)).comp
      (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) (1 : ℂ)) +
    (postcompCLM (toEuclideanCLM (𝕜 := ℝ) A₂)).comp
      (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) I) +
    postcompCLM (toEuclideanCLM (𝕜 := ℝ) B)

private theorem firstOrder_apply (A₁ A₂ B : Matrix (Fin 4) (Fin 4) ℝ)
    (x : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) (z : ℂ) :
    firstOrder A₁ A₂ B x z = toEuclideanCLM (𝕜 := ℝ) A₁ (∂_{(1 : ℂ)} x z) +
      toEuclideanCLM (𝕜 := ℝ) A₂ (∂_{I} x z) + toEuclideanCLM (𝕜 := ℝ) B (x z) := by
  simp [firstOrder]

/-- The gauge-fixed vortex operator $`L_0` at the vacuum, acting on deformations
$`x = (b_1, b_2, p, q)` and producing $`(G, C, H_1, H_2)`, where $`G` is the gauge-fixing condition,
$`C` the linearized curvature equation and $`(H_1, H_2)` the linearized $`\bar\partial_a \alpha`;
see the component formulas {forward}`vacuumOperator_apply_zero` through
{forward}`vacuumOperator_apply_three`. -/
def vacuumOperator : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) →L[ℝ] 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  firstOrder coeffOne coeffI coeffZero

/-- The formal $`L^2` adjoint $`L_0^*` of the vacuum operator, with respect to the Euclidean metrics
on the coordinates $`(b_1, b_2, p, q)` and $`(G, C, H_1, H_2)`; see
{forward}`integral_inner_vacuumOperator` and the component formulas
{forward}`vacuumAdjoint_apply_zero` through {forward}`vacuumAdjoint_apply_three`. -/
def vacuumAdjoint : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) →L[ℝ] 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  firstOrder (-coeffOneᵀ) (-coeffIᵀ) coeffZeroᵀ

variable (x y : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) (z : ℂ)

/-- The gauge component $`G = \partial_1 b_1 + \partial_2 b_2 + q / 2` of $`L_0`. -/
@[simp]
theorem vacuumOperator_apply_zero :
    vacuumOperator x z 0 = ∂_{(1 : ℂ)} x z 0 + ∂_{I} x z 1 + x z 3 / 2 := by
  simp [vacuumOperator, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The curvature component $`C = \partial_2 b_1 - \partial_1 b_2 + p / 2` of $`L_0`. -/
@[simp]
theorem vacuumOperator_apply_one :
    vacuumOperator x z 1 = ∂_{I} x z 0 - ∂_{(1 : ℂ)} x z 1 + x z 2 / 2 := by
  simp [vacuumOperator, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The first $`\bar\partial` component $`H_1 = \partial_1 p - \partial_2 q - b_2 / 2` of $`L_0`. -/
@[simp]
theorem vacuumOperator_apply_two :
    vacuumOperator x z 2 = ∂_{(1 : ℂ)} x z 2 - ∂_{I} x z 3 - x z 1 / 2 := by
  simp [vacuumOperator, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The second $`\bar\partial` component $`H_2 = \partial_2 p + \partial_1 q + b_1 / 2` of $`L_0`.
-/
@[simp]
theorem vacuumOperator_apply_three :
    vacuumOperator x z 3 = ∂_{I} x z 2 + ∂_{(1 : ℂ)} x z 3 + x z 0 / 2 := by
  simp [vacuumOperator, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The $`b_1` component $`-\partial_1 G - \partial_2 C + H_2 / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem vacuumAdjoint_apply_zero :
    vacuumAdjoint y z 0 = -∂_{(1 : ℂ)} y z 0 - ∂_{I} y z 1 + y z 3 / 2 := by
  simp [vacuumAdjoint, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The $`b_2` component $`-\partial_2 G + \partial_1 C - H_1 / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem vacuumAdjoint_apply_one :
    vacuumAdjoint y z 1 = -∂_{I} y z 0 + ∂_{(1 : ℂ)} y z 1 - y z 2 / 2 := by
  simp [vacuumAdjoint, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The $`p` component $`-\partial_1 H_1 - \partial_2 H_2 + C / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem vacuumAdjoint_apply_two :
    vacuumAdjoint y z 2 = -∂_{(1 : ℂ)} y z 2 - ∂_{I} y z 3 + y z 1 / 2 := by
  simp [vacuumAdjoint, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The $`q` component $`\partial_2 H_1 - \partial_1 H_2 + G / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem vacuumAdjoint_apply_three :
    vacuumAdjoint y z 3 = ∂_{I} y z 2 - ∂_{(1 : ℂ)} y z 3 + y z 0 / 2 := by
  simp [vacuumAdjoint, firstOrder_apply, coeffOne, coeffI, coeffZero, mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

private theorem lineDerivOp_firstOrder (A₁ A₂ B : Matrix (Fin 4) (Fin 4) ℝ) (v : ℂ)
    (x : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) :
    ∂_{v} (firstOrder A₁ A₂ B x) = firstOrder A₁ A₂ B (∂_{v} x) := by
  simp only [firstOrder, _root_.add_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply, LineDeriv.lineDerivOp_add, lineDerivOp_postcompCLM]
  rw [x.lineDerivOp_comm v, x.lineDerivOp_comm v]

/-- The vacuum operator has constant coefficients, so it commutes with directional
differentiation. -/
@[simp]
theorem lineDerivOp_vacuumOperator (v : ℂ) :
    ∂_{v} (vacuumOperator x) = vacuumOperator (∂_{v} x) :=
  lineDerivOp_firstOrder _ _ _ v x

/-- The formal adjoint has constant coefficients, so it commutes with directional
differentiation. -/
@[simp]
theorem lineDerivOp_vacuumAdjoint (v : ℂ) :
    ∂_{v} (vacuumAdjoint y) = vacuumAdjoint (∂_{v} y) :=
  lineDerivOp_firstOrder _ _ _ v y

/-- *The Weitzenböck identity at the vacuum*: $`L_0^* L_0 = -\Delta + 1 / 4`. -/
theorem vacuumAdjoint_vacuumOperator :
    vacuumAdjoint (vacuumOperator x) = -Δ x + (1 / 4 : ℝ) • x := by
  have hc := x.lineDerivOp_comm I 1
  ext z i
  fin_cases i <;>
  · simp [lineDerivOp_vacuumOperator, laplacian_eq_lineDerivOp_one_I, hc]
    ring

/-- The reverse Weitzenböck identity at the vacuum: $`L_0 L_0^* = -\Delta + 1 / 4`. -/
theorem vacuumOperator_vacuumAdjoint :
    vacuumOperator (vacuumAdjoint y) = -Δ y + (1 / 4 : ℝ) • y := by
  have hc := y.lineDerivOp_comm I 1
  ext z i
  fin_cases i <;>
  · simp [lineDerivOp_vacuumAdjoint, laplacian_eq_lineDerivOp_one_I, hc]
    ring

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

private theorem integral_inner_firstOrder (A₁ A₂ B : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ z, ⟪firstOrder A₁ A₂ B x z, y z⟫ ∂μ = ∫ z, ⟪x z, firstOrder (-A₁ᵀ) (-A₂ᵀ) Bᵀ y z⟫ ∂μ := by
  have hT (A : Matrix (Fin 4) (Fin 4) ℝ) (a b : EuclideanSpace ℝ (Fin 4)) :
      ⟪toEuclideanCLM (𝕜 := ℝ) A a, b⟫ = ⟪a, toEuclideanCLM (𝕜 := ℝ) Aᵀ b⟫ := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hint (M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (f g : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) : Integrable (fun z ↦ ⟪M (f z), g z⟫) μ := by
    simpa only [postcompCLM_apply] using integrable_inner (postcompCLM M f) g
  have hint' (M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (f g : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) : Integrable (fun z ↦ ⟪f z, M (g z)⟫) μ := by
    simpa only [real_inner_comm (f _)] using hint M g f
  have hD (A : Matrix (Fin 4) (Fin 4) ℝ) (v : ℂ) :
      ∫ z, ⟪toEuclideanCLM (𝕜 := ℝ) A (∂_{v} x z), y z⟫ ∂μ =
        ∫ z, ⟪x z, toEuclideanCLM (𝕜 := ℝ) (-Aᵀ) (∂_{v} y z)⟫ ∂μ := by
    have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := μ) y x
      ((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (toEuclideanCLM (𝕜 := ℝ) A)) v
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply] at h
    calc ∫ z, ⟪toEuclideanCLM (𝕜 := ℝ) A (∂_{v} x z), y z⟫ ∂μ
        = ∫ z, ⟪y z, toEuclideanCLM (𝕜 := ℝ) A (∂_{v} x z)⟫ ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
      _ = -∫ z, ⟪∂_{v} y z, toEuclideanCLM (𝕜 := ℝ) A (x z)⟫ ∂μ := h
      _ = ∫ z, ⟪x z, toEuclideanCLM (𝕜 := ℝ) (-Aᵀ) (∂_{v} y z)⟫ ∂μ := by
          simp_rw [map_neg, _root_.neg_apply, inner_neg_right, integral_neg, ← hT,
            real_inner_comm (∂_{v} y _)]
  simp only [firstOrder_apply, inner_add_left, inner_add_right]
  rw [integral_add, integral_add, integral_add, integral_add, hD, hD]
  · simp_rw [hT]
  -- the remaining goals are the integrability of the split integrands
  · exact hint' _ _ _
  · exact hint' _ _ _
  · exact (hint' _ _ _).add (hint' _ _ _)
  · exact hint' _ _ _
  · exact hint _ _ _
  · exact hint _ _ _
  · exact (hint _ _ _).add (hint _ _ _)
  · exact hint _ _ _

/-- {name}`vacuumAdjoint` is the formal $`L^2` adjoint of {name}`vacuumOperator`:
$`\int \langle L_0 x, y \rangle = \int \langle x, L_0^* y \rangle` for Schwartz fields {lean}`x` and
{lean}`y`. -/
theorem integral_inner_vacuumOperator :
    ∫ z, ⟪vacuumOperator x z, y z⟫ ∂μ = ∫ z, ⟪x z, vacuumAdjoint y z⟫ ∂μ :=
  integral_inner_firstOrder x y _ _ _

/-- {name}`vacuumOperator` is the formal $`L^2` adjoint of {name}`vacuumAdjoint`:
$`\int \langle L_0^* x, y \rangle = \int \langle x, L_0 y \rangle` for Schwartz fields {lean}`x` and
{lean}`y`. -/
theorem integral_inner_vacuumAdjoint :
    ∫ z, ⟪vacuumAdjoint x z, y z⟫ ∂μ = ∫ z, ⟪x z, vacuumOperator y z⟫ ∂μ := by
  have h₁ (z : ℂ) : ⟪vacuumAdjoint x z, y z⟫ = ⟪y z, vacuumAdjoint x z⟫ := real_inner_comm _ _
  have h₂ (z : ℂ) : ⟪x z, vacuumOperator y z⟫ = ⟪vacuumOperator y z, x z⟫ := real_inner_comm _ _
  simp_rw [h₁, h₂]
  exact (integral_inner_vacuumOperator y x).symm

/-- *The vacuum energy identity*: $`\|L_0 x\|_2^2 = \|\nabla x\|_2^2 + \|x\|_2^2 / 4`, where
$`\|\nabla x\|_2^2` is the sum of the squared $`L^2` norms of the two coordinate derivatives
$`\partial_1 x` and $`\partial_2 x`. -/
theorem integral_norm_sq_vacuumOperator :
    ∫ z, ‖vacuumOperator x z‖ ^ 2 ∂μ =
      (∫ z, ‖∂_{(1 : ℂ)} x z‖ ^ 2 ∂μ) + (∫ z, ‖∂_{I} x z‖ ^ 2 ∂μ) + 1 / 4 * ∫ z, ‖x z‖ ^ 2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq (vacuumOperator x _)]
  rw [integral_inner_vacuumOperator, vacuumAdjoint_vacuumOperator,
    integral_inner_neg_laplacian_add_smul_self orthonormalBasisOneI, Fin.sum_univ_two]
  simp

/-- The energy identity for the adjoint: $`\|L_0^* x\|_2^2 = \|\nabla x\|_2^2 + \|x\|_2^2 / 4`. -/
theorem integral_norm_sq_vacuumAdjoint :
    ∫ z, ‖vacuumAdjoint x z‖ ^ 2 ∂μ =
      (∫ z, ‖∂_{(1 : ℂ)} x z‖ ^ 2 ∂μ) + (∫ z, ‖∂_{I} x z‖ ^ 2 ∂μ) + 1 / 4 * ∫ z, ‖x z‖ ^ 2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq (vacuumAdjoint x _)]
  rw [integral_inner_vacuumAdjoint, vacuumOperator_vacuumAdjoint,
    integral_inner_neg_laplacian_add_smul_self orthonormalBasisOneI, Fin.sum_univ_two]
  simp

/-- *The vacuum lower bound*: $`\|x\|_2^2 \le 4 \|L_0 x\|_2^2`, that is,
$`\|x\|_2 \le 2 \|L_0 x\|_2`. -/
theorem integral_norm_sq_le_four_mul_integral_norm_sq_vacuumOperator :
    ∫ z, ‖x z‖ ^ 2 ∂μ ≤ 4 * ∫ z, ‖vacuumOperator x z‖ ^ 2 ∂μ := by
  have h₁ : 0 ≤ ∫ z, ‖∂_{(1 : ℂ)} x z‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have h₂ : 0 ≤ ∫ z, ‖∂_{I} x z‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [integral_norm_sq_vacuumOperator]
  linarith

/-- The lower bound for the adjoint: $`\|x\|_2^2 \le 4 \|L_0^* x\|_2^2`, that is,
$`\|x\|_2 \le 2 \|L_0^* x\|_2`. -/
theorem integral_norm_sq_le_four_mul_integral_norm_sq_vacuumAdjoint :
    ∫ z, ‖x z‖ ^ 2 ∂μ ≤ 4 * ∫ z, ‖vacuumAdjoint x z‖ ^ 2 ∂μ := by
  have h₁ : 0 ≤ ∫ z, ‖∂_{(1 : ℂ)} x z‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have h₂ : 0 ≤ ∫ z, ‖∂_{I} x z‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [integral_norm_sq_vacuumAdjoint]
  linarith

/-- The vacuum operator has trivial kernel on Schwartz fields. -/
theorem vacuumOperator_injective : Function.Injective vacuumOperator := by
  refine (injective_iff_map_eq_zero vacuumOperator).2 fun x hx ↦
    (integral_norm_sq_eq_zero_iff (μ := volume)).1 <|
      le_antisymm ?_ (integral_nonneg fun _ ↦ by positivity)
  simpa [hx] using integral_norm_sq_le_four_mul_integral_norm_sq_vacuumOperator (μ := volume) x

/-- The adjoint of the vacuum operator has trivial kernel on Schwartz fields. -/
theorem vacuumAdjoint_injective : Function.Injective vacuumAdjoint := by
  refine (injective_iff_map_eq_zero vacuumAdjoint).2 fun x hx ↦
    (integral_norm_sq_eq_zero_iff (μ := volume)).1 <|
      le_antisymm ?_ (integral_nonneg fun _ ↦ by positivity)
  simpa [hx] using integral_norm_sq_le_four_mul_integral_norm_sq_vacuumAdjoint (μ := volume) x

/-! ### The inverses of the vacuum operator and its adjoint -/

private theorem vacuumOperator_vacuumAdjoint_laplacianResolvent :
    vacuumOperator (vacuumAdjoint (laplacianResolvent (1 / 4) y)) = y := by
  rw [vacuumOperator_vacuumAdjoint, neg_laplacian_laplacianResolvent_add_smul (by norm_num)]

private theorem vacuumAdjoint_vacuumOperator_laplacianResolvent :
    vacuumAdjoint (vacuumOperator (laplacianResolvent (1 / 4) y)) = y := by
  rw [vacuumAdjoint_vacuumOperator, neg_laplacian_laplacianResolvent_add_smul (by norm_num)]

/-- *The vacuum operator is invertible*: $`L_0` as a continuous linear automorphism of the Schwartz
fields. Its inverse is $`L_0^{-1} = L_0^* (-\Delta + 1 / 4)^{-1}`
({forward}`vacuumOperatorEquiv_symm_apply`). Since $`(-\Delta + 1 / 4)^{-1}` multiplies the Fourier
transform by $`(4\pi^2 |\xi|^2 + 1 / 4)^{-1}`, this inverts the symbol of $`L_0` as
$`L_0(\xi)^* / (4\pi^2 |\xi|^2 + 1 / 4)`. -/
def vacuumOperatorEquiv : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) ≃L[ℝ] 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  .ofContinuousLinearMap vacuumOperator (vacuumAdjoint ∘L laplacianResolvent (1 / 4))
    (ContinuousLinearMap.ext fun y ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        vacuumOperator_vacuumAdjoint_laplacianResolvent, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun x ↦ vacuumOperator_injective <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        vacuumOperator_vacuumAdjoint_laplacianResolvent, ContinuousLinearMap.id_apply])

/-- *The adjoint of the vacuum operator is invertible*: $`L_0^*` as a continuous linear automorphism
of the Schwartz fields. Its inverse is $`(L_0^*)^{-1} = L_0 (-\Delta + 1 / 4)^{-1}`
({forward}`vacuumAdjointEquiv_symm_apply`). -/
def vacuumAdjointEquiv : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) ≃L[ℝ] 𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  .ofContinuousLinearMap vacuumAdjoint (vacuumOperator ∘L laplacianResolvent (1 / 4))
    (ContinuousLinearMap.ext fun y ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        vacuumAdjoint_vacuumOperator_laplacianResolvent, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun x ↦ vacuumAdjoint_injective <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        vacuumAdjoint_vacuumOperator_laplacianResolvent, ContinuousLinearMap.id_apply])

@[simp]
theorem coe_vacuumOperatorEquiv : ⇑vacuumOperatorEquiv = vacuumOperator :=
  (rfl)

@[simp]
theorem coe_vacuumAdjointEquiv : ⇑vacuumAdjointEquiv = vacuumAdjoint :=
  (rfl)

/-- The inverse of the vacuum operator is $`L_0^{-1} = L_0^* (-\Delta + 1 / 4)^{-1}`. -/
theorem vacuumOperatorEquiv_symm_apply :
    vacuumOperatorEquiv.symm y = vacuumAdjoint (laplacianResolvent (1 / 4) y) :=
  (rfl)

/-- The inverse of the adjoint of the vacuum operator is
$`(L_0^*)^{-1} = L_0 (-\Delta + 1 / 4)^{-1}`. -/
theorem vacuumAdjointEquiv_symm_apply :
    vacuumAdjointEquiv.symm y = vacuumOperator (laplacianResolvent (1 / 4) y) :=
  (rfl)

@[simp]
theorem vacuumOperator_vacuumOperatorEquiv_symm : vacuumOperator (vacuumOperatorEquiv.symm y) = y :=
  vacuumOperatorEquiv.apply_symm_apply y

@[simp]
theorem vacuumOperatorEquiv_symm_vacuumOperator : vacuumOperatorEquiv.symm (vacuumOperator x) = x :=
  vacuumOperatorEquiv.symm_apply_apply x

@[simp]
theorem vacuumAdjoint_vacuumAdjointEquiv_symm : vacuumAdjoint (vacuumAdjointEquiv.symm y) = y :=
  vacuumAdjointEquiv.apply_symm_apply y

@[simp]
theorem vacuumAdjointEquiv_symm_vacuumAdjoint : vacuumAdjointEquiv.symm (vacuumAdjoint x) = x :=
  vacuumAdjointEquiv.symm_apply_apply x

/-- *The vacuum gap for the inverse*: $`\|L_0^{-1} y\|_2^2 \le 4 \|y\|_2^2`, that is,
$`\|L_0^{-1} y\|_2 \le 2 \|y\|_2`. -/
theorem integral_norm_sq_vacuumOperatorEquiv_symm_le :
    ∫ z, ‖vacuumOperatorEquiv.symm y z‖ ^ 2 ∂μ ≤ 4 * ∫ z, ‖y z‖ ^ 2 ∂μ := by
  simpa using integral_norm_sq_le_four_mul_integral_norm_sq_vacuumOperator (μ := μ)
    (vacuumOperatorEquiv.symm y)

/-- The vacuum gap for the inverse of the adjoint: $`\|(L_0^*)^{-1} y\|_2 \le 2 \|y\|_2`. -/
theorem integral_norm_sq_vacuumAdjointEquiv_symm_le :
    ∫ z, ‖vacuumAdjointEquiv.symm y z‖ ^ 2 ∂μ ≤ 4 * ∫ z, ‖y z‖ ^ 2 ∂μ := by
  simpa using integral_norm_sq_le_four_mul_integral_norm_sq_vacuumAdjoint (μ := μ)
    (vacuumAdjointEquiv.symm y)

end TauCeti.Vortex
