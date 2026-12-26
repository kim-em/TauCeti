/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Complex
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of $`\operatorname{GL}^+(2, \mathbb{R})` on $`\mathbb{C}` is continuous

The image of a point of $`\mathbb{C}` under the action of
$`T \in \operatorname{GL}^+(2, \mathbb{R})` ({name}`Matrix.GLPos.toComplexEnd`) depends continuously
on $`T`, and a map into $`\operatorname{GL}^+(2, \mathbb{R})` is continuous when the images of $`1`
and $`i` are. Writing the action of $`T` as $`z \mapsto a(z + \mu \operatorname{conj}(z))`, the
coefficients $`(a, \mu)` identify $`\operatorname{GL}^+(2, \mathbb{R})` with
$`\mathbb{C}^\times \times \mathbb{D}`, where $`\mathbb{C}^\times` stands for the subtype
{lean}`{z : ℂ // z ≠ 0}` and $`\mathbb{D}` for the open unit disc {lean}`Metric.ball (0 : ℂ) 1`.

## Main definitions

* {forward}`Matrix.GLPos.coeffHomeomorph`:
  $`\operatorname{GL}^+(2, \mathbb{R}) \simeq_t \mathbb{C}^\times \times \mathbb{D}`, from the
  coefficients {name}`LinearMap.complexCoeff` and {name}`LinearMap.beltramiCoeff` of the action on
  $`\mathbb{C}`.

## Main statements

* {forward}`Matrix.GLPos.continuous_toComplexEnd_apply`: the image of a fixed $`z` depends
  continuously on $`T`.
* {forward}`Matrix.GLPos.continuous_of_continuous_toComplexEnd_apply`: a map into
  $`\operatorname{GL}^+(2, \mathbb{R})` is continuous when the images of $`1` and $`i` are.
* {forward}`Continuous.complexCoeff_toComplexEnd`, {forward}`Continuous.conjCoeff_toComplexEnd`,
  {forward}`Continuous.beltramiCoeff_toComplexEnd`: the coefficients of the action depend
  continuously on $`T`.
-/

public section

noncomputable section

open Complex

namespace Matrix.GLPos

/-- The image of a fixed {lean}`z` under the action of $`T \in \operatorname{GL}^+(2, \mathbb{R})`
on $`\mathbb{C}` depends continuously on $`T`. -/
@[continuity, fun_prop]
theorem continuous_toComplexEnd_apply (z : ℂ) :
    Continuous fun T : GLPos (Fin 2) ℝ ↦ toComplexEnd T z := by
  simp_rw [toComplexEnd_def]
  exact ((LinearMap.applyₗ z).comp (toLin Complex.basisOneI Complex.basisOneI).toLinearMap
    |>.continuous_of_finiteDimensional).comp isOpenEmbedding_coe_matrix.continuous

/-- A map into $`\operatorname{GL}^+(2, \mathbb{R})` is continuous when the images of $`1` and $`i`
under the action on $`\mathbb{C}` depend continuously on the point. -/
theorem continuous_of_continuous_toComplexEnd_apply {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (h1 : Continuous fun x ↦ toComplexEnd (f x) 1)
    (hI : Continuous fun x ↦ toComplexEnd (f x) I) : Continuous f := by
  refine isOpenEmbedding_coe_matrix.isEmbedding.continuous_iff.2 ?_
  have h (x : X) : ((f x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (toComplexEnd (f x)) := by
    rw [toComplexEnd_def, LinearMap.toMatrix_toLin]
  simp_rw [Function.comp_def, h]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  -- Entry `(i, j)` is coordinate `i` of the image of `![1, I] j`; `![x, y] k` reduces by `rfl`.
  fin_cases i <;> fin_cases j
  · exact continuous_re.comp' h1 -- entry `(0, 0)`: `(L 1).re`
  · exact continuous_re.comp' hI -- entry `(0, 1)`: `(L I).re`
  · exact continuous_im.comp' h1 -- entry `(1, 0)`: `(L 1).im`
  · exact continuous_im.comp' hI -- entry `(1, 1)`: `(L I).im`

/-- The coefficient $`a` of $`T(z) = a z + b \operatorname{conj}(z)` depends continuously on $`T`.
-/
@[continuity, fun_prop]
theorem _root_.Continuous.complexCoeff_toComplexEnd {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (hf : Continuous f) :
    Continuous fun x ↦ LinearMap.complexCoeff (toComplexEnd (f x)) := by
  simp_rw [LinearMap.complexCoeff_def]
  fun_prop

/-- The coefficient $`b` of $`T(z) = a z + b \operatorname{conj}(z)` depends continuously on $`T`.
-/
@[continuity, fun_prop]
theorem _root_.Continuous.conjCoeff_toComplexEnd {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (hf : Continuous f) :
    Continuous fun x ↦ LinearMap.conjCoeff (toComplexEnd (f x)) := by
  simp_rw [LinearMap.conjCoeff_def]
  fun_prop

/-- The Beltrami coefficient $`b / a` of $`T(z) = a z + b \operatorname{conj}(z)` depends
continuously on $`T`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.beltramiCoeff_toComplexEnd {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (hf : Continuous f) :
    Continuous fun x ↦
      LinearMap.beltramiCoeff (toComplexEnd (f x)) (det_toComplexEnd_pos (f x)) := by
  refine continuous_induced_rng.2 ?_
  simp_rw [Function.comp_def, LinearMap.beltramiCoeff_def]
  exact hf.conjCoeff_toComplexEnd.div₀ hf.complexCoeff_toComplexEnd
    fun x ↦ LinearMap.complexCoeff_ne_zero (det_toComplexEnd_pos (f x))

/-- $`\operatorname{GL}^+(2, \mathbb{R})` through the coefficients $`(a, \mu)` of
$`T(z) = a(z + \mu \operatorname{conj}(z))`: a homeomorphism onto the pairs of a nonzero $`a` and a
$`\mu` in the open unit disc. -/
def coeffHomeomorph : GLPos (Fin 2) ℝ ≃ₜ {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1 where
  toFun T := (⟨LinearMap.complexCoeff (toComplexEnd T),
      LinearMap.complexCoeff_ne_zero (det_toComplexEnd_pos T)⟩,
    LinearMap.beltramiCoeff _ (det_toComplexEnd_pos T))
  invFun p := ofComplexEnd _
    (TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos p.1.property (mem_ball_zero_iff.1 p.2.property))
  left_inv T := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    -- The action of `(a, μ)` on `ℂ` is `z ↦ a z + a μ conj z`, continuous in `(a, μ)`.
    have h (z : ℂ) : Continuous fun p : {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1 ↦
        toComplexEnd (ofComplexEnd _ (TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos p.1.property
          (mem_ball_zero_iff.1 p.2.property))) z := by
      simp_rw [toComplexEnd_ofComplexEnd, LinearMap.mul_mul_wirtingerPartsCLM_one,
        ContinuousLinearMap.coe_coe]
      exact (Continuous.wirtingerPartsCLM (by fun_prop) (by fun_prop)).clm_apply continuous_const
    exact continuous_of_continuous_toComplexEnd_apply (h 1) (h I)

@[simp]
theorem coeffHomeomorph_apply (T : GLPos (Fin 2) ℝ) :
    coeffHomeomorph T =
      (⟨LinearMap.complexCoeff (toComplexEnd T),
          LinearMap.complexCoeff_ne_zero (det_toComplexEnd_pos T)⟩,
        LinearMap.beltramiCoeff _ (det_toComplexEnd_pos T)) :=
  (rfl)

@[simp]
theorem coeffHomeomorph_symm_apply (p : {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1) :
    coeffHomeomorph.symm p =
      ofComplexEnd _ (TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos p.1.property
        (mem_ball_zero_iff.1 p.2.property)) :=
  (rfl)

end Matrix.GLPos
