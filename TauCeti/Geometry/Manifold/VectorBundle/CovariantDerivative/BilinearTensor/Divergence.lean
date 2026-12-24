/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence of a field of bilinear forms

Let $`\nabla` be a connection on the tangent bundle of a Riemannian manifold and let $`b` be a field
of bilinear forms on the tangent spaces. The divergence of $`b` is the field of covectors

$`(\operatorname{div} b)(w) = \sum_i (\nabla_{e_i} b)(e_i, w)`,

the contraction of the differentiation slot of $`\nabla b`
({name}`CovariantDerivative.derivBilinearTensor`) against its first argument, for any orthonormal
basis $`e_i` of the tangent space. In index notation $`(\operatorname{div} b)_j = \nabla^i b_{ij}`.
For a symmetric field $`b` the choice of the contracted argument does not matter. Divergences of
symmetric two-tensors appear in the contracted second Bianchi identity
$`2 \operatorname{div} \operatorname{Ric} = d \operatorname{Scal}` and, applied twice, in the first
variation of scalar curvature.

## Main definitions and results

* {forward}`CovariantDerivative.divergenceBilinearTensor`: the divergence of a field of bilinear
  forms.
* {forward}`CovariantDerivative.divergenceBilinearTensor_apply_eq_sum`: its values in an orthonormal
  basis.
* {forward}`CovariantDerivative.divergenceBilinearTensor_congr`: the divergence depends only on the
  connection on differentiable vector fields.
* {forward}`CovariantDerivative.divergenceBilinearTensor_const_smul`: homogeneity.
* {forward}`CovariantDerivative.divergenceBilinearTensor_eq_zero_of_derivBilinearTensor_eq_zero`:
  the divergence vanishes where the field is parallel.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Ch. 5 and 7.
* P. Topping, _Lectures on the Ricci Flow_, LMS Lecture Note Series 325, CUP (2006), Section 2.1.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}

/-- The *divergence of a field of bilinear forms* {lean}`b` at {lean}`x`: the covector
$`w \mapsto \operatorname{tr}_g ((u, v) \mapsto (\nabla_v b)(u, w))`, contracting the direction of
differentiation against the first argument of {lean}`b`. Its value in an orthonormal basis is
{forward}`CovariantDerivative.divergenceBilinearTensor_apply_eq_sum`. -/
def divergenceBilinearTensor (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.BilinMap.metricTrace <| ContinuousLinearMap.toLinearMap₁₂ <|
    (ContinuousLinearMap.flipₗᵢ ℝ (TangentSpace I x) (TangentSpace I x)
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L cov.derivBilinearTensor b x

/-- In an orthonormal basis $`e_i`, the divergence of {lean}`b` is
$`(\operatorname{div} b)(w) = \sum_i (\nabla_{e_i} b)(e_i, w)`. -/
theorem divergenceBilinearTensor_apply_eq_sum {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    cov.divergenceBilinearTensor b x w = ∑ i, cov.derivBilinearTensor b x (e i) w (e i) := by
  rw [divergenceBilinearTensor, LinearMap.BilinMap.metricTrace_eq_sum _ e, sum_apply]
  simp [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- The divergence at {lean}`x` depends only on the values at {lean}`x` of the connection on vector
fields differentiable there. In particular all Levi-Civita connections of a metric compute the same
divergence. -/
theorem divergenceBilinearTensor_congr
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : ∀ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → cov Y x = cov' Y x) :
    cov.divergenceBilinearTensor b x = cov'.divergenceBilinearTensor b x := by
  rw [divergenceBilinearTensor, divergenceBilinearTensor, cov.derivBilinearTensor_congr h]

/-- The divergence of {lean}`b` vanishes at a point where {lean}`b` is parallel. -/
theorem divergenceBilinearTensor_eq_zero_of_derivBilinearTensor_eq_zero
    (h : cov.derivBilinearTensor b x = 0) : cov.divergenceBilinearTensor b x = 0 := by
  ext w
  simp [cov.divergenceBilinearTensor_apply_eq_sum b (stdOrthonormalBasis ℝ (TangentSpace I x)), h]

/-- The zero field of bilinear forms has zero divergence. -/
@[simp]
theorem divergenceBilinearTensor_zero :
    cov.divergenceBilinearTensor
      (0 : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x = 0 :=
  cov.divergenceBilinearTensor_eq_zero_of_derivBilinearTensor_eq_zero 0 cov.derivBilinearTensor_zero

/-- The divergence of a field of bilinear forms commutes with constant real scaling. -/
@[simp]
theorem divergenceBilinearTensor_const_smul (c : ℝ) :
    cov.divergenceBilinearTensor (c • b) x = c • cov.divergenceBilinearTensor b x := by
  ext w
  simp [divergenceBilinearTensor_apply_eq_sum _ _ (stdOrthonormalBasis ℝ (TangentSpace I x)),
    Finset.mul_sum]

end CovariantDerivative
