/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import scripts.DocRoles

set_option doc.verso true

/-!
# The second Bianchi identity

Let $`\nabla` be a smooth connection on a vector bundle $`V`, with curvature
$`R(X, Y) = [\nabla_X, \nabla_Y] - \nabla_{[X, Y]}`, and let $`\nabla^{T}` be a smooth torsion-free
connection on the tangent bundle. The covariant derivative of the curvature along a vector field
$`X` is

$`(\nabla_X R)(Y, Z) \sigma = \nabla_X (R(Y, Z) \sigma) - R(\nabla^{T}_X Y, Z) \sigma - R(Y, \nabla^{T}_X Z) \sigma - R(Y, Z) (\nabla_X \sigma)`,

and the second (differential) Bianchi identity states that its cyclic sum over $`X, Y, Z` vanishes.
For $`V` the tangent bundle and $`\nabla = \nabla^{T}` this is the classical identity
$`(\nabla_X R)(Y, Z) + (\nabla_Y R)(Z, X) + (\nabla_Z R)(X, Y) = 0`; for a general bundle it is the
operator form of $`d_\nabla R = 0`.

The proof first establishes the identity
$`[\nabla_X, R(Y, Z)] + R(X, [Y, Z]) + \text{(cyclic)} = 0`, which holds for every smooth
connection: the third-order terms cancel by the Jacobi identity for commutators of operators, and
the remaining first-order terms by the Jacobi identity for the Lie bracket of vector fields.
Torsion-freeness of $`\nabla^{T}` then converts the bracket terms into the derivative terms of
$`\nabla R`.

## Main results

* {forward}`CovariantDerivative.curvatureOperator_commutator_cyclic_eq_zero`: the cyclic sum of
  $`[\nabla_X, R(Y, Z)] \sigma + R(X, [Y, Z]) \sigma` vanishes, for any smooth connection.
* {forward}`CovariantDerivative.covariantDerivative_curvatureOperator_cyclic_eq_zero`: the second
  Bianchi identity, for a smooth connection on any vector bundle and a smooth torsion-free
  connection on the tangent bundle.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176, 2018,
  Chapter 7, Proposition 7.5 (the differential Bianchi identity).
-/

public section

open Bundle VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {X Y Z : Π x : M, TangentSpace I x} {σ : Π x : M, V x}

/-- The cyclic sum of $`[\nabla_X, R(Y, Z)] \sigma + R(X, [Y, Z]) \sigma` vanishes for every smooth
connection. This is the torsion-independent core of the second Bianchi identity
{forward}`covariantDerivative_curvatureOperator_cyclic_eq_zero`. -/
theorem curvatureOperator_commutator_cyclic_eq_zero
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hσ : CMDiff ∞ (T% σ)) (x : M) :
    (cov (curvatureOperator cov Y Z σ) x (X x) -
        curvatureOperator cov Y Z (fun y ↦ cov σ y (X y)) x +
          curvatureOperator cov X (mlieBracket I Y Z) σ x) +
      (cov (curvatureOperator cov Z X σ) x (Y x) -
        curvatureOperator cov Z X (fun y ↦ cov σ y (Y y)) x +
          curvatureOperator cov Y (mlieBracket I Z X) σ x) +
      (cov (curvatureOperator cov X Y σ) x (Z x) -
        curvatureOperator cov X Y (fun y ↦ cov σ y (Z y)) x +
          curvatureOperator cov Z (mlieBracket I X Y) σ x) = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  -- The cyclic Jacobi identity for the Lie bracket, seen through `∇σ`.
  have hjac : cov σ x (mlieBracket I X (mlieBracket I Y Z) x) +
      cov σ x (mlieBracket I Y (mlieBracket I Z X) x) +
        cov σ x (mlieBracket I Z (mlieBracket I X Y) x) = 0 := by
    rw [← map_add, ← map_add, jacobi_identity_mlieBracket_apply
      (hX.of_le (by simp)).contMDiffAt (hY.of_le (by simp)).contMDiffAt
      (hZ.of_le (by simp)).contMDiffAt, map_zero]
  rw [covariantDerivative_curvatureOperator_apply cov hY hZ hσ x (X x),
    covariantDerivative_curvatureOperator_apply cov hZ hX hσ x (Y x),
    covariantDerivative_curvatureOperator_apply cov hX hY hσ x (Z x)]
  simp only [curvatureOperator_apply]
  rw [← neg_eq_zero]
  convert hjac using 1
  abel

/-- *The second Bianchi identity.* Let $`\nabla` be a smooth connection on a vector bundle and
$`\nabla^{T}` a smooth torsion-free connection on the tangent bundle. Writing
$`(\nabla_X R)(Y, Z) \sigma = \nabla_X (R(Y, Z) \sigma) - R(\nabla^{T}_X Y, Z) \sigma - R(Y, \nabla^{T}_X Z) \sigma - R(Y, Z) (\nabla_X \sigma)`,
the cyclic sum $`(\nabla_X R)(Y, Z) \sigma + (\nabla_Y R)(Z, X) \sigma + (\nabla_Z R)(X, Y) \sigma`
vanishes. -/
theorem covariantDerivative_curvatureOperator_cyclic_eq_zero
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative covT ∞] (ht : covT.IsTorsionFree)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hσ : CMDiff ∞ (T% σ)) (x : M) :
    (cov (curvatureOperator cov Y Z σ) x (X x) -
        curvatureOperator cov (fun y ↦ covT Y y (X y)) Z σ x -
          curvatureOperator cov Y (fun y ↦ covT Z y (X y)) σ x -
            curvatureOperator cov Y Z (fun y ↦ cov σ y (X y)) x) +
      (cov (curvatureOperator cov Z X σ) x (Y x) -
        curvatureOperator cov (fun y ↦ covT Z y (Y y)) X σ x -
          curvatureOperator cov Z (fun y ↦ covT X y (Y y)) σ x -
            curvatureOperator cov Z X (fun y ↦ cov σ y (Y y)) x) +
      (cov (curvatureOperator cov X Y σ) x (Z x) -
        curvatureOperator cov (fun y ↦ covT X y (Z y)) Y σ x -
          curvatureOperator cov X (fun y ↦ covT Y y (Z y)) σ x -
            curvatureOperator cov X Y (fun y ↦ cov σ y (Z y)) x) = 0 := by
  -- Torsion-freeness pairs the six derivative terms into the three bracket terms.
  have hpair {A B C : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      curvatureOperator cov (fun y ↦ covT B y (A y)) C σ x +
          curvatureOperator cov C (fun y ↦ covT A y (B y)) σ x =
        -curvatureOperator cov C (mlieBracket I A B) σ x := by
    have hAB := covT.contMDiff_apply hA hB
    have hBA := covT.contMDiff_apply hB hA
    have heq : mlieBracket I A B =
        (fun y ↦ covT B y (A y)) + -fun y ↦ covT A y (B y) := by
      funext y
      rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
      exact ((isTorsionFree_iff covT).mp ht
        (hA.mdifferentiable (by simp) y) (hB.mdifferentiable (by simp) y)).symm
    rw [curvatureOperator_antisymm cov C (fun y ↦ covT A y (B y)),
      curvatureOperator_antisymm cov C (mlieBracket I A B), heq,
      curvatureOperator_add_first hAB hBA.neg_section hσ,
      curvatureOperator_neg_first hBA hσ]
    simp only [Pi.neg_apply, Pi.add_apply, neg_neg]
  have h := curvatureOperator_commutator_cyclic_eq_zero cov hX hY hZ hσ x
  have hXY := hpair (C := Z) hX hY
  have hYZ := hpair (C := X) hY hZ
  have hZX := hpair (C := Y) hZ hX
  linear_combination (norm := module) h - hXY - hYZ - hZX

end CovariantDerivative
