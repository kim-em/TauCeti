/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior derivative of a one-form on fundamental vector fields

Let a Lie group $`G` act smoothly on the left on a manifold $`M`, with fundamental vector fields
$`\xi \mapsto \xi_M`. If a one-form $`\alpha` on $`M` pairs every fundamental vector field with a
constant, so that $`\alpha(\xi_M) = a(\xi)` for a linear functional $`a` on the Lie algebra
$`\mathfrak{g}`, then on two fundamental vector fields its exterior derivative is

$`d\alpha(\xi_M, \eta_M) = a([\xi, \eta])`

({forward}`TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`). Indeed, in the
invariant formula $`d\alpha(X, Y) = X(\alpha(Y)) - Y(\alpha(X)) - \alpha([X, Y])` the first two
terms differentiate constants, and $`[\xi_M, \eta_M] = -[\xi, \eta]_M` for a left action
({name}`TauCeti.mlieBracket_fundamentalVectorField`).

No invariance of $`\alpha` is assumed. When $`\alpha` is moreover invariant under all of $`G`, its
exterior derivative vanishes on every fundamental vector field
({name (scope := "TauCeti.Geometry.Manifold.GroupAction.InvariantForm")}`TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_zero`),
so $`a` then vanishes on brackets. When $`\alpha` is only invariant under a subgroup, as for the
pairing $`\langle c, A\rangle` of a value $`c \in \mathfrak{g}^*` with a connection form $`A`,
invariant under the coadjoint stabilizer of $`c`, the identity computes $`d\alpha` along the orbits:
with $`a = -c` it is minus the Kirillov–Kostant–Souriau form $`c([\xi, \eta])`.

## Main results

* {forward}`TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`:
  $`d\alpha(\xi_M, \eta_M) = a([\xi, \eta])` when $`\alpha(\zeta_M) = a(\zeta)` for every $`\zeta`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 14.29 (the invariant formula for the exterior
  derivative of a one-form) and Theorem 20.18 (brackets of fundamental vector fields).
-/

public section

open Manifold VectorField
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- *The exterior derivative of a one-form on two fundamental vector fields.* If a one-form
{lean}`α` pairs every fundamental vector field with a constant, $`\alpha(\zeta_M) = a(\zeta)` for a
linear functional {lean}`a` on the Lie algebra, then $`d\alpha(\xi_M, \eta_M) = a([\xi, \eta])` at
every point. -/
theorem mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hα : ∀ x ζ, α.val x ![fundamentalVectorField I' ζ x] = a ζ) (ξ η : GroupLieAlgebra I G)
    (x : M) :
    (mextDerivₗ I' 1 α).val x ![fundamentalVectorField I' ξ x, fundamentalVectorField I' η x] =
      a ⁅ξ, η⁆ := by
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : ContMDiffSMul I I' (minSmoothness ℝ 2) G M := ContMDiffSMul.of_le (m := ∞) (by simp)
  have hX (ζ : GroupLieAlgebra I G) : MDifferentiableAt I' I'.tangent
      (fun y ↦ (⟨y, fundamentalVectorField I' ζ y⟩ : TangentBundle I' M)) x :=
    ((contMDiff_fundamentalVectorField (m := 1) (n := ∞) (by simp) ζ).mdifferentiable
      one_ne_zero) x
  -- In the invariant formula both derivative terms differentiate the constants `a ζ`.
  simp only [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one (hX ξ) (hX η), hα, mvfderiv_const,
    mlieBracket_fundamentalVectorField, ← fundamentalVectorField_neg, map_neg]
  simp

end TauCeti
