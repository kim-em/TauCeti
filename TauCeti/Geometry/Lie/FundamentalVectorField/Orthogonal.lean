/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental vector fields of the orthogonal group

Let $`V` be a finite-dimensional real inner product space. Its orthogonal group $`O(V)`, the
group {name}`unitary` of the continuous linear maps $`V \to_{L[\mathbb{R}]} V`, acts on $`V` by
evaluation, and its Lie algebra is identified with
$`\operatorname{so}(V)`, the Lie subalgebra {name}`skewAdjointLieSubalgebra` of endomorphisms of
$`V` skew-adjoint for {name}`innerₗ` by the Lie algebra isomorphism
{forward_lean}`Ψ = TauCeti.orthogonalLieAlgebraEquiv`, the differential of the inclusion of $`O(V)`
into the continuous $`\mathbb{R}`-linear maps from $`V` to $`V` at the identity. The fundamental
vector field of $`\xi` is the linear vector field $`\xi_V(v) = \Psi(\xi) v`
({forward}`TauCeti.fundamentalVectorField_unitary`). Read in $`V`, the infinitesimal action of
$`\xi` is the skew-adjoint endomorphism attached to $`\xi` by {name}`Unitary.lieAlgebraEquiv`
({forward}`TauCeti.fundamentalLinearMap_unitary_apply`); this is how the local potentials of a
connection form on an orthonormal frame bundle act on the associated vectors.

For Euclidean three-space $`\mathbb{R}^3` = {lean}`EuclideanSpace ℝ (Fin 3)`, identify
$`\operatorname{so}(3)` with $`\mathbb{R}^3` by the hat map $`u \mapsto (v \mapsto u \times_3 v)`
({name}`TauCeti.euclideanSoThreeEquiv`), and write $`u_{\xi}` for the vector whose hat is
$`\Psi(\xi)`. Then the fundamental vector field of $`\xi` is the infinitesimal rotation
$`\xi_V(x) = u_{\xi} \times_3 x` ({forward}`TauCeti.fundamentalVectorField_unitary_euclideanSpace`),
and since $`\Psi` and the hat map preserve brackets, the bracket of the Lie algebra of $`O(3)` is
the cross product, $`u_{[\xi, \eta]} = u_{\xi} \times_3 u_{\eta}`
({forward}`TauCeti.euclideanSoThreeEquiv_symm_orthogonalLieAlgebraEquiv_lie`).

This makes the bracket identity $`[\xi_V, \eta_V] = -[\xi, \eta]_V` of a left action
({name}`TauCeti.mlieBracket_fundamentalVectorField`) explicit for the rotations of $`\mathbb{R}^3`:

$`[\xi_V, \eta_V](x) = u_{\eta} \times_3 (u_{\xi} \times_3 x) - u_{\xi} \times_3 (u_{\eta} \times_3 x) = -(u_{\xi} \times_3 u_{\eta}) \times_3 x`,

the middle expression being the bracket $`DY \cdot X - DX \cdot Y` of the linear vector fields
$`X = u_{\xi} \times_3 \cdot` and $`Y = u_{\eta} \times_3 \cdot`, and the last step the Jacobi
identity for the cross product
({forward}`TauCeti.mlieBracket_fundamentalVectorField_unitary_euclideanSpace`). The sign cannot be
dropped: the identity $`[\xi_V, \eta_V] = [\xi, \eta]_V`, which holds for right actions, fails for
the rotations of $`\mathbb{R}^3`
({forward}`TauCeti.exists_mlieBracket_fundamentalVectorField_unitary_euclideanSpace_ne`).

## Main results

* {forward}`TauCeti.fundamentalVectorField_unitary`: $`\xi_V(v) = \Psi(\xi) v`.
* {forward}`TauCeti.fundamentalLinearMap_unitary_apply`: the infinitesimal action of $`\xi` on $`V`
  is the skew-adjoint endomorphism attached to $`\xi` by {name}`Unitary.lieAlgebraEquiv`.
* {forward}`TauCeti.fundamentalVectorField_unitary_euclideanSpace`: $`\xi_V(x) = u_{\xi} \times_3 x`
  on $`\mathbb{R}^3`.
* {forward}`TauCeti.euclideanSoThreeEquiv_symm_orthogonalLieAlgebraEquiv_lie`: the bracket of the
  Lie algebra of $`O(3)` is the cross product.
* {forward}`TauCeti.mlieBracket_fundamentalVectorField_unitary_euclideanSpace`:
  $`[\xi_V, \eta_V](x) = -(u_{\xi} \times_3 u_{\eta}) \times_3 x`.
* {forward}`TauCeti.exists_mlieBracket_fundamentalVectorField_unitary_euclideanSpace_ne`:
  $`[\xi_V, \eta_V] = [\xi, \eta]_V` fails for the rotations of $`\mathbb{R}^3`.

## References

* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 9.1 and 9.3 (the rotation group, its Lie algebra
  $`(\mathbb{R}^3, \times)` and the bracket of infinitesimal generators).
-/

public section

noncomputable section

open Manifold WithLp
open scoped Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The infinitesimal rotations of {lean}`V`.* The fundamental vector field of an element {lean}`ξ`
of the Lie algebra of the orthogonal group $`O(V)`, acting on {lean}`V` by evaluation, is the linear
vector field $`v \mapsto \Psi(\xi) v`, where $`\Psi(\xi) \in so(V)` is the image of {lean}`ξ` under
the differential of the inclusion of $`O(V)` into the continuous $`\mathbb{R}`-linear maps from $`V`
to $`V` ({name}`TauCeti.orthogonalLieAlgebraEquiv`). -/
theorem fundamentalVectorField_unitary
    (ξ : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))) (v : V) :
    fundamentalVectorField 𝓘(ℝ, V) ξ v = (orthogonalLieAlgebraEquiv V ξ : Module.End ℝ V) v := by
  -- `O(V)` acts on `V` through the inclusion `Subtype.val : O(V) → V →L[ℝ] V`.
  rw [fundamentalVectorField_eq_mfderiv_apply (ρ := Subtype.val) (fun _ _ ↦ rfl)
    (Unitary.contMDiff_val.mdifferentiableAt (by simp)), coe_orthogonalLieAlgebraEquiv_apply]
  -- Both sides apply the differential of the inclusion at `1` to `v`; the base point `↑1` of the
  -- tangent-space cast on the left is `1`.
  rfl

/-- *The infinitesimal action of the orthogonal group on {lean}`V`.* The infinitesimal action of an
element {lean}`ξ` of the Lie algebra of $`O(V)` on {lean}`V` is the skew-adjoint endomorphism of
{lean}`V` attached to {lean}`ξ` by {name}`Unitary.lieAlgebraEquiv`, the differential of the
inclusion of $`O(V)` into the continuous $`\mathbb{R}`-linear maps from $`V` to $`V` at the
identity. -/
theorem fundamentalLinearMap_unitary_apply
    (ξ : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))) (v : V) :
    fundamentalLinearMap (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) V ξ v =
      (Unitary.lieAlgebraEquiv (V →L[ℝ] V) ξ : V →L[ℝ] V) v := by
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField, fundamentalVectorField_unitary,
    coe_orthogonalLieAlgebraEquiv_apply, Unitary.coe_lieAlgebraEquiv_apply]
  -- The sides differ by `NormedSpace.fromTangentSpace v`, the identity of `V`, and by the coercion
  -- of a continuous linear map to an endomorphism. `NormedSpace.fromTangentSpace_apply` does not
  -- rewrite here, because the tangent space at `v` and `V` only agree up to unfolding.
  rfl

end Orthogonal

section EuclideanThree

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The rotation action of $`O(3)` on $`\mathbb{R}^3` is $`C^2`, as
{name}`TauCeti.mlieBracket_fundamentalVectorField` requires; it is smooth. -/
private instance : ContMDiffSMul (Unitary.model (ℝ³ →L[ℝ] ℝ³)) 𝓘(ℝ, ℝ³) (minSmoothness ℝ 2)
    (unitary (ℝ³ →L[ℝ] ℝ³)) ℝ³ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  infer_instance

/-- *The infinitesimal rotations of $`\mathbb{R}^3` are cross products.* If {lean}`ξ` in the Lie
algebra of $`O(3)` corresponds to the infinitesimal rotation {forward_lean}`û` about the axis $`u`
under {name}`TauCeti.orthogonalLieAlgebraEquiv` and the hat map
{name}`TauCeti.euclideanSoThreeEquiv`, its fundamental vector field on $`\mathbb{R}^3` is
$`x \mapsto u \times_3 x`. -/
theorem fundamentalVectorField_unitary_euclideanSpace
    (ξ : GroupLieAlgebra (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³))) (x : ℝ³) :
    fundamentalVectorField 𝓘(ℝ, ℝ³) ξ x =
      euclideanCrossProduct (euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ ξ)) x := by
  rw [fundamentalVectorField_unitary, ← coe_euclideanSoThreeEquiv, LinearEquiv.apply_symm_apply]

/-- *The bracket of the Lie algebra of $`O(3)` is the cross product.* Read through
{name}`TauCeti.orthogonalLieAlgebraEquiv` and the hat map {name}`TauCeti.euclideanSoThreeEquiv`, the
Lie bracket of the Lie algebra of $`O(3)` is the cross product of $`\mathbb{R}^3`:
$`u_{[\xi, \eta]} = u_{\xi} \times_3 u_{\eta}`. -/
theorem euclideanSoThreeEquiv_symm_orthogonalLieAlgebraEquiv_lie
    (ξ η : GroupLieAlgebra (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³))) :
    euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ ⁅ξ, η⁆) =
      euclideanCrossProduct
        (euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ ξ))
        (euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ η)) := by
  rw [LinearEquiv.symm_apply_eq, euclideanCrossProduct_apply, ← lie_euclideanSoThreeEquiv]
  simp only [LinearEquiv.apply_symm_apply, LieEquiv.map_lie]

/-- *The bracket of the fundamental vector fields of the rotations of $`\mathbb{R}^3`.* If {lean}`ξ`
and {lean}`η` correspond to the axes $`u` and $`w`, as in
{name}`TauCeti.fundamentalVectorField_unitary_euclideanSpace`, the Lie bracket of their fundamental
vector fields is $`[\xi_V, \eta_V](x) = -(u \times_3 w) \times_3 x`. This is
$`[\xi_V, \eta_V] = -[\xi, \eta]_V` ({name}`TauCeti.mlieBracket_fundamentalVectorField`) with the
bracket $`u_{[\xi, \eta]} = u \times_3 w`. -/
theorem mlieBracket_fundamentalVectorField_unitary_euclideanSpace
    (ξ η : GroupLieAlgebra (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³))) (x : ℝ³) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ³) (fundamentalVectorField 𝓘(ℝ, ℝ³) ξ)
        (fundamentalVectorField 𝓘(ℝ, ℝ³) η) x =
      -euclideanCrossProduct (euclideanCrossProduct
        (euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ ξ))
        (euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ η))) x := by
  rw [mlieBracket_fundamentalVectorField, Pi.neg_apply,
    fundamentalVectorField_unitary_euclideanSpace,
    euclideanSoThreeEquiv_symm_orthogonalLieAlgebraEquiv_lie]
  -- The two negations are those of the tangent space of `ℝ³` at `x` and of `ℝ³`, which agree.
  rfl

/-- *The bracket identity of right actions fails for the rotations of $`\mathbb{R}^3`.* For the
action of $`O(3)` on $`\mathbb{R}^3`, the identity $`[\xi_V, \eta_V] = [\xi, \eta]_V`, which holds
for the fundamental vector fields of right actions, fails: the correct identity for this left action
is $`[\xi_V, \eta_V] = -[\xi, \eta]_V`. For the generators $`\xi, \eta` of the rotations about the
first two coordinate axes, at the first basis vector $`e_0` the left side is $`-e_1` and the right
side is $`e_1`. -/
theorem exists_mlieBracket_fundamentalVectorField_unitary_euclideanSpace_ne :
    ∃ (ξ η : GroupLieAlgebra (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³))) (x : ℝ³),
      VectorField.mlieBracket 𝓘(ℝ, ℝ³) (fundamentalVectorField 𝓘(ℝ, ℝ³) ξ)
          (fundamentalVectorField 𝓘(ℝ, ℝ³) η) x ≠
        fundamentalVectorField 𝓘(ℝ, ℝ³) ⁅ξ, η⁆ x := by
  -- The generator of the rotations about the axis `u`, read through `Ψ` and the hat map.
  let e : ℝ³ → GroupLieAlgebra (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³)) :=
    fun u ↦ (orthogonalLieAlgebraEquiv ℝ³).symm (euclideanSoThreeEquiv u)
  have he (u : ℝ³) : euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ (e u)) = u := by
    simp [e]
  refine ⟨e (EuclideanSpace.single 0 1), e (EuclideanSpace.single 1 1),
    EuclideanSpace.single 0 1, fun h ↦ ?_⟩
  rw [mlieBracket_fundamentalVectorField_unitary_euclideanSpace,
    fundamentalVectorField_unitary_euclideanSpace,
    euclideanSoThreeEquiv_symm_orthogonalLieAlgebraEquiv_lie, he, he] at h
  -- So `-(e₀ ⨯₃ e₁) ⨯₃ e₀ = (e₀ ⨯₃ e₁) ⨯₃ e₀`, whereas the coordinate `1` of `(e₀ ⨯₃ e₁) ⨯₃ e₀`
  -- is `1`.
  have h1 := congrArg (fun y : ℝ³ ↦ y 1) h
  norm_num [cross_apply] at h1

end EuclideanThree

end TauCeti
