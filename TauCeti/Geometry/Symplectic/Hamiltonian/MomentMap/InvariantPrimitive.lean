/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import scripts.DocRoles

set_option doc.verso true

/-!
# The moment map of an invariant primitive

Let a Lie group $`G` act smoothly on a manifold $`M`, and let $`\sigma = d\theta` be the exterior
derivative of a $`G`-invariant one-form $`\theta`, with moment map $`\mu : M \to \mathfrak{g}^*` for
the fundamental vector fields, $`\iota_{\xi_M} \sigma = d \mu_{\xi}`. The standard examples are
$`\mathbb{C}^d` with a torus acting by rotations and the primitive
$`\theta = \tfrac{1}{2} \Sigma_j (x_j\, dy_j - y_j\, dx_j)` of $`\Sigma_j dx_j \land dy_j`, and
cotangent bundles with a cotangent-lifted action and the primitive $`-\lambda` of $`-d\lambda`.

Since $`\theta` is invariant, Cartan's formula gives
$`0 = L_{\xi_M} \theta = \iota_{\xi_M} \sigma + d (\theta(\xi_M))`, so
$`d (\mu_{\xi} + \theta(\xi_M)) = 0`. On a preconnected manifold the moment map therefore differs
from the map $`x \mapsto -\theta(\xi_M x)` by a constant $`\kappa \in \mathfrak{g}^*`,

$`\mu_{\xi} + \theta(\xi_M) = \kappa(\xi)`.

For the rotations $`z_j \mapsto e^{i t_j} z_j` of $`\mathbb{C}^d`, whose fundamental vector fields
contract with $`\theta` to $`\tfrac{1}{2} |z_j|^2`, the moment maps are
$`\mu_j = -\tfrac{1}{2} |z_j|^2 + \lambda_j`, and $`\kappa = \lambda`; in Delzant's construction
$`\lambda` is the vector of support numbers of the polytope.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.apply_add_apply_fundamentalVectorField_eq`: for an
  invariant primitive $`\theta` of $`\sigma` on a preconnected manifold,
  $`\mu_{\xi} + \theta(\xi_M)` takes the same value at any two points.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_apply_add_apply_fundamentalVectorField_eq`: the
  constant is a covector $`\kappa \in \mathfrak{g}^*`.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 22, 23 and 29.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {θ : SmoothForm J M ℝ 1}

/-- *The moment map of an exact action differs from minus the contracted primitive by a constant.*
Let $`\sigma = d\theta` for a {lean}`G`-invariant one-form {lean}`θ`, with moment map {lean}`μ` for
the fundamental vector fields. On a preconnected manifold, $`\mu_{\xi} + \theta(\xi_M)` takes the
same value at any two points. -/
theorem apply_add_apply_fundamentalVectorField_eq [PreconnectedSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (ξ : GroupLieAlgebra I G) (x y : M) :
    μ x ξ + θ.val x ![fundamentalVectorField J ξ x] =
      μ y ξ + θ.val y ![fundamentalVectorField J ξ y] := by
  have hXs : ContMDiff J J.tangent ∞
      (fun z ↦ (⟨z, fundamentalVectorField J ξ z⟩ : TangentBundle J M)) :=
    contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ
  -- The contraction `θ(ξ_M)` is a smooth function.
  have hf : ContMDiff J 𝓘(ℝ) ∞ fun z ↦ θ.val z ![fundamentalVectorField J ξ z] :=
    θ.contMDiff_apply_vectorField hXs
  -- `μ_ξ + θ(ξ_M)` has zero differential, so it is constant on the preconnected `M`.
  have hsum : MDifferentiable J 𝓘(ℝ)
      ((fun z ↦ μ z ξ) + fun z ↦ θ.val z ![fundamentalVectorField J ξ z]) :=
    fun z ↦ (h.mdifferentiableAt ξ z).add (hf.mdifferentiable (by simp) z)
  refine MDifferentiable.apply_eq_of_mfderiv_eq_zero hsum (fun z ↦ ?_) x y
  ext v
  -- Cartan's formula: `0 = L_{ξ_M} θ (v) = dθ(ξ_M, v) + d(θ(ξ_M))(v)`, and `dθ(ξ_M, v) = dμ_ξ(v)`.
  have hc := mlieDerivForm_apply_eq_mextDeriv_add (V := fundamentalVectorField J ξ)
    (fun _ ↦ rfl) (θ.mdifferentiableAt z) (hXs.mdifferentiable (by simp) z) v
  rw [mlieDerivForm_fundamentalVectorField_eq_zero hθinv ξ, hθ] at hc
  have hμ := h.eval₂_apply ξ z v
  rw [InfinitesimalAction.fundamental_apply, SmoothBundleForm.eval₂_apply] at hμ
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at hμ
  rw [Pi.zero_apply, zero_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply] at hc
  rw [mfderiv_add (h.mdifferentiableAt ξ z) (hf.mdifferentiable (by simp) z)]
  exact (add_apply _ _ v).trans (hμ ▸ hc.symm)

/-- *The constant of an exact action.* Let $`\sigma = d\theta` for a {lean}`G`-invariant one-form
{lean}`θ`, with moment map {lean}`μ` for the fundamental vector fields. On a preconnected manifold
there is a covector $`\kappa \in \mathfrak{g}^*` with $`\mu_{\xi} + \theta(\xi_M) = \kappa(\xi)` at
every point. -/
theorem exists_apply_add_apply_fundamentalVectorField_eq [PreconnectedSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ) :
    ∃ κ : Module.Dual ℝ (GroupLieAlgebra I G),
      ∀ x ξ, μ x ξ + θ.val x ![fundamentalVectorField J ξ x] = κ ξ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  -- The value at a base point `x₀`, which is linear in `ξ` since `ξ ↦ ξ_M(x₀)` is.
  refine ⟨μ x₀ +
    { toFun := fun ξ ↦ θ.val x₀ ![fundamentalVectorField J ξ x₀]
      map_add' := fun a b ↦ by
        rw [fundamentalVectorField_add, Pi.add_apply]
        exact (θ.val x₀).toAlternatingMap.map_vecCons_add ![] _ _
      map_smul' := fun r a ↦ by
        rw [fundamentalVectorField_smul, Pi.smul_apply]
        exact (θ.val x₀).toAlternatingMap.map_vecCons_smul ![] r _ },
    fun x ξ ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact apply_add_apply_fundamentalVectorField_eq h hθ hθinv ξ x x₀

end IsMomentMap

end SmoothTwoForm

end TauCeti
