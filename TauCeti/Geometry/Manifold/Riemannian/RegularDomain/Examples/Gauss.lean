/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Gauss
public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.ProjectionSublevel
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Examples
import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gauss equation for the sphere and the cylinder

For a regular domain $`M` of a flat inner product space $`F`, embedded by a local Riemannian
isometry $`j : M \to F`, the ambient curvature term of the Gauss equation vanishes, and the
sectional curvature of the boundary is
$`K^{\partial M}(X, Y) = \frac{\mathrm{II}(X, X)\, \mathrm{II}(Y, Y) - \mathrm{II}(X, Y)^2}{\det \operatorname{Gram}(X, Y)}`
({name}`TauCeti.IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat`), for any smooth
Levi-Civita connection of a metric on $`\partial M` that is the induced metric near the base point.
This file computes it for two examples:

* the unit sphere bounding the closed unit ball of $`E`, $`\dim E = n + 1`: $`\mathrm{II} = h` gives
  sectional curvature $`0 + 1 \cdot 1 - 0 = 1` on every pair of linearly independent tangent vectors
  ({forward}`TauCeti.sectionalCurvature_boundary_closedBall`);
* the boundary of the solid cylinder $`\{x_0^2 + x_1^2 \le 1\}` of $`\mathbb{R}^3`: its second
  fundamental form has the axis direction in its kernel, so
  $`\mathrm{II}(X, X)\, \mathrm{II}(Y, Y) = \mathrm{II}(X, Y)^2`
  ({forward}`TauCeti.boundarySecondFundamentalForm_solidCylinder_mul_eq_sq`), and the Gauss equation
  gives the flat cylinder, sectional curvature $`0`
  ({forward}`TauCeti.sectionalCurvature_boundary_solidCylinder`).

The vector-valued second fundamental form $`B` of these boundaries, as immersed hypersurfaces of
the ambient space, is computed in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Immersion`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

/-! ### The unit sphere -/

section Sphere

attribute [local instance] isManifold_boundary

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]
  [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) ↦
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  {covM : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)}
  [ContMDiffCovariantDerivative covM ∞]
  {q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)}
  {V : Set ((𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))}

/-- *The unit sphere has sectional curvature $`1`.* For the boundary of the closed unit ball of
{lean}`E`, $`\dim E = n + 1`, with a metric that is the induced metric on an open set $`V \ni q` and
a smooth Levi-Civita connection, the sectional curvature at {lean}`q` of any two linearly
independent tangent vectors is $`1`: the Gauss equation gives $`0 + 1 \cdot 1 - 0`. -/
theorem sectionalCurvature_boundary_closedBall (h : covM.IsLeviCivitaConnection)
    (hV : IsOpen V) (hqV : q ∈ V)
    (hh : ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}
    (huv : LinearIndependent ℝ ![u, v]) :
    covM.sectionalCurvature h.isMetricCompatible q u v = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  have hρ : IsBoundaryDefiningFunctionOn n
      ((fun y : E ↦ 1 - ‖y‖ ^ 2) ∘ (Subtype.val : closedBall (0 : E) 1 → E)) univ := by
    have he : closedBallDefiningFunction (E := E) =
        (fun y : E ↦ 1 - ‖y‖ ^ 2) ∘ (Subtype.val : closedBall (0 : E) 1 → E) :=
      funext fun x ↦ closedBallDefiningFunction_apply x
    exact he ▸ isBoundaryDefiningFunctionOn_closedBall
  rw [hρ.sectionalCurvature_eq_of_flat h
      (isLocalRiemannianIsometry_subtypeVal_closedBall (n := n + 1))
      (mem_univ _) (contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt hV hqV hh u v]
  refine (apply_self_mul_apply_self_sub_sq_div_det_gram_of_eq_mul_inner (c := 1)
    (fun u w ↦ ?_) huv).trans (one_pow 2)
  rw [boundarySecondFundamentalForm_closedBall_eq_boundaryInducedForm, one_mul,
    hh q hqV]

end Sphere

/-! ### The solid cylinder -/

section SolidCylinder

/-- *The second fundamental form of the cylinder is degenerate:* at a boundary point of the solid
cylinder $`\{x_0^2 + x_1^2 \le 1\} \subseteq \mathbb{R}^3`,
$`\mathrm{II}(u, u)\, \mathrm{II}(v, v) = \mathrm{II}(u, v)^2`, since the axis direction lies in the
kernel of $`\mathrm{II}`. -/
theorem boundarySecondFundamentalForm_solidCylinder_mul_eq_sq
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    boundarySecondFundamentalForm q u u * boundarySecondFundamentalForm q v v =
      boundarySecondFundamentalForm q u v ^ 2 := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  -- The axis `e₂`, read in `ℝ³`, is the image of a tangent vector `uz` of the boundary.
  obtain ⟨uz, huz⟩ := (exists_mfderiv_boundary_quadricSublevel_eq_iff
    cylinderPlane.starProjection_isSymmetric one_ne_zero finrank_euclideanSpace_fin q
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).2 (by
      rw [cylinderPlane_starProjection_apply]
      simp)
  have hax : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ cylinderPlaneᗮ := by
    rw [← Submodule.starProjection_apply_eq_zero_iff, cylinderPlane_starProjection_apply]
    simp
  have hSz : boundaryWeingarten q uz = 0 :=
    boundaryWeingarten_starProjectionSublevel_eq_zero_of_mem_orthogonal cylinderPlane one_pos
      finrank_euclideanSpace_fin q uz (huz ▸ hax)
  have hz : uz ≠ 0 := by
    rintro rfl
    simp only [map_zero] at huz
    exact (by simp : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0) huz.symm
  have hB := boundarySecondFundamentalForm_isSymm q
  refine hB.apply_self_mul_apply_self_eq_sq_of_finrank_eq_two_of_apply_eq_zero
    finrank_euclideanSpace_fin hz (LinearMap.ext fun w ↦ ?_) u v
  rw [← boundaryInducedForm_boundaryWeingarten, hSz, map_zero, LinearMap.zero_apply]

/-- *The cylinder is flat.* For the boundary of the solid cylinder
$`\{x_0^2 + x_1^2 \le 1\} \subseteq \mathbb{R}^3` with a metric {lean}`g` that is the induced metric
on an open set $`V \ni q` and a smooth Levi-Civita connection, the sectional curvature at {lean}`q`
is $`0`: the Gauss equation gives $`0 + 1 \cdot 0 - 0` (on linearly dependent {lean}`u`, {lean}`v`
the defining quotient is $`0 / 0 = 0`). The boundary carries no metric instance, so {lean}`g`, its
smoothness and the smoothness of the connection are explicit arguments. -/
theorem sectionalCurvature_boundary_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder)
    (g : letI := solidCylinderChartedSpace;
      RiemannianBundle (fun y : (𝓡∂ (2 + 1)).boundary solidCylinder ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
    (hg : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      letI := g;
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (EuclideanSpace ℝ (Fin 2))
        (fun y : (𝓡∂ (2 + 1)).boundary solidCylinder ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
    (covM : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (fun y : (𝓡∂ (2 + 1)).boundary solidCylinder ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
    (hcov : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      ContMDiffCovariantDerivative covM ∞)
    (h : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      letI := g;
      covM.IsLeviCivitaConnection)
    {V : letI := solidCylinderChartedSpace; Set ((𝓡∂ (2 + 1)).boundary solidCylinder)}
    (hV : letI := solidCylinderChartedSpace; IsOpen V) (hqV : q ∈ V)
    (hh : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      letI := solidCylinderRiemannianBundle;
      haveI := isContMDiffRiemannianBundle_solidCylinder;
      letI := g;
      ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y,
        ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    letI := solidCylinderChartedSpace;
    haveI := isManifold_solidCylinder;
    haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
    letI := g;
    haveI := hg;
    haveI := hcov;
    covM.sectionalCurvature h.isMetricCompatible q u v = 0 := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  have := isManifold_boundary (n := 2) (k := ∞) solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  let := g
  have := hg
  have := hcov
  have hf := cylinderPlane.starProjection.contMDiff_inner_apply_self
  have hreg := cylinderPlane.starProjection.isRegularValue_inner_apply_self (one_ne_zero (α := ℝ))
  rw [IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat
      (ρ := fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - ⟪cylinderPlane.starProjection y, y⟫_ℝ)
      (j := (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3))) h
      (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg finrank_euclideanSpace_fin)
      (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg
        finrank_euclideanSpace_fin)
      (mem_univ _) (contMDiffAt_const.sub ((hf.of_le (by simp)) _)) hV hqV hh u v,
    boundarySecondFundamentalForm_solidCylinder_mul_eq_sq q u v, sub_self, zero_div]

end SolidCylinder

end TauCeti
