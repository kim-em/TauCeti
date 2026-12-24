/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Topology.Algebra.GroupAction.Effective
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian torus actions on the effective quotient

Let a commutative Lie group $`G`, such as a torus, act smoothly on a manifold $`M` with a two-form
$`\sigma`, with Hamiltonian torus data and moment map $`\mu : M \to \mathfrak{g}^*`
({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData`). The action need not be effective: its kernel
$`K = \{g \mid \forall x,\ g \cdot x = x\}` may be nontrivial. This file passes to the *effective
quotient* $`G / K`, which acts faithfully on $`M`, and describes the moment map and the image of
$`\mu` through it.

* *Descent along a surjective homomorphism.* Suppose $`G` acts through a surjective homomorphism
  $`\pi : G \to Q` onto a commutative Lie group $`Q` acting on $`M`, differentiable at the identity
  with surjective differential $`d\pi : \mathfrak{g} \to \mathfrak{q}`. For $`\xi \in \ker d\pi` the
  fundamental vector field $`\xi_M` is that of $`d\pi(\xi) = 0`, so the component $`\mu_{\xi}` is
  locally constant. On a preconnected manifold each difference $`\mu x - \mu x_0` therefore vanishes
  on $`\ker d\pi` and factors uniquely through $`d\pi`. This gives a unique moment map
  $`\nu : M \to \mathfrak{q}^*` of Hamiltonian torus data for $`Q` with
  $`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)`
  ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_comp_eq_sub`). This is the
  converse of restriction along a homomorphism
  ({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`).
* *The effective quotient.* The kernel $`K` of a smooth action on a Hausdorff manifold is a closed
  subgroup, so $`G / K` is a Lie group, acting smoothly and faithfully on $`M`
  ({name}`TauCeti.contMDiffSMul_quotientKerToPermHom`). The projection $`G \to G / K` is a
  surjective submersion, so the descent applies: the effective quotient carries Hamiltonian torus
  data, with moment map $`\nu` determined by $`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)`
  ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom`).
* *The dimension of the moment image.* For a nondegenerate $`\sigma` on a preconnected Hausdorff
  boundaryless manifold, the affine span of $`\mu(M)` has dimension
  $`\dim G - \dim K = \dim (G / K)`
  ({name (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker)}`IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker`,
  in the namespace {name}`TauCeti.SmoothTwoForm`, for any Lie group), which is the dimension of the
  effective quotient
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom`). The
  descent matches this with the effective quotient: the image of $`\nu` affinely spans
  $`\operatorname{Lie}(G / K)^*`, as $`G / K` acts effectively
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range_eq_top_of_faithfulSMul`), and
  $`\mu = \mu(x_0) + d\pi^* \nu` with $`d\pi^*` injective. For a compact connected $`M` the image
  $`\mu(M)` is the moment polytope of the convexity theorem of Atiyah and Guillemin–Sternberg, and
  the descent identifies it, through the injective affine map
  $`\nu' \mapsto \mu(x_0) + d\pi^* \nu'`, with the full-dimensional moment polytope $`\nu(M)` of the
  effective quotient. For instance a trivial action has kernel the whole group, and its moment image
  is a point.

## Main results

* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_comp_eq_sub`: Hamiltonian torus
  data descend along a surjective homomorphism with surjective differential.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom`:
  Hamiltonian torus data descend to the effective quotient.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom`: the
  effective quotient has the dimension of the affine span of the moment image.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 22 and 27 (Hamiltonian torus actions and effective actions).
-/

public section

open Function Set MulAction
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

section Descent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {F HQ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HQ] {J : ModelWithCorners ℝ F HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [CommGroup Q]
  [LieGroup J (minSmoothness ℝ 3) Q]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [MulAction Q M] [ContMDiffSMul J I' ∞ Q M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-- For an action through {lean}`π : G →* Q`, the differences of a moment map of Hamiltonian torus
data on a preconnected manifold vanish on the kernel of $`d\pi`: the fundamental vector field of
$`\xi \in \ker d\pi` is that of $`d\pi(\xi) = 0`. -/
private theorem sub_mem_range_dualMap [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (π : G →* Q) (hπ : MDifferentiableAt I J π 1) (hsmul : ∀ (g : G) (x : M), g • x = π g • x)
    (hdπ : Surjective (π.groupLieAlgebraMap I J)) (x₀ x : M) :
    μ x - μ x₀ ∈ LinearMap.range (π.groupLieAlgebraMap I J).toLinearMap.dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hdπ, ← vsub_eq_sub]
  refine Submodule.dualAnnihilator_anti (fun ξ hξ ↦ ?_) (h.toIsMomentMap.vectorSpan_range_le
    (vsub_mem_vectorSpan ℝ (mem_range_self x) (mem_range_self x₀)))
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ
  rw [LinearMap.mem_ker, InfinitesimalAction.coe_toLinearMap, InfinitesimalAction.fundamental_apply,
    ← π.fundamentalVectorField_groupLieAlgebraMap hπ hsmul, hξ,
    ← InfinitesimalAction.fundamental_apply, map_zero]

/-- *Descent of Hamiltonian torus data along a surjective homomorphism.* Let a commutative Lie group
{lean}`G` act on a preconnected manifold $`(M, \sigma)` through a surjective homomorphism
{lean}`π : G →* Q` onto a commutative Lie group {lean}`Q` acting on {lean}`M`, with {lean}`π`
differentiable at the identity and with surjective differential $`d\pi`. If the action of {lean}`G`
has Hamiltonian torus data with moment map {lean}`μ`, then for every base point {lean}`x₀` there is
a unique moment map $`\nu` of Hamiltonian torus data for {lean}`Q` with
$`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)` for all $`x`. Conversely $`x \mapsto \nu(x) \circ d\pi` is
a moment map of Hamiltonian torus data for {lean}`G` for every such $`\nu`
({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`). -/
theorem existsUnique_comp_eq_sub [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (π : G →* Q) (hπ : MDifferentiableAt I J π 1) (hsmul : ∀ (g : G) (x : M), g • x = π g • x)
    (hπs : Surjective π) (hdπ : Surjective (π.groupLieAlgebraMap I J)) (x₀ : M) :
    ∃! ν : M → Module.Dual ℝ (GroupLieAlgebra J Q), σ.HamiltonianTorusData ν ∧
      ∀ x, (ν x).comp (π.groupLieAlgebraMap I J).toLinearMap = μ x - μ x₀ := by
  choose ν hν using sub_mem_range_dualMap h π hπ hsmul hdπ x₀
  simp only [LinearMap.dualMap_apply'] at hν
  have hνμ : (fun x ↦ (ν x).comp (π.groupLieAlgebraMap I J).toLinearMap) =
      fun x ↦ μ x + -μ x₀ := funext fun x ↦ by rw [hν, sub_eq_add_neg]
  refine ⟨ν, ⟨⟨IsEquivariantMomentMap.of_comp_monoidHom π hπ hsmul hπs hdπ ?_, fun q ↦ ?_⟩, hν⟩,
    fun ν' hν' ↦ funext fun x ↦ (LinearMap.cancel_right hdπ).1 ((hν'.2 x).trans (hν x).symm)⟩
  · rw [hνμ]
    exact (h.add_const (-μ x₀)).toIsEquivariantMomentMap
  · obtain ⟨g, rfl⟩ := hπs q
    simpa only [hsmul] using h.mpullback_smul g

end Descent

section EffectiveQuotient

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *Hamiltonian torus data descend to the effective quotient.* Let a commutative Lie group
{lean}`G` act on a preconnected manifold $`(M, \sigma)` with Hamiltonian torus data and moment map
{lean}`μ`, and let $`K` be the kernel of the action, a closed subgroup when {lean}`M` is Hausdorff
({name}`TauCeti.isClosed_ker_toPermHom`). The quotient Lie group $`G / K` acts smoothly and
faithfully on {lean}`M`, and for every base point {lean}`x₀` there is a unique moment map $`\nu` of
Hamiltonian torus data for $`G / K` with $`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)` for all $`x`,
where $`d\pi` is the differential at the identity of the projection $`\pi : G \to G / K`. -/
theorem existsUnique_quotientKerToPermHom [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (hK : IsClosed ((toPermHom G M).ker : Set G)) (x₀ : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
    haveI := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') (M := M) hK
    ∃! ν : M → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I
        (toPermHom G M).ker) (G ⧸ (toPermHom G M).ker)),
      σ.HamiltonianTorusData ν ∧ ∀ x, (ν x).comp ((QuotientGroup.mk' (toPermHom G M).ker)
        |>.groupLieAlgebraMap I 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
        |>.toLinearMap) = μ x - μ x₀ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') (M := M) hK
  exact h.existsUnique_comp_eq_sub _
    ((Subgroup.contMDiff_quotientMk (I := I) hK).mdifferentiableAt (by simp))
    (fun g x ↦ (quotientKerToPermHom_mk_smul G M g x).symm) (QuotientGroup.mk'_surjective _)
    (Subgroup.surjective_groupLieAlgebraMap_mk' hK) x₀

end EffectiveQuotient

end TauCeti.SmoothTwoForm.HamiltonianTorusData

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [BoundarylessManifold I' M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The dimension of the effective quotient.* For a moment map {lean}`μ` of a smooth action of a
Lie group {lean}`G` on a preconnected Hausdorff boundaryless manifold with a nondegenerate form, the
effective quotient $`G / K`, $`K` the kernel of the action, has the dimension of the affine span of
$`\mu(M)`: both are $`\dim G - \dim K`. -/
theorem finrank_quotientModelSpace_ker_toPermHom
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate) :
    Module.finrank ℝ (Subgroup.QuotientModelSpace I (toPermHom G M).ker) =
      Module.finrank ℝ (vectorSpan ℝ (range μ)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hK : IsClosed ((toPermHom G M).ker : Set G) := isClosed_ker_toPermHom G M fun x ↦
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).continuous
  have h₁ := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I _ hK
  have h₂ := h.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker hσ
  -- The Lie algebra of `G` is its model space, and a Lie subalgebra has the dimension of its
  -- underlying submodule.
  have h₃ : Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E :=
    finrank_tangentSpace (1 : G)
  have h₄ : Module.finrank ℝ
      (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker).toSubmodule =
        Module.finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker) := rfl
  omega

end TauCeti.SmoothTwoForm.IsMomentMap
