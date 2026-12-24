/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Topology.Homotopy.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# Simply connected commutative Lie groups are vector groups

Let $`G` be a connected commutative finite-dimensional real Lie group with Lie algebra
$`\mathfrak{g}`. Its exponential $`\exp : \mathfrak{g} \to G` is an open surjective homomorphism
whose kernel $`\Lambda` is discrete, so it identifies $`G` with $`\mathfrak{g} / \Lambda`
({name}`TauCeti.lieExpQuotientKerContinuousAddEquiv`). The quotient map of a topological group by a
discrete subgroup is a covering map, so the exponential is a covering map
({forward}`TauCeti.isCoveringMap_lieExp`), and so is the exponential {name}`mulInvariantExp`, a map
$`E \to G` of the tangent space $`E` at the identity
({forward}`TauCeti.isCoveringMap_mulInvariantExp`). Hence every continuous map from a simply
connected, locally path-connected space to $`G` is the exponential of a continuous map to $`E`
({forward}`TauCeti.exists_continuous_mulInvariantExp_eq`).

A covering map from the path-connected vector space $`\mathfrak{g}` onto a simply connected space is
injective. So when $`G` is simply connected the kernel of the exponential is trivial, and the
exponential is an isomorphism of topological groups $`\mathfrak{g} \simeq_{t+} G`
({forward}`TauCeti.lieExpContinuousAddEquiv`): a simply connected commutative Lie group is its Lie
algebra, a real vector space $`\mathbb{R}^r`. This is how the centre factor of the universal cover
of a compact Lie group is identified with $`\mathbb{R}^r`.

The circle shows that simple connectivity is needed: its exponential $`\mathbb{R} \to S^1` is a
covering map with kernel $`2\pi\mathbb{Z}`.

## Main results

* {forward}`TauCeti.isCoveringMap_lieExp`, {forward}`TauCeti.isCoveringMap_mulInvariantExp`: the
  exponential of a connected commutative Lie group is a covering map.
* {forward}`TauCeti.exists_continuous_mulInvariantExp_eq`: continuous maps from simply connected,
  locally path-connected spaces lift through the exponential.
* {forward}`TauCeti.lieExp_bijective_of_simplyConnectedSpace`: the exponential of a simply connected
  commutative Lie group is bijective.
* {forward}`TauCeti.lieExpContinuousAddEquiv`: a simply connected commutative Lie group is
  isomorphic to its Lie algebra as a topological group, through the exponential.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter I, § 3 (The Exponential Map).
* J. Hilgert and K.-H. Neeb, _Structure and Geometry of Lie Groups_, Springer (2012),
  Proposition 9.5.6 (simply connected abelian Lie groups are vector groups).
-/

public section

noncomputable section

namespace TauCeti

open Function
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  [IsMulCommutative G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The exponential of a connected commutative Lie group is a covering map.* It is an open
continuous surjective homomorphism, hence a quotient map, and its kernel is discrete. -/
theorem isCoveringMap_lieExp [PreconnectedSpace G] : IsCoveringMap (lieExp (I := I) (G := G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h := ((isOpenMap_lieExpAddMonoidHom (I := I) (G := G)).isQuotientMap
    (continuous_lieExpAddMonoidHom (I := I) (G := G))
    lieExpAddMonoidHom_surjective_of_preconnectedSpace
    ).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance) |>.isCoveringMap
  rw [coe_lieExpAddMonoidHom] at h
  exact h

/-- *The tangent-space exponential of a connected commutative Lie group is a covering map*:
$`\operatorname{mulInvariantExp} : E \to G`, on the tangent space {lean}`E` at the identity. -/
theorem isCoveringMap_mulInvariantExp [PreconnectedSpace G] :
    IsCoveringMap fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h := ((isOpenMap_mulInvariantExpAddMonoidHom (I := I) (G := G)).isQuotientMap
    (continuous_mulInvariantExpAddMonoidHom (I := I) (G := G))
    mulInvariantExpAddMonoidHom_surjective
    ).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance) |>.isCoveringMap
  rw [coe_mulInvariantExpAddMonoidHom] at h
  exact h

/-- *Lifting maps through the exponential.* A continuous map {lean}`f` from a simply connected,
locally path-connected space into a connected commutative Lie group {lean}`G` is $`\exp \circ k` for
a continuous map $`k` into the tangent space {lean}`E` at the identity. -/
theorem exists_continuous_mulInvariantExp_eq [PreconnectedSpace G] {Z : Type*}
    [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] {f : Z → G}
    (hf : Continuous f) :
    ∃ k : Z → E, Continuous k ∧
      ∀ z, mulInvariantExp (I := I) (G := G) (k z : GroupLieAlgebra I G) = f z := by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨v, hv⟩ := mulInvariantExpAddMonoidHom_surjective (I := I) (G := G)
    (Additive.ofMul (f z₀))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_mulInvariantExp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ z₀ v (by simpa using hv)
  exact ⟨F, F.continuous, congrFun hF⟩

variable [SimplyConnectedSpace G]

/-- *The exponential of a simply connected commutative Lie group is bijective.* It is a covering
map from the path-connected Lie algebra onto a simply connected space. -/
theorem lieExp_bijective_of_simplyConnectedSpace : Bijective (lieExp (I := I) (G := G)) :=
  ⟨isCoveringMap_lieExp.injective, lieExp_surjective_of_preconnectedSpace⟩

/-- *A simply connected commutative Lie group is its Lie algebra.* The exponential is an
isomorphism of topological groups from the additive group of the Lie algebra, a finite-dimensional
real vector space, onto the group. -/
def lieExpContinuousAddEquiv : LeftInvariantDerivation I G ≃ₜ+ Additive G :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ContinuousAddEquiv.mk'
    ((Equiv.ofBijective (lieExpAddMonoidHom (I := I) (G := G)) (by
      rw [coe_lieExpAddMonoidHom]
      exact Additive.ofMul.bijective.comp lieExp_bijective_of_simplyConnectedSpace)
      ).toHomeomorphOfContinuousOpen
      (continuous_lieExpAddMonoidHom (I := I) (G := G))
      (isOpenMap_lieExpAddMonoidHom (I := I) (G := G)))
    (map_add (lieExpAddMonoidHom (I := I) (G := G)))

@[simp]
theorem lieExpContinuousAddEquiv_apply (X : LeftInvariantDerivation I G) :
    lieExpContinuousAddEquiv (I := I) (G := G) X = Additive.ofMul (lieExp X) :=
  lieExpAddMonoidHom_apply X

@[simp]
theorem lieExpContinuousAddEquiv_symm_apply (X : LeftInvariantDerivation I G) :
    (lieExpContinuousAddEquiv (I := I) (G := G)).symm (Additive.ofMul (lieExp X)) = X := by
  rw [← lieExpContinuousAddEquiv_apply, ContinuousAddEquiv.symm_apply_apply]

@[simp]
theorem lieExp_lieExpContinuousAddEquiv_symm_apply (g : Additive G) :
    lieExp ((lieExpContinuousAddEquiv (I := I) (G := G)).symm g) = Additive.toMul g :=
  congrArg Additive.toMul
    ((lieExpContinuousAddEquiv_apply _).symm.trans (ContinuousAddEquiv.apply_symm_apply _ g))

end TauCeti
