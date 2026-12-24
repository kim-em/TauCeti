/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the preimage of a closed subgroup

Let $`f : G \to G'` be a smooth homomorphism of finite-dimensional real Lie groups, with Lie map
$`df : \mathfrak{g} \to \mathfrak{g}'` ({name}`lieMap`), and let $`K' \le G'` be a closed subgroup.
A smooth homomorphism intertwines the exponentials, $`f(\exp X) = \exp(\operatorname{df}(X))`
({name}`map_lieExp`), so the one-parameter subgroup of $`X` lies in the preimage $`f^{-1}(K')`
exactly when that of $`\operatorname{df}(X)` lies in $`K'`. Hence the Lie algebra of the preimage is
the preimage of the Lie algebra:

$`\operatorname{Lie}(f^{-1}(K')) = df^{-1}(\operatorname{Lie}(K'))`

({forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_comap`).

When $`df` is bijective, for instance when $`f` is a covering homomorphism or a quotient map by a
discrete normal subgroup, $`df` therefore restricts to a linear isomorphism
$`\operatorname{Lie}(f^{-1}(K')) \simeq \operatorname{Lie}(K')`
({forward}`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`). This is how the Lie algebra of a maximal
torus of a group is compared with that of the corresponding torus of a central quotient of the
group.

## Main results

* {forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_comap`: the Lie algebra of $`f^{-1}(K')` is
  $`df^{-1}(\operatorname{Lie}(K'))`.
* {forward}`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`: for bijective $`df`, the restriction of
  $`df` as a linear isomorphism from the Lie algebra of $`f^{-1}(K')` onto that of $`K'`.
* {forward}`TauCeti.Lie.lieExp_lieSubalgebraOfSubgroupComapEquiv`: this isomorphism intertwines the
  exponentials through $`f`, $`\exp(\operatorname{df}(X)) = f(\exp X)`.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter I, § 3.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G']

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- *The Lie algebra of the preimage of a closed subgroup* under a smooth homomorphism {lean}`f` is
the preimage of its Lie algebra under the Lie map $`df`. -/
theorem lieSubalgebraOfSubgroup_comap (f : ContMDiffMonoidMorphism I I' ∞ G G')
    {K' : Subgroup G'} (hK' : IsClosed (K' : Set G')) :
    lieSubalgebraOfSubgroup (I := I) (K'.comap f.toMonoidHom) =
      (lieSubalgebraOfSubgroup (I := I') K').comap (lieMap f) := by
  have hK : IsClosed ((K'.comap f.toMonoidHom : Subgroup G) : Set G) :=
    hK'.preimage f.contMDiff_toFun.continuous
  ext X
  rw [LieSubalgebra.mem_comap, mem_lieSubalgebraOfSubgroup hK, mem_lieSubalgebraOfSubgroup hK']
  refine forall_congr' fun t ↦ ?_
  rw [Subgroup.mem_comap, ContMDiffMonoidMorphism.coe_toMonoidHom, map_lieExp, map_smul]

/-- For a smooth homomorphism {lean}`f` with bijective Lie map, the Lie map restricted to a linear
isomorphism from the Lie algebra of the preimage $`f^{-1}(K')` of a closed subgroup onto the Lie
algebra of {lean}`K'` ({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_comap`). -/
def lieSubalgebraOfSubgroupComapEquiv (f : ContMDiffMonoidMorphism I I' ∞ G G')
    (hf : Function.Bijective (lieMap f)) {K' : Subgroup G'} (hK' : IsClosed (K' : Set G')) :
    (lieSubalgebraOfSubgroup (I := I) (K'.comap f.toMonoidHom)).toSubmodule ≃ₗ[ℝ]
      (lieSubalgebraOfSubgroup (I := I') K').toSubmodule :=
  ((LieEquiv.ofBijective (lieMap f) hf).ofSubalgebras _ _ <| by
    ext Y
    rw [lieSubalgebraOfSubgroup_comap f hK', LieSubalgebra.mem_map]
    refine ⟨fun ⟨_, hX, hXY⟩ ↦ hXY ▸ hX, fun hY ↦ ?_⟩
    obtain ⟨X, rfl⟩ := hf.2 Y
    exact ⟨X, hY, rfl⟩).toLinearEquiv

/-- {lean}`lieSubalgebraOfSubgroupComapEquiv f hf hK'` acts as the Lie map of {lean}`f`. -/
@[simp]
theorem coe_lieSubalgebraOfSubgroupComapEquiv_apply (f : ContMDiffMonoidMorphism I I' ∞ G G')
    (hf : Function.Bijective (lieMap f)) {K' : Subgroup G'} (hK' : IsClosed (K' : Set G'))
    (X : (lieSubalgebraOfSubgroup (I := I) (K'.comap f.toMonoidHom)).toSubmodule) :
    (lieSubalgebraOfSubgroupComapEquiv f hf hK' X : LeftInvariantDerivation I' G') =
      lieMap f X :=
  (rfl)

/-- The inverse of {lean}`lieSubalgebraOfSubgroupComapEquiv f hf hK'` acts as the inverse of the Lie
map of {lean}`f`. -/
@[simp]
theorem coe_lieSubalgebraOfSubgroupComapEquiv_symm_apply (f : ContMDiffMonoidMorphism I I' ∞ G G')
    (hf : Function.Bijective (lieMap f)) {K' : Subgroup G'} (hK' : IsClosed (K' : Set G'))
    (Y : (lieSubalgebraOfSubgroup (I := I') K').toSubmodule) :
    ((lieSubalgebraOfSubgroupComapEquiv f hf hK').symm Y : LeftInvariantDerivation I G) =
      (LieEquiv.ofBijective (lieMap f) hf).symm Y :=
  (rfl)

/-- The isomorphism {lean}`lieSubalgebraOfSubgroupComapEquiv f hf hK'` intertwines the exponentials
of $`f^{-1}(K')` and {lean}`K'` through {lean}`f`: $`\exp(e(X)) = f(\exp(X))`. -/
theorem lieExp_lieSubalgebraOfSubgroupComapEquiv (f : ContMDiffMonoidMorphism I I' ∞ G G')
    (hf : Function.Bijective (lieMap f)) {K' : Subgroup G'} (hK' : IsClosed (K' : Set G'))
    (X : (lieSubalgebraOfSubgroup (I := I) (K'.comap f.toMonoidHom)).toSubmodule) :
    lieExp (I := I')
        (lieSubalgebraOfSubgroupComapEquiv f hf hK' X : LeftInvariantDerivation I' G') =
      f (lieExp (I := I) (X : LeftInvariantDerivation I G)) := by
  rw [coe_lieSubalgebraOfSubgroupComapEquiv_apply, map_lieExp]

end TauCeti.Lie
