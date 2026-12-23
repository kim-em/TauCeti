/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of a CW $`K(G, 1)` with trivial coefficients

Let $`X` be an aspherical Hausdorff CW complex, based at an arbitrary point $`x`, with fundamental
group identified with $`G` by $`\Psi : \pi_1(X, x) \simeq_{*} G`. This file defines the comparison
$`H_n(X; k) \cong H_n(G, k)` of the singular homology of $`X` with Mathlib's group homology of the
trivial representation $`k`, for every commutative ring $`k` and every degree $`n`
({forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology`). It is the map induced on
homology by the pointed comparison {name}`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv` with
Milnor's classifying space, followed by
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`.

Some isomorphism of this kind follows from the homotopy invariance of singular homology alone, since
$`X` is homotopy equivalent to $`\operatorname{classifyingSpace}(G)`. The point of this file is that
the comparison is a definite function of $`(X, x, \Psi)`: the homology of a $`K(G, 1)` is written
$`H_n(G)` (Hatcher, Section 2.2), and this is the identification that justifies the notation,
functorially.

* It is computed by any pointed map $`X \to \operatorname{classifyingSpace}(G)` inducing $`\Psi`,
  since such maps are homotopic relative to the base point
  ({forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_eq`).
* On Milnor's model with its own identification of the fundamental group it is the isomorphism
  {name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology` on the nose
  ({forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_classifyingSpace`).
* It is natural along pointed maps compatible with a homomorphism of groups
  ({forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_naturality`).
* Changing $`\Psi` by an isomorphism $`\alpha` of groups changes it by the change-of-group map
  {name}`groupHomology.map` along $`\alpha`
  ({forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_trans_hom`). So it depends on
  $`\Psi`, and not only on $`X`, whenever an automorphism of $`G` acts nontrivially on $`H_n(G, k)`.

## Main definitions and results

* {forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology`: $`H_n(X; k) \cong H_n(G, k)` for
  an aspherical Hausdorff CW complex $`X` with $`\pi_1(X, x)` identified with $`G`.
* {forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_naturality`: its naturality in
  $`(X, \Psi)`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B and Section 2.2.
* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter II, Section 4.
-/

public section

open CategoryTheory FundamentalGroup

universe u

namespace TauCeti.IsAspherical

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {x : X} (hX : IsAspherical X x)
  (Ψ : FundamentalGroup X x ≃* G) (k : Type u) [CommRing k] (n : ℕ)

/-- *The homology of a CW $`K(G, 1)` is the group homology of {lean}`G`.* For an aspherical
Hausdorff CW complex {lean}`X` whose fundamental group at {lean}`x` is identified with {lean}`G` by
{lean}`Ψ`, the singular homology $`H_n(X; k)` is Mathlib's group homology $`H_n(G, k)` of the
trivial representation: the map induced by the pointed comparison
{name}`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`, followed by
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. It depends only on $`(X, x, \Psi)`
({forward}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_eq`). -/
noncomputable def singularHomologyIsoGroupHomology :
    ((singularChains k).obj (TopCat.of X)).homology n ≅ groupHomology (Rep.trivial k G k) n :=
  (hX.classifyingSpaceHomotopyEquiv Ψ).singularHomologyIso (ModuleCat.of k k) n ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomology k G n

/-- *The comparison is computed by any pointed map inducing {lean}`Ψ`.* If
{lean}`c : X → classifyingSpace G` sends {lean}`x` to the base point and induces {lean}`Ψ` on
fundamental groups, then {name}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` is the map
{lean}`c` induces on homology, followed by
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
theorem singularHomologyIsoGroupHomology_hom_eq {c : C(X, classifyingSpace G)}
    (hc : c x = classifyingSpaceBasepoint G)
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) = Ψ a) :
    (hX.singularHomologyIsoGroupHomology Ψ k n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom c)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom :=
  -- `Iso.trans_hom` does not rewrite here: the two isomorphisms are composed along the
  -- definitional equality `TauCeti.singularHomologyFunctor_obj_obj`.
  congrArg (· ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom)
    ((((hX.classifyingSpaceHomotopyEquiv Ψ).singularHomologyIso_hom (ModuleCat.of k k) n).trans
      (singularHomologyFunctor_obj_map_eq_homologyMap (ModuleCat.of k k) n _)).trans
      (ContinuousMap.Homotopic.homologyMap_singularChains_map_eq k n
        (hX.homotopicRel_classifyingSpaceHomotopyEquiv Ψ hc hcΨ).homotopic))

/-- *On Milnor's model the comparison is the pinned isomorphism.* For
$`X = \operatorname{classifyingSpace}(G)`, based at its base point, with the identification
{lean}`classifyingSpaceFundamentalGroupMulEquiv G`,
{name}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` is
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
@[simp]
theorem singularHomologyIsoGroupHomology_classifyingSpace
    (h : IsAspherical (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    h.singularHomologyIsoGroupHomology (classifyingSpaceFundamentalGroupMulEquiv G) k n =
      classifyingSpaceSingularHomologyIsoGroupHomology k G n := by
  ext1
  rw [h.singularHomologyIsoGroupHomology_hom_eq _ k n (c := .id _) (ContinuousMap.id_apply _)
    fun a ↦ by rw [mapOfEq_id], TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

/-- *Naturality of the comparison.* Let {lean}`X` and {lean}`Y` be aspherical Hausdorff CW complexes
with fundamental groups identified with {lean}`G` and {lean}`H` by {lean}`Ψ` and {lean}`Ψ'`,
$`f : X \to Y` a pointed map and {lean}`φ : G →* H` a homomorphism with
$`\Psi' \circ \pi_1(f) = \varphi \circ \Psi`. Then the comparisons
{name}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` carry the map {lean}`f` induces on
singular homology to the change-of-group map {name}`groupHomology.map` along {lean}`φ`, with the
identity on the trivial coefficients {lean}`k`. -/
@[reassoc]
theorem singularHomologyIsoGroupHomology_hom_naturality {H : Type u} [Group H] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) n ≫
        (hY.singularHomologyIsoGroupHomology Ψ' k n).hom =
      (hX.singularHomologyIsoGroupHomology Ψ k n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  -- Both `cY ∘ f` and `Bφ ∘ cX` are pointed maps `X → BH` inducing `φ ∘ Ψ`, so `cY ∘ f` computes
  -- the comparison for `X` followed by `groupHomology.map φ`, through the naturality of the
  -- comparison for Milnor's model.
  have hhomotopic :=
    (hX.homotopicRel_classifyingSpaceMap_comp_classifyingSpaceHomotopyEquiv Ψ hY Ψ' hf hφ).homotopic
  set cX := (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
  set cY := (hY.classifyingSpaceHomotopyEquiv Ψ').toFun
  have hcX := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcY := hY.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ'
  rw [hY.singularHomologyIsoGroupHomology_hom_eq Ψ' k n hcY
      (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hY Ψ'),
    hX.singularHomologyIsoGroupHomology_hom_eq Ψ k n hcX
      (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ),
    Category.assoc, ← MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality]
  simp only [← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, hhomotopic.homologyMap_singularChains_map_eq k n]

/-- The inverse comparisons {name}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` carry the
change-of-group map {name}`groupHomology.map` along {lean}`φ` to the map induced on singular
homology by a pointed map {lean}`f` with $`\Psi' \circ \pi_1(f) = \varphi \circ \Psi`. -/
@[reassoc]
theorem singularHomologyIsoGroupHomology_inv_naturality {H : Type u} [Group H] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n ≫ (hY.singularHomologyIsoGroupHomology Ψ' k n).inv =
      (hX.singularHomologyIsoGroupHomology Ψ k n).inv ≫
        HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) n := by
  rw [Iso.comp_inv_eq, Category.assoc,
    hX.singularHomologyIsoGroupHomology_hom_naturality Ψ k n hY Ψ' hf hφ, Iso.inv_hom_id_assoc]

/-- *Changing the identification of the fundamental group.* Composing {lean}`Ψ` with an isomorphism
of groups {lean}`α : G ≃* H` composes the comparison
{name}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` with the change-of-group map
{name}`groupHomology.map` along {lean}`α`. -/
theorem singularHomologyIsoGroupHomology_trans_hom {H : Type u} [Group H] (α : G ≃* H) :
    (hX.singularHomologyIsoGroupHomology (Ψ.trans α) k n).hom =
      (hX.singularHomologyIsoGroupHomology Ψ k n).hom ≫
        groupHomology.map α.toMonoidHom (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  rw [← hX.singularHomologyIsoGroupHomology_hom_naturality Ψ k n hX (Ψ.trans α)
    (ContinuousMap.id_apply x)
      fun a ↦ by rw [mapOfEq_id, MulEquiv.trans_apply, MulEquiv.coe_toMonoidHom],
    TopCat.ofHom_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    Category.id_comp]

end TauCeti.IsAspherical
