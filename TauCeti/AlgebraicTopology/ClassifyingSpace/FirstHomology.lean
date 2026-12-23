/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The first homology of a classifying space

For every group $`G`, the first singular homology group with integer coefficients of Milnor's
classifying space $`\operatorname{classifyingSpace}(G)` is the abelianization of $`G`
({forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv`). The isomorphism is the composite of the
Hurewicz isomorphism $`H_1(BG; \mathbb{Z}) \cong \pi_1(BG)^{\mathrm{ab}}`
({name}`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`) with the abelianization of the identification
$`\pi_1(BG) \cong G` of {name}`TauCeti.classifyingSpaceFundamentalGroupMulEquiv`, so the class of a
loop at the base point goes to the class of the group element the loop represents there. It is
natural in $`G`: the map of classifying spaces induced by a group homomorphism $`\varphi : G \to H`
acts on first homology as the map $`G^{\mathrm{ab}} \to H^{\mathrm{ab}}` induced by $`\varphi`.

Mathlib computes the first group homology with trivial coefficients $`A` as
$`G^{\mathrm{ab}} \otimes A` ({name}`groupHomology.H1AddEquivOfIsTrivial`). For $`A = \mathbb{Z}`
this identifies the topological and the algebraic first homology of $`G`
({forward}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`): the class of a loop
representing $`g` goes to the class of the $`1`-chain $`g`.

Singular chains with integer coefficients are defined on spaces in the lowest universe, so $`G` is
a group in {lean}`Type`.

## Main definitions

* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv`: the isomorphism
  $`H_1(BG; \mathbb{Z}) \simeq_{+} G^{\mathrm{ab}}`.
* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`: the isomorphism
  $`H_1(BG; \mathbb{Z}) \simeq_{+} H_1(G, \mathbb{Z})` with Mathlib's group homology of the trivial
  module.

## Main results

* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv`,
  {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv_loopClass`,
  {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv_symm_ofMul_of`: the class of a loop
  representing $`g` corresponds to the class of $`g`.
* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap_hurewiczHomologyAddEquiv`: a
  map into the classifying space sends the class of a loop to the class of the group element its
  image represents, after a change of base point.
* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap`: naturality in the group.
* {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology_hurewiczHomologyAddEquiv`,
  {forward}`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology_loopClass`: the class of a
  loop representing $`g` corresponds to the class of the $`1`-chain $`g`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 2A.1 for the
  Hurewicz isomorphism in degree one, and Section 1.B for $`K(G, 1)` spaces.
* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Sections II.3 and II.4.
-/

public section

noncomputable section

open CategoryTheory TauCeti.HurewiczOne

namespace TauCeti

variable (G : Type) [Group G]

/-- *The first homology of the classifying space is the abelianization.* The first singular homology
group with integer coefficients of {lean}`classifyingSpace G` is $`G^{\mathrm{ab}}`: the Hurewicz
isomorphism followed by the abelianization of {lean}`classifyingSpaceFundamentalGroupMulEquiv G`. -/
def classifyingSpaceFirstHomologyAddEquiv :
    ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).homology 1 ≃+
      Additive (Group.Abelianization G) :=
  (hurewiczHomologyAddEquiv (X := TopCat.of (classifyingSpace G))
      (classifyingSpaceBasepoint G) (.refl ℤ)).symm.trans
    (MulEquiv.toAdditive (classifyingSpaceFundamentalGroupMulEquiv G).abelianizationCongr)

variable {G}

/-- The Hurewicz class of a loop at the base point corresponds to the class of the group element
the loop represents under {name}`classifyingSpaceFundamentalGroupMulEquiv`. -/
@[simp]
theorem classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv
    (γ : FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    classifyingSpaceFirstHomologyAddEquiv G
        (hurewiczHomologyAddEquiv (X := TopCat.of (classifyingSpace G))
          (classifyingSpaceBasepoint G) (.refl ℤ) (Additive.ofMul (Group.Abelianization.of γ))) =
      Additive.ofMul (Group.Abelianization.of (classifyingSpaceFundamentalGroupMulEquiv G γ)) := by
  rw [classifyingSpaceFirstHomologyAddEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact congrArg Additive.ofMul (Group.abelianizationCongr_of _ γ)

/-- The singular homology class of a loop {lean}`p` at the base point corresponds to the class of
the group element {lean}`p` represents under {name}`classifyingSpaceFundamentalGroupMulEquiv`. -/
theorem classifyingSpaceFirstHomologyAddEquiv_loopClass
    (p : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G)) :
    classifyingSpaceFirstHomologyAddEquiv G
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (classifyingSpace G)) p)) =
      Additive.ofMul (Group.Abelianization.of (classifyingSpaceFundamentalGroupMulEquiv G
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) := by
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk,
    classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv]

/-- The class of {lean}`g` in $`G^{\mathrm{ab}}` corresponds to the Hurewicz class of a loop
representing {lean}`g`. -/
theorem classifyingSpaceFirstHomologyAddEquiv_symm_ofMul_of (g : G) :
    (classifyingSpaceFirstHomologyAddEquiv G).symm (Additive.ofMul (Group.Abelianization.of g)) =
      hurewiczHomologyAddEquiv (X := TopCat.of (classifyingSpace G))
        (classifyingSpaceBasepoint G) (.refl ℤ)
        (Additive.ofMul
          (Group.Abelianization.of ((classifyingSpaceFundamentalGroupMulEquiv G).symm g))) := by
  rw [AddEquiv.symm_apply_eq, classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv,
    MulEquiv.apply_symm_apply]

/-- *Maps into the classifying space on first homology.* For a continuous map {lean}`f` from a
path-connected space to {lean}`classifyingSpace G` and a path {lean}`γ` from {lean}`f x` to the base
point, the map induced by {lean}`f` on integral first homology sends the Hurewicz class of a loop
{lean}`a` at {lean}`x` to the class of the group element represented by $`f \circ a`, moved to the
base point along {lean}`γ`. -/
theorem classifyingSpaceFirstHomologyAddEquiv_homologyMap_hurewiczHomologyAddEquiv
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (f : C(X, classifyingSpace G))
    {x : X} (γ : Path (f x) (classifyingSpaceBasepoint G)) (a : FundamentalGroup X x) :
    classifyingSpaceFirstHomologyAddEquiv G
        ((HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom f)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of X) x (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of a)))) =
      Additive.ofMul (Group.Abelianization.of (classifyingSpaceFundamentalGroupMulEquiv G
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f x a)))) := by
  rw [homologyMap_hurewiczHomologyAddEquiv, toMul_ofMul, Group.Abelianization.map_of]
  simp only [TopCat.hom_ofHom]
  rw [← hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath γ,
    classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv]

/-- *The first homology of the classifying space is natural in the group.* Under the identifications
{name}`classifyingSpaceFirstHomologyAddEquiv` of $`H_1(BG; \mathbb{Z})` with $`G^{\mathrm{ab}}` and
of $`H_1(BH; \mathbb{Z})` with $`H^{\mathrm{ab}}`, the map induced on first homology by
{lean}`φ.classifyingSpaceMap` is the map of abelianizations induced by {lean}`φ`. -/
theorem classifyingSpaceFirstHomologyAddEquiv_homologyMap {H : Type} [Group H] (φ : G →* H)
    (x : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).homology 1) :
    classifyingSpaceFirstHomologyAddEquiv H
        ((HomologicalComplex.homologyMap
          ((singularChains ℤ).map (TopCat.ofHom φ.classifyingSpaceMap)) 1).hom x) =
      (Group.Abelianization.map φ).toAdditive (classifyingSpaceFirstHomologyAddEquiv G x) := by
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (classifyingSpace G))
    (classifyingSpaceBasepoint G) (.refl ℤ)).surjective x
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  -- `Group.Abelianization G` is the quotient of `G` by its commutator subgroup and
  -- `Group.Abelianization.of`
  -- is `QuotientGroup.mk'`; Mathlib states no surjectivity lemma for `Group.Abelianization.of`
  -- itself.
  obtain ⟨γ, rfl⟩ : ∃ γ, Group.Abelianization.of γ = a := QuotientGroup.mk'_surjective _ a
  rw [homologyMap_hurewiczHomologyAddEquiv_mapOfEq _ φ.classifyingSpaceMap_basepoint,
    toMul_ofMul, Group.Abelianization.map_of,
    classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv,
    classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv]
  -- `TopCat.ofHom φ.classifyingSpaceMap` has underlying continuous map `φ.classifyingSpaceMap`
  -- by `TopCat.hom_ofHom`, which `rw` cannot reach under the dependent base point proof.
  simp only [TopCat.hom_ofHom, MonoidHom.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of]

open groupHomology

variable (G)

/-- *The first homology of the classifying space is the first group homology.* The first singular
homology group with integer coefficients of {lean}`classifyingSpace G` is Mathlib's first group
homology of {lean}`G` with trivial coefficients in $`\mathbb{Z}`: the composite of
{lean}`classifyingSpaceFirstHomologyAddEquiv G` with the identification of $`H_1(G, \mathbb{Z})`
with $`G^{\mathrm{ab}} \otimes \mathbb{Z}` of {name}`groupHomology.H1AddEquivOfIsTrivial`. -/
def classifyingSpaceFirstHomologyAddEquivGroupHomology :
    ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).homology 1 ≃+
      groupHomology (Rep.trivial ℤ G ℤ) 1 :=
  (classifyingSpaceFirstHomologyAddEquiv G).trans
    ((TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv.symm.trans
      (H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm)

variable {G}

/-- The comparison with first group homology is the abelianization computation followed by
Mathlib's trivial-coefficient group-homology isomorphism. -/
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_apply
    (x : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).homology 1) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology G x =
      (H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm
        ((TensorProduct.rid ℤ (Additive (Group.Abelianization G))).symm
          (classifyingSpaceFirstHomologyAddEquiv G x)) :=
  (rfl)

/-- The Hurewicz class of a loop at the base point representing $`g` corresponds to the class in
$`H_1(G, \mathbb{Z})` of the $`1`-cycle $`g` with coefficient $`1`. -/
@[simp]
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_hurewiczHomologyAddEquiv
    (γ : FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology G
        (hurewiczHomologyAddEquiv (X := TopCat.of (classifyingSpace G))
          (classifyingSpaceBasepoint G) (.refl ℤ) (Additive.ofMul (Group.Abelianization.of γ))) =
      H1π (Rep.trivial ℤ G ℤ) ((cycles₁IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).inv
        (Finsupp.single (classifyingSpaceFundamentalGroupMulEquiv G γ) 1)) := by
  rw [classifyingSpaceFirstHomologyAddEquivGroupHomology, AddEquiv.trans_apply,
    classifyingSpaceFirstHomologyAddEquiv_hurewiczHomologyAddEquiv, AddEquiv.trans_apply]
  exact H1AddEquivOfIsTrivial_symm_tmul (A := Rep.trivial ℤ G ℤ) _ 1

/-- The singular homology class of a loop {lean}`p` at the base point corresponds to the class in
$`H_1(G, \mathbb{Z})` of the $`1`-cycle, with coefficient $`1`, at the group element that {lean}`p`
represents under {name}`classifyingSpaceFundamentalGroupMulEquiv`. -/
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_loopClass
    (p : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G)) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology G
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (classifyingSpace G)) p)) =
      H1π (Rep.trivial ℤ G ℤ) ((cycles₁IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).inv
        (Finsupp.single (classifyingSpaceFundamentalGroupMulEquiv G
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) 1)) := by
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk,
    classifyingSpaceFirstHomologyAddEquivGroupHomology_hurewiczHomologyAddEquiv]

end TauCeti
