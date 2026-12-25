/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.ArtinLowDegree
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Conjugation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Naturality
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Character

import TauCeti.Algebra.Module.CharacterModule
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Character
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedComm
import scripts.DocRoles

set_option doc.verso true

/-!
# The abstract Artin map of a class formation

Let $`V \triangleleft U` be a finite normal layer of a class formation with coefficient module $`A`,
and let $`\Gamma = U / V`. In degree $`r = -2`, Tate's theorem for the class formation
({name (full := TauCeti.ClassFieldTheory.ClassFormation.tateIso)}`ClassFormation.tateIso`) is cup
product with the fundamental class, $`H^{-2}(\Gamma, \mathbb{Z}) \simeq H^0(\Gamma, A^V)`. Reading
both sides through the low-degree identifications
$`H^{-2}(\Gamma, \mathbb{Z}) \simeq \Gamma^{\mathrm{ab}}`
({name (full := TauCeti.ClassFieldTheory.NormalLayer.tateHMinusTwoEquivAbelianization)}`NormalLayer.tateHMinusTwoEquivAbelianization`)
and $`H^0(\Gamma, A^V) \simeq A^U / N_{U/V}(A^V)`
({name (full := TauCeti.ClassFieldTheory.NormalLayer.tateHZeroEquivNormQuotient)}`NormalLayer.tateHZeroEquivNormQuotient`)
gives the *Nakayama map* $`\Gamma^{\mathrm{ab}} \simeq A^U / N_{U/V}(A^V)`. The *Artin reciprocity
isomorphism* is its inverse, and the *Artin map* of the layer is the composite
$`A^U \to A^U / N_{U/V}(A^V) \simeq \Gamma^{\mathrm{ab}}`.

All three are ordinary definitions with bodies: Artin reciprocity
{forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinEquiv)}`artinEquiv` is by definition
the inverse of cup product with the fundamental class read through the two low-degree
identifications, not an arbitrary isomorphism between two groups of the same order, and the Artin
map {forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap)}`artinMap` is its composite
with
{name (full := TauCeti.ClassFieldTheory.NormalLayer.normQuotientMk)}`NormalLayer.normQuotientMk`;
this fixes the direction once for every downstream use. The characterizing property
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.cupFundamentalClass_artinMap)}`ClassFormation.cupFundamentalClass_artinMap`,
{forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap_eq_iff)}`ClassFormation.artinMap_eq_iff`)
is that the Artin symbol $`\sigma = \operatorname{artinMap}(a)` of $`a \in A^U` is the unique
$`\sigma \in \Gamma^{\mathrm{ab}}` whose degree $`-2` class cups with the fundamental class to the
zero-dimensional Tate class of $`a`.

The consequences recorded here are the ones that need nothing beyond the isomorphism: the kernel of
the Artin map is exactly the norm subgroup
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.ker_artinMap)}`ClassFormation.ker_artinMap`),
the Artin map is surjective
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.surjective_artinMap)}`ClassFormation.surjective_artinMap`),
the norm quotient has as many elements as $`\Gamma^{\mathrm{ab}}`
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.natCard_normQuotient_eq_natCard_abelianization)}`ClassFormation.natCard_normQuotient_eq_natCard_abelianization`),
and the Artin symbol of $`a` generates $`\Gamma^{\mathrm{ab}}` exactly when the class of $`a`
generates the norm quotient
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.isGenerator_artinMap_iff)}`ClassFormation.isGenerator_artinMap_iff`).

Conjugation by an element $`g` of the ambient group carries the layer to
$`gVg^{-1} \triangleleft gUg^{-1}`. Since Tate's isomorphism commutes with conjugation
({name (full := TauCeti.ClassFieldTheory.ClassFormation.tateIso_conj)}`ClassFormation.tateIso_conj`),
so do the Nakayama map and Artin reciprocity, and the Artin map is equivariant: the Artin symbol of
$`g \cdot a` for the conjugate layer is the conjugate of the Artin symbol of $`a`
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap_conj)}`ClassFormation.artinMap_conj`).

Raising the ground field from $`F` to an intermediate field $`E` of a layer $`K/F` includes the
ground level $`A^U` into $`A^{U'}` and restricts Tate cohomology. Since Tate's isomorphism commutes
with restriction
({name (full := TauCeti.ClassFieldTheory.ClassFormation.tateIso_res)}`ClassFormation.tateIso_res`),
restriction in degree $`-2` is the transfer
$`\operatorname{Gal}(K/F)^{\mathrm{ab}} \to \operatorname{Gal}(K/E)^{\mathrm{ab}}` and restriction
in degree $`0` is the ground-level inclusion, the Artin symbol of $`a \in A^U` over $`E` is the
transfer of its Artin symbol over $`F`
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundInclusion)}`ClassFormation.artinMap_groundInclusion`).
Dually, since Tate's isomorphism commutes with corestriction
({name (full := TauCeti.ClassFieldTheory.ClassFormation.tateIso_cor)}`ClassFormation.tateIso_cor`),
corestriction in degree $`-2` is induced by the inclusion
$`\operatorname{Gal}(K/E) \to \operatorname{Gal}(K/F)` and corestriction in degree $`0` is the
ground-level norm $`N_{E/F}`, the Artin symbol over $`F` of the norm of $`b \in A^{U'}` is the image
of its Artin symbol over $`E`
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundNorm)}`ClassFormation.artinMap_groundNorm`).

For a character $`\chi : \Gamma^{\mathrm{ab}} \to \mathbb{Q}/\mathbb{Z}` with connecting class
$`\delta\chi \in H^2(\Gamma, \mathbb{Z})`, the Artin map satisfies the character formula
$`\chi(\operatorname{artinMap}(a)) = \operatorname{inv}(a_0 \cup \delta\chi)`
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.character_artinMap)}`ClassFormation.character_artinMap`),
and since characters separate the points of $`\Gamma^{\mathrm{ab}}` it is the only homomorphism that
does
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.eq_artinMap_of_character)}`ClassFormation.eq_artinMap_of_character`).
The formula fixes the sign of the degree $`-2` identification: with the opposite sign the same
construction would give the inverse of the classical reciprocity map.

Refining the top field from $`K` to $`L` gives a quotient
$`\operatorname{Gal}(L/F)^{\mathrm{ab}} \to \operatorname{Gal}(K/F)^{\mathrm{ab}}`. Compatibility of
the character cup pairing with inflation, together with the character formula, shows that the Artin
symbol for $`K/F` is the image of the Artin symbol for $`L/F`
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap_quotient)}`ClassFormation.artinMap_quotient`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.ClassFormation.nakayamaNegTwo`: the Nakayama map
  $`\Gamma^{\mathrm{ab}} \simeq A^U / N_{U/V}(A^V)`.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinEquiv`: Artin reciprocity
  $`A^U / N_{U/V}(A^V) \simeq \Gamma^{\mathrm{ab}}`, the inverse of the Nakayama map.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap`: the Artin map
  $`A^U \to \Gamma^{\mathrm{ab}}` of a layer.

## Main statements

* {forward}`TauCeti.ClassFieldTheory.ClassFormation.cupFundamentalClass_artinMap`,
  {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_eq_iff`: the Artin symbol of $`a` is
  the unique element of $`\Gamma^{\mathrm{ab}}` which cups with the fundamental class to the
  zero-dimensional class of $`a`.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.ker_artinMap`,
  {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_eq_zero_iff`: the kernel of the Artin
  map is the norm subgroup.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.surjective_artinMap`: the Artin map is
  surjective.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_conj`: the Artin map commutes with
  conjugation.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundInclusion`: inclusion of ground
  levels corresponds to the transfer of abelianized Galois groups.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundNorm`: the norm between ground
  levels corresponds to the map of abelianized Galois groups induced by inclusion.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.character_artinMap`: the character formula
  $`\chi(\operatorname{artinMap}(a)) = \operatorname{inv}(a_0 \cup \delta\chi)` for the Artin map.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.eq_artinMap_of_character`: the Artin map is the
  only homomorphism satisfying the character formula.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_quotient`: refinement of the top field
  corresponds to the quotient map of abelianized Galois groups.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §§4–5.
* J.-P. Serre, _Local Fields_, Chapter XI, §3.
* J. Neukirch, _Class Field Theory_, Chapter III, §5.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F) (L : NormalLayer G)

/-- The *Nakayama map* $`\Gamma^{\mathrm{ab}} \simeq A^U / N_{U/V}(A^V)` of a finite normal layer of
a class formation: Tate's theorem in degree $`-2`, cup product with the fundamental class, read
through the layer's sign-normalized identification of $`H^{-2}(\Gamma, \mathbb{Z})` with
$`\Gamma^{\mathrm{ab}}` (the negative of the generic one, so that the Artin map satisfies the
character formula) and the canonical identification of $`H^0(\Gamma, A^V)` with the norm quotient.
The codomain {lean}`L.TateH F (-2 + 2)` of {lean}`cf.tateIso L (-2)` is {lean}`L.TateH F 0` because
$`-2 + 2` reduces to $`0`. -/
def nakayamaNegTwo : Additive (Group.Abelianization L.Gal) ≃+ L.NormQuotient F :=
  L.tateHMinusTwoEquivAbelianization.symm.trans
    ((cf.tateIso L (-2)).trans (L.tateHZeroEquivNormQuotient F))

/-- The Nakayama map sends $`\sigma \in \Gamma^{\mathrm{ab}}` to the class in the norm quotient of
the cup product of the degree $`-2` class of {lean}`σ` with the fundamental class. -/
theorem nakayamaNegTwo_apply (σ : Additive (Group.Abelianization L.Gal)) :
    cf.nakayamaNegTwo L σ = L.tateHZeroEquivNormQuotient F
      (cf.cupFundamentalClass L (-2) (L.tateHMinusTwoEquivAbelianization.symm σ)) := by
  rw [nakayamaNegTwo, AddEquiv.trans_apply, AddEquiv.trans_apply, tateIso_apply]

/-- *Artin reciprocity* for a finite normal layer of a class formation,
$`A^U / N_{U/V}(A^V) \simeq \Gamma^{\mathrm{ab}}`. It is, by definition, the inverse of the Nakayama
map. -/
def artinEquiv : L.NormQuotient F ≃+ Additive (Group.Abelianization L.Gal) :=
  (cf.nakayamaNegTwo L).symm

/-- Artin reciprocity is the inverse of the cup product with the fundamental class in degree
$`-2`, read through the two low-degree identifications. -/
theorem artinEquiv_eq_tateIso :
    cf.artinEquiv L =
      (L.tateHMinusTwoEquivAbelianization.symm.trans
        ((cf.tateIso L (-2)).trans (L.tateHZeroEquivNormQuotient F))).symm :=
  (rfl)

/-- The inverse of Artin reciprocity is the Nakayama map. -/
@[simp]
theorem artinEquiv_symm : (cf.artinEquiv L).symm = cf.nakayamaNegTwo L :=
  (rfl)

/-- Artin reciprocity inverts the Nakayama map. -/
@[simp]
theorem artinEquiv_nakayamaNegTwo (σ : Additive (Group.Abelianization L.Gal)) :
    cf.artinEquiv L (cf.nakayamaNegTwo L σ) = σ :=
  (cf.nakayamaNegTwo L).symm_apply_apply σ

/-- The Nakayama map inverts Artin reciprocity. -/
@[simp]
theorem nakayamaNegTwo_artinEquiv (x : L.NormQuotient F) :
    cf.nakayamaNegTwo L (cf.artinEquiv L x) = x :=
  (cf.nakayamaNegTwo L).apply_symm_apply x

/-- The *Artin map* $`A^U \to \Gamma^{\mathrm{ab}}` of a finite normal layer of a class formation:
the class of an element of the ground level in the norm quotient, followed by Artin reciprocity. -/
def artinMap : F.level L.ground →+ Additive (Group.Abelianization L.Gal) :=
  (cf.artinEquiv L).toAddMonoidHom.comp (L.normQuotientMk F).toAddMonoidHom

/-- The Artin map is Artin reciprocity applied to the class modulo norms. -/
theorem artinMap_apply (a : F.level L.ground) :
    cf.artinMap L a = cf.artinEquiv L (L.normQuotientMk F a) :=
  (rfl)

/-- The Nakayama map sends the Artin symbol of {lean}`a` to the class of {lean}`a` modulo norms. -/
@[simp]
theorem nakayamaNegTwo_artinMap (a : F.level L.ground) :
    cf.nakayamaNegTwo L (cf.artinMap L a) = L.normQuotientMk F a := by
  rw [artinMap_apply, nakayamaNegTwo_artinEquiv]

/-- *The defining property of the Artin symbol*: the degree $`-2` class of {lean}`cf.artinMap L a`,
cupped with the fundamental class, is the zero-dimensional Tate class of {lean}`a`. -/
theorem cupFundamentalClass_artinMap (a : F.level L.ground) :
    cf.cupFundamentalClass L (-2) (L.tateHMinusTwoEquivAbelianization.symm (cf.artinMap L a)) =
      L.zeroTateClass F a := by
  apply (L.tateHZeroEquivNormQuotient F).injective
  rw [← nakayamaNegTwo_apply, nakayamaNegTwo_artinMap,
    NormalLayer.tateHZeroEquivNormQuotient_zeroTateClass]

/-- *Characterization of the Artin symbol*: {lean}`cf.artinMap L a = σ` exactly when the degree
$`-2` class of {lean}`σ`, cupped with the fundamental class, is the zero-dimensional Tate class of
{lean}`a`. -/
theorem artinMap_eq_iff (a : F.level L.ground) (σ : Additive (Group.Abelianization L.Gal)) :
    cf.artinMap L a = σ ↔
      cf.cupFundamentalClass L (-2) (L.tateHMinusTwoEquivAbelianization.symm σ) =
        L.zeroTateClass F a := by
  rw [← cupFundamentalClass_artinMap, ← tateIso_apply, ← tateIso_apply,
    (cf.tateIso L (-2)).injective.eq_iff, L.tateHMinusTwoEquivAbelianization.symm.injective.eq_iff,
    eq_comm]

/-- The Artin symbol of {lean}`a` vanishes exactly when {lean}`a` is a norm. -/
@[simp]
theorem artinMap_eq_zero_iff (a : F.level L.ground) :
    cf.artinMap L a = 0 ↔ a ∈ L.normSubgroup F := by
  rw [artinMap_apply, AddEquiv.map_eq_zero_iff, NormalLayer.normQuotientMk_apply,
    Submodule.Quotient.mk_eq_zero]

/-- *The kernel of the Artin map is the norm subgroup* $`N_{U/V}(A^V)`. -/
theorem ker_artinMap : (cf.artinMap L).ker = (L.normSubgroup F).toAddSubgroup := by
  ext a
  exact cf.artinMap_eq_zero_iff L a

/-- *The Artin map is surjective* onto the abelianized Galois group of the layer. -/
theorem surjective_artinMap : Function.Surjective (cf.artinMap L) := by
  intro σ
  obtain ⟨x, rfl⟩ := (cf.artinEquiv L).surjective σ
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨a, by rw [artinMap_apply, NormalLayer.normQuotientMk_apply]⟩

include cf in
/-- *Norm index*: the norm quotient $`A^U / N_{U/V}(A^V)` of a finite normal layer of a class
formation has as many elements as the abelianized Galois group of the layer. -/
theorem natCard_normQuotient_eq_natCard_abelianization :
    Nat.card (L.NormQuotient F) = Nat.card (Group.Abelianization L.Gal) :=
  Nat.card_congr (cf.artinEquiv L).toEquiv

/-- The Artin symbol of {lean}`a` generates the abelianized Galois group exactly when the class of
{lean}`a` generates the norm quotient. -/
theorem isGenerator_artinMap_iff (a : F.level L.ground) :
    AddSubgroup.zmultiples (cf.artinMap L a) = ⊤ ↔
      AddSubgroup.zmultiples (L.normQuotientMk F a) = ⊤ := by
  rw [artinMap_apply, ← AddMonoidHom.coe_ofClass, ← AddMonoidHom.map_zmultiples,
    ← AddSubgroup.map_equiv_top (cf.artinEquiv L),
    (AddSubgroup.map_injective (cf.artinEquiv L).injective).eq_iff]

/-! ### Conjugation -/

/-- *The Nakayama map commutes with conjugation*: conjugating the abelianized Galois group by
{lean}`g` and conjugating the norm quotient by {lean}`g` are matched by the Nakayama maps of a layer
and its conjugate. -/
@[simp]
theorem nakayamaNegTwo_conj (g : G) (σ : Additive (Group.Abelianization L.Gal)) :
    cf.nakayamaNegTwo (L.conjugate g)
        (Additive.ofMul ((L.conjugateGalEquiv g).abelianizationCongr (Additive.toMul σ))) =
      L.conjugateNormQuotientEquiv F g (cf.nakayamaNegTwo L σ) := by
  obtain ⟨x, rfl⟩ := L.tateHMinusTwoEquivAbelianization.surjective σ
  rw [← MulEquiv.toAdditive_apply_apply]
  rw [nakayamaNegTwo_apply, nakayamaNegTwo_apply, AddEquiv.symm_apply_apply,
    ← L.tateHMinusTwoEquivAbelianization_conjugateTrivialTateIso_apply g x,
    AddEquiv.symm_apply_apply, ← tateIso_apply, ← tateIso_apply, ← cf.tateIso_conj L g (-2) x]
  exact L.tateHZeroEquivNormQuotient_conjugateTateIso_apply F g _

/-- *Artin reciprocity commutes with conjugation*: Artin reciprocity of the conjugate layer,
applied to the conjugate of a class modulo norms, is the conjugate of its Artin symbol. -/
@[simp]
theorem artinEquiv_conj (g : G) (y : L.NormQuotient F) :
    cf.artinEquiv (L.conjugate g) (L.conjugateNormQuotientEquiv F g y) =
      (L.conjugateGalEquiv g).abelianizationCongr.toAdditive (cf.artinEquiv L y) := by
  simp only [MulEquiv.toAdditive_apply_apply]
  rw [← nakayamaNegTwo_artinEquiv cf L y, ← nakayamaNegTwo_conj, artinEquiv_nakayamaNegTwo,
    nakayamaNegTwo_artinEquiv]

/-- *The Artin map commutes with conjugation*, one of the four Artin–Tate functoriality diagrams:
the Artin symbol of $`g \cdot a` for the conjugate layer $`gVg^{-1} \triangleleft gUg^{-1}` is the
conjugate by {lean}`g` of the Artin symbol of {lean}`a`. -/
@[simp]
theorem artinMap_conj (g : G) (a : F.level L.ground) :
    cf.artinMap (L.conjugate g) (L.conjugateGroundLevelEquiv F g a) =
      (L.conjugateGalEquiv g).abelianizationCongr.toAdditive (cf.artinMap L a) := by
  rw [artinMap_apply, artinMap_apply, ← artinEquiv_conj, NormalLayer.normQuotientMk_apply,
    NormalLayer.normQuotientMk_apply, NormalLayer.conjugateNormQuotientEquiv_mk]

/-! ### Restriction to an intermediate ground field -/

/-- *Inclusion of ground levels corresponds to transfer*, one of the four Artin–Tate functoriality
diagrams: for an intermediate field $`F \subseteq E \subseteq K` of a layer $`K/F`, the Artin symbol
over $`E` of an element {lean}`a` of the ground level $`A^U` of $`K/F` is the transfer
$`\operatorname{Gal}(K/F)^{\mathrm{ab}} \to \operatorname{Gal}(K/E)^{\mathrm{ab}}` of its Artin
symbol over {lean}`F`. -/
@[simp]
theorem artinMap_groundInclusion {small big : NormalLayer G} (T : LayerRestriction small big)
    (a : F.level big.ground) :
    cf.artinMap small (T.groundInclusion F a) = T.transferHom (cf.artinMap big a) := by
  set σ := cf.artinMap big a
  rw [artinMap_eq_iff]
  calc cf.cupFundamentalClass small (-2)
        (small.tateHMinusTwoEquivAbelianization.symm (T.transferHom σ))
      = cf.tateIso small (-2)
          (T.trivialTateRes (-2) (big.tateHMinusTwoEquivAbelianization.symm σ)) := by
        -- in degree `-2`, restriction is the transfer
        rw [tateIso_apply]
        congr 1
        rw [AddEquiv.symm_apply_eq, T.tateHMinusTwoEquivAbelianization_trivialTateRes,
          AddEquiv.apply_symm_apply]
    -- Tate's isomorphism commutes with restriction
    _ = T.tateRes F 0 (cf.tateIso big (-2) (big.tateHMinusTwoEquivAbelianization.symm σ)) :=
        (cf.tateIso_res T (-2) _).symm
    _ = T.tateRes F 0 (big.zeroTateClass F a) := by
        rw [tateIso_apply, cupFundamentalClass_artinMap]
    -- in degree `0`, restriction is the ground-level inclusion
    _ = small.zeroTateClass F (T.groundInclusion F a) := T.tateRes_zeroTateClass F a

/-! ### Corestriction from an intermediate ground field -/

/-- *The norm corresponds to inclusion of Galois groups*, one of the four Artin–Tate functoriality
diagrams: for an intermediate field $`F \subseteq E \subseteq K` of a layer $`K/F`, the Artin symbol
over {lean}`F` of the norm $`N_{E/F}(b)` of an element {lean}`b` of the ground level $`A^{U'}` of
$`K/E` is the image of its Artin symbol over $`E` under the map
$`\operatorname{Gal}(K/E)^{\mathrm{ab}} \to \operatorname{Gal}(K/F)^{\mathrm{ab}}` induced by
inclusion. -/
@[simp]
theorem artinMap_groundNorm {small big : NormalLayer G} (T : LayerRestriction small big)
    (b : F.level small.ground) :
    cf.artinMap big (T.groundNorm F b) = T.inclusionHom (cf.artinMap small b) := by
  set σ := cf.artinMap small b
  rw [artinMap_eq_iff]
  calc cf.cupFundamentalClass big (-2)
        (big.tateHMinusTwoEquivAbelianization.symm (T.inclusionHom σ))
      = cf.tateIso big (-2)
          (T.trivialTateCor (-2) (small.tateHMinusTwoEquivAbelianization.symm σ)) := by
        -- in degree `-2`, corestriction is the inclusion
        rw [tateIso_apply]
        congr 1
        rw [AddEquiv.symm_apply_eq, T.tateHMinusTwoEquivAbelianization_trivialTateCor,
          AddEquiv.apply_symm_apply]
    -- Tate's isomorphism commutes with corestriction
    _ = T.tateCor F 0 (cf.tateIso small (-2) (small.tateHMinusTwoEquivAbelianization.symm σ)) :=
        (cf.tateIso_cor T (-2) _).symm
    _ = T.tateCor F 0 (small.zeroTateClass F b) := by
        rw [tateIso_apply, cupFundamentalClass_artinMap]
    -- in degree `0`, corestriction is the ground-level norm
    _ = big.zeroTateClass F (T.groundNorm F b) := T.tateCor_zeroTateClass F b

/-! ### The character formula -/

private theorem inv_cupFundamentalClass_zero (x : L.TrivialTateH 0) :
    cf.inv L ((L.tateHIsoH F 2).hom (cf.cupFundamentalClass L 0 x)) =
      ZMod.toRatAddCircle (Nat.card L.Gal)
        (TateCohomology.H0LinearEquivTrivialIntZModCard L.Gal x) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective
    (TateCohomology.H0LinearEquivTrivialIntZModCard L.Gal x)
  have hx : x = k • TateCohomology.trivialOne (k := ℤ) (G := L.Gal) ℤ := by
    apply (TateCohomology.H0LinearEquivTrivialIntZModCard L.Gal).injective
    rw [map_zsmul, TateCohomology.H0LinearEquivTrivialIntZModCard_trivialOne,
      zsmul_one, hk]
  rw [hx, map_zsmul, map_zsmul, cupFundamentalClass_apply,
    cupClass_trivialOne, map_zsmul, Iso.inv_hom_id_apply,
    map_zsmul, inv_fundamentalClass, map_zsmul,
    TateCohomology.H0LinearEquivTrivialIntZModCard_trivialOne]
  congr 1
  rw [← L.degree_eq_natCard_gal]
  simpa only [Nat.cast_one] using (ZMod.toRatAddCircle_natCast L.degree 1).symm

/-- *The character formula for the Artin map*: for every character $`\chi` of the abelianized Galois
group, $`\chi(\operatorname{artinMap}(a)) = \operatorname{inv}(a_0 \cup \delta\chi)`, where $`a_0`
is the zero-dimensional Tate class of {lean}`a` and $`\delta\chi` is the connecting class of
$`\chi`. -/
@[simp]
theorem character_artinMap (a : F.level L.ground)
    (chi : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    cf.inv L (L.artinCharacterCup F a chi) = chi (cf.artinMap L a) := by
  let sigma := L.tateHMinusTwoEquivAbelianization.symm (cf.artinMap L a)
  let pairing :=
    (tateCohomologyFunctor 0).map (λ_ (Rep.trivial ℤ L.Gal ℤ)).hom
      (TateCohomology.cup (Rep.trivial ℤ L.Gal ℤ) (Rep.trivial ℤ L.Gal ℤ)
        (-2) 2 0 (by omega) sigma (L.characterConnectingClass chi))
  have hcup :
      L.artinCharacterCup F a chi =
        (L.tateHIsoH F 2).hom (cf.cupFundamentalClass L 0 pairing) := by
    rw [NormalLayer.artinCharacterCup_apply,
      ← cf.cupFundamentalClass_artinMap L a, cupFundamentalClass_apply, cupClass_apply]
    congr 1
    rw [cupFundamentalClass_apply, cupClass_apply]
    dsimp only [pairing, sigma]
    -- `Rep.trivial ℤ L.Gal ℤ` is the tensor unit `𝟙_ (Rep ℤ L.Gal)` by definition, so the
    -- unitor identity and the exchange lemma below apply to it directly.
    have hstruct : ((λ_ (L.rep F)).hom ▷ Rep.trivial ℤ L.Gal ℤ) ≫ (ρ_ (L.rep F)).hom = _ :=
      leftUnitor_whiskerRight_comp_rightUnitor_eq (L.rep F)
    simp only [Int.reduceAdd]
    rw [TateCohomology.cup_map_left, ← ModuleCat.comp_apply, ← Functor.map_comp, hstruct,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply]
    have key := TateCohomology.cup_right_comm (𝟙_ (Rep ℤ L.Gal)) (L.rep F) (𝟙_ (Rep ℤ L.Gal))
      (p := -2) (q := 2) (s := 2) (r₁ := 0) (r₁' := 0) (r := 2)
      (by omega) (by omega) (by omega) (by omega) sigma
      ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) (L.characterConnectingClass chi)
    rw [Int.negOnePow_even (2 * 2) ⟨2, rfl⟩, one_smul] at key
    -- The goal mixes `Rep.trivial ℤ L.Gal ℤ` with `𝟙_ (Rep ℤ L.Gal)`, which are definitionally
    -- equal (Mathlib's `tensorUnit := Rep.trivial k G k`) but not syntactically: `erw` matches
    -- `key` up to this unfolding, and the final `rfl` closes the goal by the same identification.
    erw [key]
    rw [← TateCohomology.cup_map_left]
    rfl
  rw [hcup, cf.inv_cupFundamentalClass_zero]
  -- The layer's degree `-2` identification is the negative of the generic one, which turns the
  -- generic pairing `-χ(σ)` into `χ(σ)`.
  have hsigma : sigma = TateCohomology.HNegTwoAddEquivAbelianization.symm
      (-cf.artinMap L a) := by
    apply L.tateHMinusTwoEquivAbelianization.injective
    simp only [sigma, AddEquiv.apply_symm_apply,
      NormalLayer.tateHMinusTwoEquivAbelianization_apply, neg_neg]
  simp only [pairing, NormalLayer.characterConnectingClass_def, hsigma]
  rw [TateCohomology.toRatAddCircle_map_leftUnitor_cup_characterConnectingClass, map_neg,
    neg_neg]

/-- *Uniqueness of the Artin map*: a homomorphism {lean}`φ` from the ground level to the abelianized
Galois group which satisfies the character formula
$`\chi(\varphi(a)) = \operatorname{inv}(a_0 \cup \delta\chi)` for every $`a` and every character
$`\chi` is the Artin map. -/
theorem eq_artinMap_of_character (φ : F.level L.ground →+ Additive (Group.Abelianization L.Gal))
    (hφ : ∀ (a : F.level L.ground) (chi : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 :
        ℚ)),
      chi (φ a) = cf.inv L (L.artinCharacterCup F a chi)) :
    φ = cf.artinMap L := by
  refine AddMonoidHom.ext fun a ↦ sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply ?_)
  intro chi
  rw [map_sub, sub_eq_zero]
  exact (hφ a chi).trans (cf.character_artinMap L a chi)

/-! ### Refinement of the top field -/

/-- *Passage to a quotient extension corresponds to the quotient map on Galois groups*, the
fourth Artin–Tate functoriality diagram. Under a refinement of the top field from $`K` to $`L`, the
Artin symbol for $`K/F` is the image of the Artin symbol for $`L/F` under
$`\operatorname{Gal}(L/F)^{\mathrm{ab}} \to \operatorname{Gal}(K/F)^{\mathrm{ab}}`. -/
@[simp]
theorem artinMap_quotient {old new : NormalLayer G} (T : LayerRefinement old new)
    (a : F.level old.ground) :
    cf.artinMap old a = T.quotientHom (cf.artinMap new (T.groundEquiv F a)) := by
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro chi
  rw [map_sub, sub_eq_zero]
  calc
    chi (cf.artinMap old a) = cf.inv old (old.artinCharacterCup F a chi) :=
      (cf.character_artinMap old a chi).symm
    _ = cf.inv new
        (new.artinCharacterCup F (T.groundEquiv F a) (chi.comp T.quotientHom)) :=
      (cf.inv_artinCharacterCup_comp_quotientHom T a chi).symm
    _ = (chi.comp T.quotientHom) (cf.artinMap new (T.groundEquiv F a)) :=
      cf.character_artinMap new (T.groundEquiv F a) (chi.comp T.quotientHom)

end TauCeti.ClassFieldTheory.ClassFormation
