/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology of the tensor product with an induced representation

Let $`S` be a subgroup of a group $`G`, let $`X` be a representation of $`S`, and let $`M` be a
representation of $`G`. The projection formula
$`\operatorname{Ind}_S^G (X \otimes \operatorname{Res} M) \cong \operatorname{Ind}_S^G X \otimes M`
and Shapiro's lemma identify $`H_n(G, \operatorname{Ind}_S^G X \otimes M)` with
$`H_n(S, X \otimes \operatorname{Res} M)`. This file makes the identification explicit: its inverse
is the map induced by the inclusion of $`S` and by
$`x \otimes m \mapsto [\![ 1 \otimes x ]\!] \otimes m` ({name}`TauCeti.indTensorUnitHom`).

For the representation $`X = k_{\chi}` of a character $`\chi` of $`S`, this computes the homology of
the monomial representation $`\operatorname{Ind}_S^G k_{\chi}` with coefficients in $`M`.

## Main definitions and results

* {forward}`TauCeti.groupHomology.indTensorIso`: the isomorphism
  $`H_n(G, \operatorname{Ind}_S^G X \otimes M) \cong H_n(S, X \otimes \operatorname{Res} M)`.
* {forward}`TauCeti.groupHomology.isIso_map_indTensorUnitHom`: the explicit map is an isomorphism.
* {forward}`TauCeti.groupHomology.map_tensorHom_comp_map_indTensorUnitHom`: it is natural in $`X`
  and $`M`.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (X : Rep.{u} k S) (M : Rep.{u} k G)

/-- *Shapiro's lemma for the tensor product with an induced representation.* The map
$`H_n(S, X \otimes \operatorname{Res} M) \longrightarrow H_n(G, \operatorname{Ind}_S^G X \otimes M)`
induced by the inclusion of {lean}`S` and by $`x \otimes m \mapsto [\![ 1 \otimes x ]\!] \otimes m`
is an isomorphism. -/
instance isIso_map_indTensorUnitHom (n : ℕ) :
    IsIso (map S.subtype (indTensorUnitHom S.subtype X M) n) := by
  rw [← unit_comp_resMap_indProjection_hom, ← indIso_inv_comp_map]
  exact IsIso.comp_isIso' inferInstance
    ((functor k G n).map_isIso (indProjection S.subtype X M).hom)

/-- *Shapiro's lemma for the tensor product with an induced representation*, as an isomorphism
$`H_n(G, \operatorname{Ind}_S^G X \otimes M) \cong H_n(S, X \otimes \operatorname{Res} M)`. Its
inverse is the map induced by the inclusion of {lean}`S` and by
$`x \otimes m \mapsto [\![ 1 \otimes x ]\!] \otimes m`
({forward}`TauCeti.groupHomology.indTensorIso_inv`). -/
def indTensorIso (n : ℕ) :
    groupHomology (ind S.subtype X ⊗ M) n ≅ groupHomology (X ⊗ res S.subtype M) n :=
  (asIso (map S.subtype (indTensorUnitHom S.subtype X M) n)).symm

/-- The inverse of the isomorphism is the map induced by the inclusion of {lean}`S` and by
$`x \otimes m \mapsto [\![ 1 \otimes x ]\!] \otimes m`. -/
@[simp]
theorem indTensorIso_inv (n : ℕ) :
    (indTensorIso S X M n).inv = map S.subtype (indTensorUnitHom S.subtype X M) n := by
  rw [indTensorIso, Iso.symm_inv, asIso_hom]

variable {X M}

/-- The map
$`H_n(S, X \otimes \operatorname{Res} M) \longrightarrow H_n(G, \operatorname{Ind}_S^G X \otimes M)`
is natural in {lean}`X` and in {lean}`M`. -/
@[reassoc]
theorem map_tensorHom_comp_map_indTensorUnitHom {X' : Rep.{u} k S} (f : X ⟶ X') {M' : Rep.{u} k G}
    (g : M ⟶ M') (n : ℕ) :
    map (MonoidHom.id S) (f ⊗ₘ (resFunctor S.subtype).map g) n ≫
        map S.subtype (indTensorUnitHom S.subtype X' M') n =
      map S.subtype (indTensorUnitHom S.subtype X M) n ≫
        map (MonoidHom.id G) ((indFunctor k S.subtype).map f ⊗ₘ g) n := by
  rw [← map_comp, ← map_comp]
  exact map_congr rfl
    (congrArg (·.hom.toLinearMap) (tensorHom_comp_indTensorUnitHom S.subtype f g)) n

end TauCeti.groupHomology
