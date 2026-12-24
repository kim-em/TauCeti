/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete.Moduli
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Moduli
import scripts.DocRoles

set_option doc.verso true

/-!
# The base of a relative gerbe over a sheaf

Let $`X` be a {forward_lean (ns := CategoryTheory.Pseudofunctor.StrongTrans)}`Cat`-valued
pseudofunctor on a site $`(C, J)` and $`P` a presheaf of types. A strong transformation
$`q : X \longrightarrow \operatorname{ofPresheaf}(P)` to the discrete pseudofunctor of $`P` amounts
to a natural map
{name (full := CategoryTheory.Pseudofunctor.StrongTrans.moduliToPresheaf)}`StrongTrans.moduliToPresheaf`
of $`q` from the presheaf of isomorphism classes of $`X` to $`P`. When $`q` is a relative gerbe,
this map is locally injective and locally surjective.

Hence the sheafification of the base $`P` of a relative gerbe is determined by $`X` alone, and so is
$`P` itself when it is a sheaf. Every transformation from $`X` to the discrete pseudofunctor of a
sheaf factors through $`q`, uniquely up to isomorphism
({forward (full := CategoryTheory.Pseudofunctor.StrongTrans.existsUnique_nonempty_comp_ofPresheafMap_iso)}`StrongTrans.existsUnique_nonempty_comp_ofPresheafMap_iso`);
two relative gerbes from $`X` over sheaves are identified by a unique isomorphism of their bases
({forward (full := CategoryTheory.Pseudofunctor.StrongTrans.existsUnique_iso_nonempty_comp_ofPresheafMap_iso)}`StrongTrans.existsUnique_iso_nonempty_comp_ofPresheafMap_iso`);
and a base which is a sheaf is the sheafification of the presheaf of isomorphism classes of $`X`, up
to a change of universe
({forward (full := CategoryTheory.Pseudofunctor.StrongTrans.moduliSheafIsoOfIsRelativeGerbe)}`StrongTrans.moduliSheafIsoOfIsRelativeGerbe`).
This is how the base of a gerbe over an algebraic space is attached to the gerbe (Stacks, Lemma
101.28.2).

## Main declarations

* {forward}`CategoryTheory.Pseudofunctor.StrongTrans.existsUnique_nonempty_comp_ofPresheafMap_iso`:
  the universal property of the base of a relative gerbe.
* {forward}`CategoryTheory.Pseudofunctor.StrongTrans.existsUnique_iso_nonempty_comp_ofPresheafMap_iso`:
  uniqueness of the base of a relative gerbe.
* {forward}`CategoryTheory.Pseudofunctor.StrongTrans.moduliSheafIsoOfIsRelativeGerbe`: the moduli
  sheaf of $`X` is the base of a relative gerbe from $`X`.

## References

* Stacks Project, Morphisms of Stacks, Lemma 101.28.2
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

universe w' w v u

open CategoryTheory Opposite

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'}}
  {P Q : Cᵒᵖ ⥤ Type w} {J : GrothendieckTopology C}

/-- A relative gerbe to a discrete pseudofunctor is locally injective on isomorphism classes. -/
instance isLocallyInjective_moduliToPresheaf (q : X ⟶ ofPresheaf.{w'} P)
    [q.IsRelativeGerbe J] : Presheaf.IsLocallyInjective J q.moduliToPresheaf := by
  rw [moduliToPresheaf_def]
  infer_instance

/-- *Universal property of the base of a relative gerbe.* If {lean}`q : X ⟶ ofPresheaf P` is a
relative gerbe, every transformation {lean}`g` from {lean}`X` to the discrete pseudofunctor of a
sheaf {lean}`Q` factors through {lean}`q`: there is a unique morphism
$`\varphi : P \longrightarrow Q` with $`q \gg \operatorname{ofPresheafMap}(\varphi) \cong g`. -/
theorem existsUnique_nonempty_comp_ofPresheafMap_iso (q : X ⟶ ofPresheaf.{w'} P)
    [hq : q.IsRelativeGerbe J] (hQ : Presheaf.IsSheaf J Q) (g : X ⟶ ofPresheaf.{w'} Q) :
    ∃! φ : P ⟶ Q, Nonempty (q ≫ ofPresheafMap.{w'} φ ≅ g) := by
  -- Precomposition with the locally bijective `q.moduliToPresheaf` is a bijection on maps to the
  -- sheaf `Q ⋙ uliftFunctor`, and whiskering with `uliftFunctor` is fully faithful.
  have hW := J.W_of_isLocallyBijective_type q.moduliToPresheaf (Q ⋙ uliftFunctor.{w'})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := uliftFunctor.{w'}) Q hQ)
  let L := fullyFaithfulULiftFunctor.{w', w}.whiskeringRight Cᵒᵖ
  simp only [nonempty_comp_ofPresheafMap_iso_iff]
  obtain ⟨ψ, hψ⟩ := hW.2 g.moduliToPresheaf
  refine ⟨L.preimage ψ, ?_, fun φ hφ ↦ L.map_injective (hW.1 ?_)⟩
  · exact (congrArg (q.moduliToPresheaf ≫ ·) (L.map_preimage ψ)).trans hψ
  · exact hφ.trans (hψ.symm.trans (congrArg (q.moduliToPresheaf ≫ ·) (L.map_preimage ψ).symm))

/-- *Uniqueness of the base of a relative gerbe.* Two relative gerbes {lean}`q : X ⟶ ofPresheaf P`
and {lean}`q' : X ⟶ ofPresheaf Q` over sheaves are identified by a unique isomorphism
$`e : P \cong Q` with $`q \gg \operatorname{ofPresheafMap}(e) \cong q'`. -/
theorem existsUnique_iso_nonempty_comp_ofPresheafMap_iso
    (q : X ⟶ ofPresheaf.{w'} P) (q' : X ⟶ ofPresheaf.{w'} Q) [hq : q.IsRelativeGerbe J]
    [hq' : q'.IsRelativeGerbe J] (hP : Presheaf.IsSheaf J P) (hQ : Presheaf.IsSheaf J Q) :
    ∃! e : P ≅ Q, Nonempty (q ≫ ofPresheafMap.{w'} e.hom ≅ q') := by
  obtain ⟨φ, hφ, hφu⟩ := existsUnique_nonempty_comp_ofPresheafMap_iso q hQ q'
  obtain ⟨ψ, hψ, -⟩ := existsUnique_nonempty_comp_ofPresheafMap_iso q' hP q
  rw [nonempty_comp_ofPresheafMap_iso_iff] at hφ hψ
  -- A composite through the base of a relative gerbe which induces the identity on isomorphism
  -- classes is the identity.
  have hid {R : Cᵒᵖ ⥤ Type w} (r : X ⟶ ofPresheaf.{w'} R) [r.IsRelativeGerbe J]
      (hR : Presheaf.IsSheaf J R) (χ : R ⟶ R)
      (hχ : r.moduliToPresheaf ≫ Functor.whiskerRight χ uliftFunctor.{w'} = r.moduliToPresheaf) :
      χ = 𝟙 R := by
    obtain ⟨_, -, hu⟩ := existsUnique_nonempty_comp_ofPresheafMap_iso r hR r
    refine (hu χ ((nonempty_comp_ofPresheafMap_iso_iff r χ r).2 hχ)).trans
      (hu (𝟙 R) ((nonempty_comp_ofPresheafMap_iso_iff r _ r).2 ?_)).symm
    simp
  have hφψ : φ ≫ ψ = 𝟙 P := hid q hP _ (by rw [Functor.whiskerRight_comp, reassoc_of% hφ, hψ])
  have hψφ : ψ ≫ φ = 𝟙 Q :=
    hid q' hQ _ (by rw [Functor.whiskerRight_comp, reassoc_of% hψ, hφ])
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, (nonempty_comp_ofPresheafMap_iso_iff q φ q').2 hφ,
    fun e he ↦ Iso.ext (hφu e.hom he)⟩

/-- *The base of a relative gerbe is its moduli sheaf.* If
$`q : X \longrightarrow \operatorname{ofPresheaf}(F)` is a relative gerbe over a sheaf {lean}`F`,
the map induced by {lean}`q` identifies the sheafified isomorphism classes of {lean}`X` with
{lean}`F`, lifted to the universe of the objects of the fibres of {lean}`X`. -/
noncomputable def moduliSheafIsoOfIsRelativeGerbe [HasWeakSheafify J (Type (max w w'))]
    {F : Sheaf J (Type w)} (q : X ⟶ ofPresheaf.{w'} F.obj) [hq : q.IsRelativeGerbe J] :
    X.moduliSheaf J ≅ (sheafCompose J uliftFunctor.{w', w}).obj F :=
  letI φ : X.moduliSheaf J ⟶ (sheafCompose J uliftFunctor.{w', w}).obj F :=
    ObjectProperty.homMk (sheafifyLift J q.moduliToPresheaf
      ((sheafCompose J uliftFunctor.{w', w}).obj F).property)
  have : IsIso φ :=
    -- On presheaves, the morphism precomposed with `toSheafify` is the locally bijective
    -- `q.moduliToPresheaf`, so it is inverted by sheafification by two-out-of-three.
    (J.W_sheafToPresheaf_map_iff_isIso _).1 <| J.W.of_precomp _ _ (J.W_toSheafify _) <| by
      rw [ObjectProperty.ι_map, ObjectProperty.homMk_hom, toSheafify_sheafifyLift]
      exact J.W_of_isLocallyBijective_type _
  asIso φ

/-- The isomorphism {name}`StrongTrans.moduliSheafIsoOfIsRelativeGerbe` extends the map induced by
{lean}`q` on isomorphism classes along the sheafification map. -/
@[reassoc (attr := simp)]
lemma toSheafify_moduliSheafIsoOfIsRelativeGerbe_hom_hom [HasWeakSheafify J (Type (max w w'))]
    {F : Sheaf J (Type w)} (q : X ⟶ ofPresheaf.{w'} F.obj) [hq : q.IsRelativeGerbe J] :
    toSheafify J X.moduliFunctor ≫ (moduliSheafIsoOfIsRelativeGerbe q).hom.hom =
      q.moduliToPresheaf := by
  unfold moduliSheafIsoOfIsRelativeGerbe
  exact toSheafify_sheafifyLift J _ _

end CategoryTheory.Pseudofunctor.StrongTrans
