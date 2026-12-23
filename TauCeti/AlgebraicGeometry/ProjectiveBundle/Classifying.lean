/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# Classifying maps of invertible quotients

Let $`F` be a quasi-coherent module on a scheme $`T`. In the quotient convention, a point of the
projective bundle $`P(F) = \operatorname{Proj}_T(\operatorname{Sym} F)` is an invertible quotient.
This file constructs, for an invertible quotient $`q : F \longrightarrow L` (an epimorphism onto an
invertible sheaf), the section
{forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient)}`projectiveBundle.sectionOfQuotient`
applied to $`L` and $`q`, a morphism $`T \longrightarrow P(F)` of the projection: it is the inverse
of the isomorphism $`P(L) \cong T` followed by the closed immersion $`P(L) \longrightarrow P(F)`
induced by $`q`. Pulling the tautological quotient $`\pi^* F \longrightarrow \mathcal{O}(1)` back
along this section recovers $`q`, up to an identification of the pulled-back $`\mathcal{O}(1)` with
$`L`
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullback_universalQuotient_sectionOfQuotient)}`projectiveBundle.pullback_universalQuotient_sectionOfQuotient`).

For a morphism $`f : T \longrightarrow S` and a quasi-coherent module $`E` on $`S`, an invertible
quotient $`q : f^* E \longrightarrow L` gives the morphism
$`\operatorname{classifyingMap}(f, E, L, q) : T \longrightarrow P(E)` over $`f`, the section of
$`P(f^* E)` attached to $`q` followed by the base change $`P(f^* E) \longrightarrow P(E)`.

The key input is that the closed immersion $`P(G) \longrightarrow P(F)` induced by an epimorphism
$`q : F \longrightarrow G` pulls the tautological quotient of $`P(F)` back to the tautological
quotient of $`P(G)` precomposed with $`q`
({name (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi_pullback_universalQuotient)}`projectiveBundle.mapOfEpi_pullback_universalQuotient`,
in {module}`TauCeti.AlgebraicGeometry.ProjectiveBundle.Map`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient`: the
  section of $`P(F) \longrightarrow T` attached to an invertible quotient of $`F`.
* {forward}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso`:
  the identification of the pullback of $`\mathcal{O}(1)` along this section with the quotient line
  bundle.
* {forward}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.classifyingMap`: the
  morphism to $`P(E)` over $`f` attached to an invertible quotient of $`f^* E`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullback_universalQuotient_sectionOfQuotient)}`projectiveBundle.pullback_universalQuotient_sectionOfQuotient`:
  the section attached to $`q` pulls the tautological quotient back to $`q`.
* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.classifyingMap_projection)}`projectiveBundle.classifyingMap_projection`:
  the morphism attached to an invertible quotient of $`f^* E` lies over $`f`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §4.2.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry Scheme.Modules

section SectionOfQuotient

variable {T : Scheme.{u}} {F : QuasicoherentSheaf T} (L : InvertibleSheaf T) (q : F.obj ⟶ L.obj)
  [Epi q]

/-- The section of $`P(F) \longrightarrow T` attached to an invertible quotient
$`q : F \longrightarrow L`: the inverse of the isomorphism $`P(L) \cong T`, followed by the closed
immersion $`P(L) \longrightarrow P(F)` induced by {lean}`q`. -/
def sectionOfQuotient : T ⟶ projectiveBundle T F.obj :=
  (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q

/-- The section attached to {lean}`q` is the inverse of the rank-one comparison followed by the
closed immersion $`P(L) \longrightarrow P(F)` induced by {lean}`q`. -/
theorem sectionOfQuotient_def :
    sectionOfQuotient L q = (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q :=
  (rfl)

/-- The morphism attached to an invertible quotient of {lean}`F` is a section of the projection of
$`P(F)`. -/
@[reassoc (attr := simp)]
theorem sectionOfQuotient_projection :
    sectionOfQuotient L q ≫ projection T F.obj = 𝟙 T := by
  rw [sectionOfQuotient, Category.assoc, mapOfEpi_projection, rankOne_inv_projection]

/-- The identification of the pullback of $`\mathcal{O}(1)` along the section attached to {lean}`q`
with {lean}`L`. After writing the section as {lean}`(rankOne L).inv ≫ mapOfEpi q`, it is the
pullback along {lean}`(rankOne L).inv` of the twist comparison `(mapOfEpi q)^* 𝒪(1) ≅ 𝒪_{P(L)}(1)`
followed by the inverse of the tautological quotient `π^* L ≅ 𝒪(1)` of $`P(L)`, and then the
identification `(π^{-1})^* π^* L ≅ L`. -/
def sectionOfQuotientTwistIso :
    (pullback (sectionOfQuotient L q)).obj (twistingSheaf T F.obj 1).obj ≅ L.obj :=
  (pullbackCongr (sectionOfQuotient_def L q)).app _ ≪≫
  (pullbackComp (rankOne L).inv (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).symm.app _ ≪≫
    (pullback (rankOne L).inv).mapIso
      (mapOfEpiTwistingSheafIso (G := ⟨L.obj, inferInstance⟩) q 1 ≪≫
        (asIso (universalQuotient T L.obj)).symm) ≪≫
    (pullbackCompIsoId (rankOne_inv_projection L)).app L.obj

/-- The identification {name}`sectionOfQuotientTwistIso` as a composite. -/
theorem sectionOfQuotientTwistIso_hom :
    (sectionOfQuotientTwistIso L q).hom =
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app _ ≫
      (pullbackComp (rankOne L).inv (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).inv.app _ ≫
        (pullback (rankOne L).inv).map (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 ≫
          inv (universalQuotient T L.obj)) ≫
        (pullbackCompIsoId (rankOne_inv_projection L)).hom.app L.obj := by
  simp [sectionOfQuotientTwistIso]

/-- *The section attached to an invertible quotient classifies it.* Pulling back the tautological
quotient $`\pi^* F \longrightarrow \mathcal{O}(1)` along the section of $`P(F)` attached to
$`q : F \longrightarrow L` gives {lean}`q`, up to the identification
{name}`sectionOfQuotientTwistIso` of the pulled-back $`\mathcal{O}(1)` with {lean}`L`. -/
theorem pullback_universalQuotient_sectionOfQuotient :
    (pullbackCompIsoId (sectionOfQuotient_projection L q)).inv.app F.obj ≫
        (pullback (sectionOfQuotient L q)).map (universalQuotient T F.obj) ≫
          (sectionOfQuotientTwistIso L q).hom = q := by
  have hM : (pullbackComp (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)
      (projection T F.obj)).inv.app F.obj ≫
      (pullback (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).map (universalQuotient T F.obj) ≫
        mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 =
      (pullbackCongr (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q)).hom.app F.obj ≫
        (pullback (projection T L.obj)).map q ≫ universalQuotient T L.obj :=
    mapOfEpi_pullback_universalQuotient (G := ⟨L.obj, inferInstance⟩) q
  have h0 : (pullback (sectionOfQuotient L q)).map (universalQuotient T F.obj) ≫
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app (twistingSheaf T F.obj 1).obj =
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app
          ((pullback (projection T F.obj)).obj F.obj) ≫
        (pullback ((rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).map
          (universalQuotient T F.obj) :=
    (pullbackCongr _).hom.naturality _
  have hs : ((rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q) ≫ projection T F.obj =
      𝟙 T := by
    rw [← sectionOfQuotient_def, sectionOfQuotient_projection]
  rw [sectionOfQuotientTwistIso_hom, reassoc_of% h0,
    reassoc_of% (pullbackCompIsoId_inv_app_pullbackCongr_hom_app (sectionOfQuotient_def L q)
      (sectionOfQuotient_projection L q) hs F.obj)]
  exact pullbackCompIsoId_inv_app_comp_pullback_map_eq
    (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q)
    (rankOne_inv_projection L) hs q (universalQuotient T F.obj)
    (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1) (universalQuotient T L.obj) hM

/-- The section attached to the identity of an invertible sheaf is the inverse of the rank-one
comparison $`P(L) \cong T`. -/
@[simp]
theorem sectionOfQuotient_id :
    sectionOfQuotient (F := ⟨L.obj, inferInstance⟩) L (𝟙 _) = (rankOne L).inv := by
  rw [sectionOfQuotient_def, mapOfEpi_id, Category.comp_id]

end SectionOfQuotient

section ClassifyingMap

variable {S T : Scheme.{u}} (f : T ⟶ S) (E : QuasicoherentSheaf S) (L : InvertibleSheaf T)
  (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q]

/-- The morphism $`T \longrightarrow P(E)` over $`f : T \longrightarrow S` attached to an invertible
quotient $`q : f^* E \longrightarrow L`: the section of $`P(f^* E) \longrightarrow T` attached to
{lean}`q`, followed by the base change morphism $`P(f^* E) \longrightarrow P(E)`. -/
def classifyingMap : T ⟶ projectiveBundle S E.obj :=
  sectionOfQuotient L q ≫ pullbackHom f E

/-- The morphism attached to {lean}`q` is the section of $`P(f^* E)` attached to {lean}`q` followed
by the base change morphism. -/
theorem classifyingMap_def : classifyingMap f E L q = sectionOfQuotient L q ≫ pullbackHom f E :=
  (rfl)

/-- The morphism attached to an invertible quotient of $`f^* E` lies over {lean}`f`. -/
@[reassoc (attr := simp)]
theorem classifyingMap_projection : classifyingMap f E L q ≫ projection S E.obj = f := by
  rw [classifyingMap, Category.assoc, pullbackHom_projection, sectionOfQuotient_projection_assoc]

end ClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
