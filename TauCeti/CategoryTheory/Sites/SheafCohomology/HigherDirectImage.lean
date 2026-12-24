/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution

import TauCeti.CategoryTheory.Abelian.RightDerived
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher direct images along a morphism of sites

Let $`u \colon C \to D` be a continuous functor from a site $`(C, J)` to a site $`(D, K)`, and let
$`A` be an abelian category such that the abelian category of $`A`-valued sheaves on $`(D, K)` has
injective resolutions (for instance {forward_lean}`A = AddCommGrpCat` on a small site, which is then
Grothendieck abelian). The pushforward $`f_*`, that is
{name}`CategoryTheory.Functor.sheafPushforwardContinuous` for $`u`, $`A`, $`J` and $`K`, sending a
sheaf $`F` on $`D` to $`F \circ u` on $`C`, is left exact, and its right derived functors are the
higher direct images $`R^i f_*`, that is {forward}`CategoryTheory.Functor.sheafHigherDirectImage`
for $`u`, $`A`, $`J`, $`K` and $`i`. In degree zero they recover the pushforward
({forward}`CategoryTheory.Functor.sheafHigherDirectImageZeroIso`). When the pushforward is exact,
for instance along the identity of a site, they vanish in positive degrees
({forward}`CategoryTheory.Functor.isZero_sheafHigherDirectImage_succ`).

For abelian groups, the higher direct images are sheafified cohomology presheaves: $`R^i f_* F` is
the sheafification of the presheaf $`V \mapsto H^i(u(V), F)` on $`C`
({forward}`CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafify`). Indeed, for an injective
resolution $`I` of $`F`, the sheaf $`R^i f_* F` is the $`i`-th homology of $`f_* I`. More generally,
for every resolution $`L` of $`F` whose terms have no higher cohomology over any object of $`D`, the
$`i`-th homology of $`f_* L` is the sheafification of the objectwise homology
$`V \mapsto H^i(L(u(V)))` ({name}`CategoryTheory.GrothendieckTopology.homologyFunctorIsoSheafify`),
and the sections of $`L` over $`u(V)` compute $`H^i(u(V), F)`
({name}`CategoryTheory.Sheaf.H'.homologyIsoCohomologyPresheaf`). This is
{forward}`CategoryTheory.Functor.sheafPushforwardContinuousHomologyIsoSheafify`; the generality
matters for sheaves of modules, whose injective resolutions are flasque but not injective as abelian
sheaves.

## Main declarations

* {forward}`CategoryTheory.Functor.sheafHigherDirectImage`: the higher direct images $`R^i f_*` of a
  morphism of sites.
* {forward}`CategoryTheory.Functor.sheafHigherDirectImageZeroIso`: $`R^0 f_* \cong f_*`.
* {forward}`CategoryTheory.Functor.isZero_sheafHigherDirectImage_succ`: the higher direct images of
  an exact pushforward vanish in positive degrees; in particular $`R^{i+1} \operatorname{id}_* = 0`
  ({forward}`CategoryTheory.Functor.isZero_sheafHigherDirectImage_id_succ`).
* {forward}`CategoryTheory.Functor.sheafPushforwardContinuousHomologyIsoSheafify`: for an acyclic
  resolution $`L` of $`F`, the homology of $`f_* L` is the sheafification of
  $`V \mapsto H^i(u(V), F)`.
* {forward}`CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafify`: $`R^i f_* F` is the
  sheafification of $`V \mapsto H^i(u(V), F)`.

## References

* [Stacks Project, Lemma 21.7.4 (Tag 072W)](https://stacks.math.columbia.edu/tag/072W).
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition III.8.1.
-/

public section

open CategoryTheory Limits Opposite

universe v u₁ v₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v} D] (u : C ⥤ D)

section General

variable (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K] [Abelian A] [HasSheafify J A] [HasSheafify K A]
  [HasInjectiveResolutions (Sheaf K A)]

/-- The higher direct images $`R^i f_*` along a continuous functor {lean}`u : C ⥤ D` between sites:
the right derived functors of the pushforward $`F \mapsto F \circ u` from sheaves on {lean}`D` to
sheaves on {lean}`C`. -/
noncomputable abbrev sheafHigherDirectImage (i : ℕ) : Sheaf K A ⥤ Sheaf J A :=
  (u.sheafPushforwardContinuous A J K).rightDerived i

/-- The zeroth higher direct image is the pushforward: $`R^0 f_* \cong f_*`. -/
noncomputable def sheafHigherDirectImageZeroIso :
    u.sheafHigherDirectImage A J K 0 ≅ u.sheafPushforwardContinuous A J K :=
  (u.sheafPushforwardContinuous A J K).rightDerivedZeroIsoSelf

/-- If the pushforward along {lean}`u` is exact, the higher direct images vanish in positive
degrees. -/
theorem isZero_sheafHigherDirectImage_succ
    [(u.sheafPushforwardContinuous A J K).PreservesHomology] (F : Sheaf K A) (i : ℕ) :
    IsZero ((u.sheafHigherDirectImage A J K (i + 1)).obj F) :=
  (u.sheafPushforwardContinuous A J K).isZero_rightDerived_succ F i

end General

section Identity

variable (A : Type*) [Category* A] (J : GrothendieckTopology C) [Abelian A] [HasSheafify J A]
  [HasInjectiveResolutions (Sheaf J A)]

/-- The pushforward along the identity of a site is the identity functor, so it is exact. -/
instance preservesHomology_sheafPushforwardContinuous_id :
    ((𝟭 C).sheafPushforwardContinuous A J J).PreservesHomology :=
  inferInstanceAs (𝟭 (Sheaf J A)).PreservesHomology

/-- The higher direct images along the identity of a site vanish in positive degrees:
$`R^{i+1} \operatorname{id}_* F = 0`. -/
theorem isZero_sheafHigherDirectImage_id_succ (F : Sheaf J A) (i : ℕ) :
    IsZero (((𝟭 C).sheafHigherDirectImage A J J (i + 1)).obj F) :=
  isZero_sheafHigherDirectImage_succ (𝟭 C) A J J F i

end Identity

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]

section Resolution

variable {F : Sheaf K AddCommGrpCat.{v}} {L : CochainComplex (Sheaf K AddCommGrpCat.{v}) ℕ}
  (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (hL : ∀ j, L.ExactAt (j + 1))
  (hLV : ∀ V j k, Subsingleton ((L.X j).H' (k + 1) V)) (i : ℕ)

/-- *Pushforwards of acyclic resolutions compute sheafified cohomology presheaves.* For a resolution
$`0 \longrightarrow F \longrightarrow L^0 \longrightarrow L^1 \longrightarrow \cdots` of an abelian
sheaf {lean}`F` on $`(D, K)` whose terms have no cohomology in positive degrees over any object of
{lean}`D`, the {lean}`i`-th homology of the pushforward complex $`f_* L` along {lean}`u : C ⥤ D` is
the sheafification of the presheaf $`V \mapsto H^i(u(V), F)` on {lean}`C`. -/
noncomputable def sheafPushforwardContinuousHomologyIsoSheafify :
    (((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).mapHomologicalComplex _).obj
      L).homology i ≅
      (presheafToSheaf J AddCommGrpCat.{v}).obj (u.op ⋙ F.cohomologyPresheaf i) :=
  let W := (whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{v}).obj u.op
  (J.homologyFunctorIsoSheafify AddCommGrpCat.{v} _ i).app _ ≪≫
    (presheafToSheaf J AddCommGrpCat.{v}).mapIso
      ((HomologicalComplex.homologyFunctor _ _ i).mapIso
        -- the presheaf underlying the pushforward of a sheaf is its composite with `u.op`
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app L ≪≫
          (NatIso.mapHomologicalComplex
            (u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{v} J K) _).app
              L ≪≫
          ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app L).symm) ≪≫
        (W.mapHomologicalComplexCompHomologyFunctorIso _ i).app _ ≪≫
        W.mapIso (Sheaf.H'.homologyIsoCohomologyPresheaf ι hι hι' hL hLV i))

end Resolution

variable [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]

/-- *Higher direct images are sheafified cohomology presheaves.* For an abelian sheaf {lean}`F` on
$`(D, K)`, the higher direct image $`R^i f_* F` along {lean}`u : C ⥤ D` is the sheafification of the
presheaf $`V \mapsto H^i(u(V), F)` on {lean}`C`. -/
noncomputable def sheafHigherDirectImageObjIsoSheafify (F : Sheaf K AddCommGrpCat.{v}) (i : ℕ) :
    (u.sheafHigherDirectImage AddCommGrpCat.{v} J K i).obj F ≅
      (presheafToSheaf J AddCommGrpCat.{v}).obj (u.op ⋙ F.cohomologyPresheaf i) :=
  let R := injectiveResolution F
  R.isoRightDerivedObj _ i ≪≫
    u.sheafPushforwardContinuousHomologyIsoSheafify J K (R.ι.f 0) R.ι_f_zero_comp_complex_d
      R.exact₀ R.cocomplex_exactAt_succ
      (fun _ _ _ ↦ Abelian.Ext.subsingleton_of_injective _ _ _) i

end CategoryTheory.Functor
