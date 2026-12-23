/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Functor.Flat
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Open subschemes as étale schemes

Let $`X` be a scheme. An open subscheme $`U \subseteq X` is étale over $`X`, which gives the functor
{forward_lean}`(AlgebraicGeometry.Scheme.opensToEtale X : CategoryTheory.Functor X.Opens X.Etale)`.
It has a left adjoint
{forward_lean}`AlgebraicGeometry.Scheme.etaleToOpens X`, sending an étale $`X`-scheme $`V` to its
image, which is open because étale morphisms are open maps; a morphism $`V \longrightarrow U` over
$`X` exists exactly when the image of $`V` lies in $`U`. The counit of this adjunction is an
isomorphism, so {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`opensToEtale X` is fully
faithful, and as a right adjoint it preserves limits, so it is representably flat.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.opensToEtale`: open subschemes as étale $`X`-schemes.
* {forward}`AlgebraicGeometry.Scheme.etaleToOpens`: the image of an étale $`X`-scheme.
* {forward}`AlgebraicGeometry.Scheme.etaleToOpensAdjunction`:
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`etaleToOpens X ⊣ opensToEtale X`.
* {forward}`AlgebraicGeometry.Scheme.fullyFaithfulOpensToEtale`:
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`opensToEtale X` is fully faithful.
* {forward}`AlgebraicGeometry.Scheme.Hom.opensToEtaleCompSmallEtaleBaseChangeIso`:
  $`U \times_X Y \cong f^{-1}(U)` as étale $`Y`-schemes, naturally in the open $`U` of $`X`.

## References

* The Stacks Project, Chapter _Étale Cohomology_, Section _Comparing topologies_.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- An open subscheme $`U` of {lean}`X`, as the étale {lean}`X`-scheme
$`\iota_U : U \longrightarrow X`. -/
@[expose, simps! obj_left obj_hom map_left]
noncomputable def opensToEtale : X.Opens ⥤ X.Etale where
  obj U := Etale.mk U.ι
  map i := MorphismProperty.Over.homMk (X.homOfLE i.le) (X.homOfLE_ι i.le)
  map_id U := MorphismProperty.Over.Hom.ext (X.homOfLE_rfl U)
  map_comp i j := MorphismProperty.Over.Hom.ext (X.homOfLE_homOfLE i.le j.le).symm

/-- The image of an étale {lean}`X`-scheme $`V`, an open subset of {lean}`X` since étale morphisms
are open maps. -/
noncomputable def etaleToOpens : X.Etale ⥤ X.Opens where
  obj V := ⟨Set.range V.hom, V.hom.isOpenMap.isOpen_range⟩
  map {V W} φ := homOfLE <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ.left x, by rw [← Scheme.Hom.comp_apply, MorphismProperty.Over.w φ]⟩

/-- The image of an étale {lean}`X`-scheme {lean}`V` is the set-theoretic range of
$`V \longrightarrow X`. -/
@[simp]
theorem coe_etaleToOpens_obj (V : X.Etale) :
    ((etaleToOpens X).obj V : Set X) = Set.range V.hom :=
  (rfl)

/-- A point lies in the image of an étale {lean}`X`-scheme {lean}`V` when it is the image of a point
of {lean}`V`. -/
@[simp]
theorem mem_etaleToOpens_obj (V : X.Etale) (x : X) :
    x ∈ (etaleToOpens X).obj V ↔ ∃ y : V.left, V.hom y = x :=
  (Set.ext_iff.mp (coe_etaleToOpens_obj X V) x).trans Set.mem_range

/-- The image of the open subscheme {lean}`U`, as an étale {lean}`X`-scheme, is {lean}`U`. -/
@[simp]
theorem etaleToOpens_obj_opensToEtale_obj (U : X.Opens) :
    (etaleToOpens X).obj ((opensToEtale X).obj U) = U :=
  SetLike.coe_injective <| (coe_etaleToOpens_obj X _).trans U.range_ι

/-- There is at most one morphism over {lean}`X` from an étale {lean}`X`-scheme to an open subscheme
of {lean}`X`, since open immersions are monomorphisms. -/
instance subsingleton_hom_opensToEtale_obj (V : X.Etale) (U : X.Opens) :
    Subsingleton (V ⟶ (opensToEtale X).obj U) :=
  ⟨fun φ ψ ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono (Scheme.Opens.ι U)).mp <|
    (MorphismProperty.Over.w φ).trans (MorphismProperty.Over.w ψ).symm⟩

/-- An étale {lean}`X`-scheme $`V` maps to the open subscheme $`U` over {lean}`X` exactly when the
image of $`V` lies in $`U`: the image functor is left adjoint to {lean}`opensToEtale X`. -/
noncomputable def etaleToOpensAdjunction : etaleToOpens X ⊣ opensToEtale X :=
  Adjunction.mkOfHomEquiv
    { homEquiv (V : X.Etale) (U : X.Opens) :=
        { toFun i := MorphismProperty.Over.homMk
            -- The ascription makes `IsOpenImmersion U.ι` visible to instance search: the expected
            -- type `((opensToEtale X).obj U).left` only reduces to `U` by unfolding `Etale.mk`.
            (show V.left ⟶ U from IsOpenImmersion.lift U.ι V.hom
              (U.range_ι.symm ▸ (coe_etaleToOpens_obj X V).symm.subset.trans i.le))
            (IsOpenImmersion.lift_fac (Scheme.Opens.ι U) V.hom _)
          invFun φ := homOfLE <| by
            rw [← etaleToOpens_obj_opensToEtale_obj X U]
            exact ((etaleToOpens X).map φ).le
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

instance isRightAdjoint_opensToEtale : (opensToEtale X).IsRightAdjoint :=
  (etaleToOpensAdjunction X).isRightAdjoint

/-- The counit of {lean}`etaleToOpens X ⊣ opensToEtale X` is an isomorphism: the image of an open
subscheme $`U` is $`U`. -/
instance isIso_etaleToOpensAdjunction_counit : IsIso (etaleToOpensAdjunction X).counit :=
  have (U : X.Opens) : IsIso ((etaleToOpensAdjunction X).counit.app U) :=
    homOfLE_isIso_of_eq _ (etaleToOpens_obj_opensToEtale_obj X U)
  NatIso.isIso_of_isIso_app _

/-- The functor {lean}`opensToEtale X` is fully faithful. -/
noncomputable def fullyFaithfulOpensToEtale : (opensToEtale X).FullyFaithful :=
  (etaleToOpensAdjunction X).fullyFaithfulROfIsIsoCounit

instance full_opensToEtale : (opensToEtale X).Full :=
  (fullyFaithfulOpensToEtale X).full

instance faithful_opensToEtale : (opensToEtale X).Faithful :=
  (fullyFaithfulOpensToEtale X).faithful

instance representablyFlat_opensToEtale : RepresentablyFlat (opensToEtale X) :=
  flat_of_preservesFiniteLimits _

namespace Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- For $`f : Y \longrightarrow X`, base change of the open subschemes of {lean}`X`, as étale
{lean}`X`-schemes, along {lean}`f` is their preimage under {lean}`f`:
$`U \times_X Y \cong f^{-1}(U)` as étale {lean}`Y`-schemes, naturally in $`U`. -/
noncomputable def opensToEtaleCompSmallEtaleBaseChangeIso :
    opensToEtale X ⋙ f.smallEtaleBaseChange ≅ Opens.map f.base ⋙ opensToEtale Y :=
  NatIso.ofComponents
    (fun U ↦ MorphismProperty.Over.isoMk
      (pullbackSymmetry U.ι f ≪≫ pullbackRestrictIsoRestrict f U)
      (by
        -- The goal, stated with objects of `Y.Etale`, is not type-correct at instance
        -- transparency, so `rw` and `simp` cannot rewrite it. `change` restates it with the
        -- underlying schemes, to which the objects of `Y.Etale` unfold.
        change (pullbackSymmetry U.ι f).hom ≫ (pullbackRestrictIsoRestrict f U).hom ≫
          (f ⁻¹ᵁ U).ι = pullback.snd U.ι f
        rw [pullbackRestrictIsoRestrict_hom_ι, pullbackSymmetry_hom_comp_fst]))
    -- Morphisms to an open subscheme of `Y` over `Y` are unique.
    fun _ ↦ (subsingleton_hom_opensToEtale_obj Y _ _).elim _ _

/-- On underlying schemes, {lean}`opensToEtaleCompSmallEtaleBaseChangeIso f` at {lean}`U` is
$`U \times_X Y \cong Y \times_X U \cong f^{-1}(U)`. -/
@[simp]
theorem opensToEtaleCompSmallEtaleBaseChangeIso_hom_app_left (U : X.Opens) :
    ((f.opensToEtaleCompSmallEtaleBaseChangeIso).hom.app U).left =
      (pullbackSymmetry U.ι f).hom ≫ (pullbackRestrictIsoRestrict f U).hom :=
  (rfl)

/-- On underlying schemes, the inverse of {lean}`opensToEtaleCompSmallEtaleBaseChangeIso f` at
{lean}`U` is $`f^{-1}(U) \cong Y \times_X U \cong U \times_X Y`. -/
@[simp]
theorem opensToEtaleCompSmallEtaleBaseChangeIso_inv_app_left (U : X.Opens) :
    ((f.opensToEtaleCompSmallEtaleBaseChangeIso).inv.app U).left =
      (pullbackRestrictIsoRestrict f U).inv ≫ (pullbackSymmetry U.ι f).inv :=
  (rfl)

end Hom

end AlgebraicGeometry.Scheme
