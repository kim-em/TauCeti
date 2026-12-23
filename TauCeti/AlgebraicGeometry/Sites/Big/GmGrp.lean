/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.Over.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative group as a sheaf of groups on a big site

The abelian sheaf {forward_lean}`AlgebraicGeometry.Scheme.Gm S`, the multiplicative group
$`T \mapsto \Gamma(T, \mathcal{O}_T)^x` on the big fpqc site of a scheme $`S`, is a sheaf for every
topology $`J` coarser than the fpqc topology. This file records it as a sheaf of groups on the big
$`J`-site, the form in which it acts on torsors
({name (scope := "TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic")}`CategoryTheory.Sheaf.Torsor`),
and identifies its sections over an $`S`-scheme $`T` with the units of $`\Gamma(T, \mathcal{O}_T)`,
the restriction maps being the maps of units induced by pullback of functions.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.isSheaf_Gm_of_le`: $`\mathbb{G}_m` is a sheaf for every
  topology coarser than the fpqc topology.
* {forward}`AlgebraicGeometry.Scheme.GmGrp` applied to $`S`, $`J` and $`hJ`: $`\mathbb{G}_m` as a
  sheaf of groups on the big $`J`-site of $`S`.
* {forward}`AlgebraicGeometry.Scheme.GmGrpObjEquiv`: its sections over $`T` are the units of
  $`\Gamma(T, \mathcal{O}_T)`.
* {forward}`AlgebraicGeometry.Scheme.GmULift`: the multiplicative group as an abelian sheaf with
  coefficients in the object universe of the big site.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) {J : GrothendieckTopology Scheme.{u}}

/-- The abelian sheaf $`\mathbb{G}_m : T \mapsto \Gamma(T, \mathcal{O}_T)^x` on the big fpqc site of
{lean}`S` is a sheaf for every topology coarser than the fpqc topology. -/
lemma isSheaf_Gm_of_le (hJ : J ≤ fpqcTopology) : Presheaf.IsSheaf (J.over S) (Gm S).obj :=
  fun E ↦ Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono hJ S) ((Gm S).property E)

variable (J) in
/-- The multiplicative group $`\mathbb{G}_m : T \mapsto \Gamma(T, \mathcal{O}_T)^x` as a sheaf of
groups on the big site of {lean}`S` for a topology {lean}`J` coarser than the fpqc topology. -/
-- An abbreviation, so that statements about its sections see the sheaf of groups underlying the
-- abelian sheaf `Gm S` (`GmGrpObjEquiv`).
noncomputable abbrev GmGrp (hJ : J ≤ fpqcTopology) : Sheaf (J.over S) GrpCat.{u} :=
  (abelianSheafToGrpSheaf (J.over S)).obj ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩

variable {S} {hJ : J ≤ fpqcTopology}

/-- The sections of $`\mathbb{G}_m` over an {lean}`S`-scheme {lean}`T` are the units of
$`\Gamma(T, \mathcal{O}_T)`. -/
noncomputable def GmGrpObjEquiv (T : Over S) : Γ(T.left, ⊤)ˣ ≃* (GmGrp S J hJ).obj.obj (op T) :=
  (MulEquiv.multiplicativeAdditive _).symm.trans
    (abelianSheafToGrpSheafObjEquiv ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩ (op T))

/-- The global unit represents the corresponding section of the underlying group sheaf. -/
theorem GmGrpObjEquiv_apply (T : Over S) (r : Γ(T.left, ⊤)ˣ) :
    GmGrpObjEquiv (hJ := hJ) T r =
      abelianSheafToGrpSheafObjEquiv ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩ (op T)
        (.ofAdd (.ofMul r)) := (rfl)

/-- The restriction maps of $`\mathbb{G}_m` are the maps of units induced by pullback of functions.
-/
@[simp]
lemma GmGrp_map_GmGrpObjEquiv {T T' : Over S} (f : T ⟶ T') (a : Γ(T'.left, ⊤)ˣ) :
    (GmGrp S J hJ).obj.map f.op (GmGrpObjEquiv T' a) =
      GmGrpObjEquiv T (Units.map f.left.appTop.hom a) :=
  abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv _ _ _

/-- The multiplicative group on the big {lean}`J`-site, with coefficients in the object universe. -/
noncomputable def GmULift (S : Scheme.{u}) (J : GrothendieckTopology Scheme.{u})
    (hJ : J ≤ fpqcTopology) : Sheaf (J.over S) AddCommGrpCat.{u + 1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj
    ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩

/-- Sections of the lifted multiplicative group are lifted units, written additively. -/
noncomputable def GmULiftObjEquiv (T : Over S) :
    ULift.{u + 1} (Additive Γ(T.left, ⊤)ˣ) ≃+ (GmULift S J hJ).obj.obj (op T) :=
  AddEquiv.refl _

/-- Restriction of lifted units is given by pullback of functions. -/
@[simp]
lemma GmULift_map_GmULiftObjEquiv {T T' : Over S} (f : T ⟶ T')
    (a : ULift.{u + 1} (Additive Γ(T'.left, ⊤)ˣ)) :
    (GmULift S J hJ).obj.map f.op (GmULiftObjEquiv T' a) =
      GmULiftObjEquiv T (ULift.up (Additive.ofMul (Units.map f.left.appTop.hom a.down.toMul))) :=
  (rfl)

/-- The lifted multiplicative group sheaf agrees with the group underlying the lifted abelian
sheaf of units. -/
noncomputable def GmULiftGrpIso (S : Scheme.{u}) (J : GrothendieckTopology Scheme.{u})
    (hJ : J ≤ fpqcTopology) :
    (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1, u}).obj (GmGrp S J hJ) ≅
      (abelianSheafToGrpSheaf (J.over S)).obj (GmULift S J hJ) :=
  (abelianSheafToGrpSheafUliftIso (J.over S)).app ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩

/-- The group-sheaf comparison sends a lifted unit to the same unit written additively and
then presented multiplicatively. -/
@[simp]
lemma GmULiftGrpIso_hom_app (T : Over S) (a : Γ(T.left, ⊤)ˣ) :
    -- Use the normal form of the section map's source and target for simp matching.
    (show GrpCat.uliftFunctor.{u + 1, u}.obj ((GmGrp S J hJ).obj.obj (op T)) →*
      ((abelianSheafToGrpSheaf (J.over S)).obj (GmULift S J hJ)).obj.obj (op T) from
      ((GmULiftGrpIso S J hJ).hom.hom.app (op T)).hom)
        (ULift.up (GmGrpObjEquiv (hJ := hJ) T a)) =
      abelianSheafToGrpSheafObjEquiv (GmULift S J hJ) (op T)
        (.ofAdd (GmULiftObjEquiv T (ULift.up (.ofMul a)))) := by
  rw [GmGrpObjEquiv_apply]
  -- Use the definitional equality with the general comparison: `GmULift` is obtained by
  -- `sheafCompose` and `GmULiftObjEquiv` is `AddEquiv.refl` on its lifted section type.
  exact abelianSheafToGrpSheafUliftIso_hom_app_hom_app ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩
    (op T) (.ofAdd (.ofMul a))

/-- The inverse group-sheaf comparison returns the lifted multiplicative section. -/
@[simp]
lemma GmULiftGrpIso_inv_app (T : Over S) (a : Γ(T.left, ⊤)ˣ) :
    -- Use the normal form of the section map's source and target for simp matching.
    (show ((abelianSheafToGrpSheaf (J.over S)).obj (GmULift S J hJ)).obj.obj (op T) →*
      GrpCat.uliftFunctor.{u + 1, u}.obj ((GmGrp S J hJ).obj.obj (op T)) from
      ((GmULiftGrpIso S J hJ).inv.hom.app (op T)).hom)
        (abelianSheafToGrpSheafObjEquiv (GmULift S J hJ) (op T)
          (.ofAdd (GmULiftObjEquiv T (ULift.up (.ofMul a))))) =
      ULift.up (GmGrpObjEquiv (hJ := hJ) T a) := by
  rw [GmGrpObjEquiv_apply]
  -- As for the forward map, `GmULiftObjEquiv` is definitionally the identity on lifted sections.
  exact abelianSheafToGrpSheafUliftIso_inv_app_hom_app ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩
    (op T) (.ofAdd (.ofMul a))

end AlgebraicGeometry.Scheme
