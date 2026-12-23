/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Universe
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicGeometry.Sites.Etale.ULift
public import TauCeti.AlgebraicGeometry.Sites.Proetale.EtaleComparison
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# The étale to pro-étale comparison with lifted coefficients

The comparison lifts the values of a sheaf on the small étale site to the universe used for
pro-étale cohomology, then applies the inverse image of the inclusion of sites.

* {forward (full := AlgebraicGeometry.Scheme.proetaleComparison)}`Scheme.proetaleComparison`
  compares sheaves of modules over a fixed ring.
* {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrp)}`Scheme.proetaleComparisonAddCommGrp`
  compares sheaves of abelian groups;
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrpIso)}`Scheme.proetaleComparisonAddCommGrpIso`
  identifies it with the universe lift followed by the pro-étale inverse image; its components are
  the identifications of
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrp_def)}`Scheme.proetaleComparisonAddCommGrp_def`
  ({forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrpIso_hom_app)}`Scheme.proetaleComparisonAddCommGrpIso_hom_app`,
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrpIso_inv_app)}`Scheme.proetaleComparisonAddCommGrpIso_inv_app`).
* {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrpConstantSheafIso)}`Scheme.proetaleComparisonAddCommGrpConstantSheafIso`:
  the abelian-group comparison sends the constant sheaf with value $`M` to the constant pro-étale
  sheaf with value the universe lift of $`M`. The universe lift preserves sheafification on the
  small étale site
  ({name (full := AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor)}`Scheme.preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor`,
  through the dense subsite of affine étale schemes), so it commutes with constant sheaves; the
  inclusion of the étale site into the pro-étale site is final, so its inverse image preserves
  constant sheaves. Its forward and inverse maps are described by
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrpConstantSheafIso_hom)}`Scheme.proetaleComparisonAddCommGrpConstantSheafIso_hom`
  and
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonAddCommGrpConstantSheafIso_inv)}`Scheme.proetaleComparisonAddCommGrpConstantSheafIso_inv`.
* {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonConstantSheafIso)}`Scheme.proetaleComparisonConstantSheafIso`:
  likewise, the comparison for modules over $`\Lambda` sends the constant sheaf with value $`M` to
  the constant pro-étale sheaf with value the universe lift of $`M`, as the universe lift of modules
  preserves sheafification on the small étale site
  ({name (full := AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology_moduleCat_uliftFunctor)}`Scheme.preservesSheafification_smallEtaleTopology_moduleCat_uliftFunctor`).
  Its forward and inverse maps are described by
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonConstantSheafIso_hom)}`Scheme.proetaleComparisonConstantSheafIso_hom`
  and
  {forward (full := AlgebraicGeometry.Scheme.proetaleComparisonConstantSheafIso_inv)}`Scheme.proetaleComparisonConstantSheafIso_inv`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- Sheafification on the pro-étale site for modules in the pro-étale cohomology universe. -/
instance hasSheafify_proetale_moduleCat : HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ) := by
  let J := (equivSmallModel.{u + 1} X.ProEt).inverse.inducedTopology (ProEt.topology X)
  have : HasSheafify J (ModuleCat.{u + 1} Λ) := TauCeti.hasSheafify_moduleCat.{u, u + 1, 0} Λ J
  exact hasSheafifyEssentiallySmallSite.{u, u + 1, u + 1, u + 2, u + 1} _ _

/-- The comparison sends a sheaf of modules on the small étale site to the inverse image of
its universe lift on the pro-étale site. -/
noncomputable def proetaleComparison :
    Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ) ⥤
      Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ) :=
  sheafCompose _ (ModuleCat.uliftFunctor.{u + 1} Λ) ⋙
    proetalePullback X (ModuleCat.{u + 1} Λ)

/-- For modules, the comparison is the universe lift followed by the pro-étale inverse image. -/
theorem proetaleComparison_def :
    proetaleComparison X Λ =
      sheafCompose (smallEtaleTopology X) (ModuleCat.uliftFunctor.{u + 1, u} Λ) ⋙
        proetalePullback X (ModuleCat.{u + 1} Λ) := by
  rfl

/-- The étale to pro-étale comparison for sheaves of abelian groups. -/
noncomputable def proetaleComparisonAddCommGrp :
    Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} ⥤
      Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1} :=
  sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1} ⋙
    proetalePullback X AddCommGrpCat.{u + 1}

/-- For abelian groups, the comparison is the universe lift followed by the pro-étale inverse
image. -/
theorem proetaleComparisonAddCommGrp_def :
    proetaleComparisonAddCommGrp X =
      sheafCompose (smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{u + 1} ⋙
        proetalePullback X AddCommGrpCat.{u + 1} := by
  rfl

/-- The étale to pro-étale comparison for abelian groups is isomorphic to the universe lift
followed by the pro-étale inverse image. -/
noncomputable def proetaleComparisonAddCommGrpIso :
    proetaleComparisonAddCommGrp X ≅
      sheafCompose (smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{u + 1} ⋙
        proetalePullback X AddCommGrpCat.{u + 1} :=
  Iso.refl _

/-- The components of {name}`proetaleComparisonAddCommGrpIso` are the identifications given by
{name}`proetaleComparisonAddCommGrp_def`. -/
theorem proetaleComparisonAddCommGrpIso_hom_app
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    (proetaleComparisonAddCommGrpIso X).hom.app F =
      eqToHom (Functor.congr_obj (proetaleComparisonAddCommGrp_def X) F) := by
  rfl

/-- The components of the inverse of {name}`proetaleComparisonAddCommGrpIso` are the identifications
given by {name}`proetaleComparisonAddCommGrp_def`. -/
theorem proetaleComparisonAddCommGrpIso_inv_app
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    (proetaleComparisonAddCommGrpIso X).inv.app F =
      eqToHom (Functor.congr_obj (proetaleComparisonAddCommGrp_def X) F).symm := by
  rfl

/-- *The comparison of constant sheaves.* The étale to pro-étale comparison for abelian groups
sends the constant étale sheaf with value {lean}`M` to the constant pro-étale sheaf with value the
universe lift of {lean}`M`: the universe lift commutes with constant sheaves, as it preserves
sheafification, and the inverse image along the final inclusion {lean}`toProEt X` preserves constant
sheaves. -/
noncomputable def proetaleComparisonAddCommGrpConstantSheafIso (M : AddCommGrpCat.{u}) :
    (proetaleComparisonAddCommGrp X).obj ((constantSheaf (smallEtaleTopology X) _).obj M) ≅
      (constantSheaf (ProEt.topology X) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.uliftFunctor.{u + 1}.obj M) :=
  (proetaleComparisonAddCommGrpIso X).app _ ≪≫
    (proetalePullback X AddCommGrpCat.{u + 1}).mapIso
        ((constantCommuteCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).app M) ≪≫
    (toProEt X).sheafPullbackConstantSheafIso _ _ _ _

/-- The forward map of {name}`proetaleComparisonAddCommGrpConstantSheafIso`: the component of
{name}`proetaleComparisonAddCommGrpIso`, then the inverse image of the comparison of the lifted
constant sheaf with the constant sheaf of the lift, followed by the inverse image of constant
sheaves along {lean}`toProEt X`. -/
theorem proetaleComparisonAddCommGrpConstantSheafIso_hom (M : AddCommGrpCat.{u}) :
    (proetaleComparisonAddCommGrpConstantSheafIso X M).hom =
      (proetaleComparisonAddCommGrpIso X).hom.app _ ≫
        (proetalePullback X AddCommGrpCat.{u + 1}).map
          ((constantCommuteCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).hom.app M) ≫
        ((toProEt X).sheafPullbackConstantSheafIso _ _ _ _).hom := by
  rfl

/-- The inverse map of {name}`proetaleComparisonAddCommGrpConstantSheafIso`. -/
theorem proetaleComparisonAddCommGrpConstantSheafIso_inv (M : AddCommGrpCat.{u}) :
    (proetaleComparisonAddCommGrpConstantSheafIso X M).inv =
      ((toProEt X).sheafPullbackConstantSheafIso _ _ _ _).inv ≫
        (proetalePullback X AddCommGrpCat.{u + 1}).map
          ((constantCommuteCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).inv.app M) ≫
        (proetaleComparisonAddCommGrpIso X).inv.app _ := by
  rfl

section

-- Instance search for `HasLimits (ModuleCat.{u + 1} Λ)` gets stuck on a universe constraint in
-- the declarations below, so Mathlib's instance is tried first.
attribute [local instance high] ModuleCat.hasLimits

/-- *The comparison of constant sheaves of modules.* The étale to pro-étale comparison for modules
over {lean}`Λ` sends the constant étale sheaf with value {lean}`M` to the constant pro-étale sheaf
with value the universe lift of {lean}`M`: the universe lift commutes with constant sheaves, as it
preserves sheafification, and the inverse image along the final inclusion {lean}`toProEt X`
preserves constant sheaves. -/
noncomputable def proetaleComparisonConstantSheafIso (M : ModuleCat.{u} Λ) :
    (proetaleComparison X Λ).obj ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M) ≅
      (constantSheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ)).obj
        ((ModuleCat.uliftFunctor.{u + 1, u} Λ).obj M) :=
  (proetalePullback X (ModuleCat.{u + 1} Λ)).mapIso
      ((constantCommuteCompose (smallEtaleTopology X) (ModuleCat.uliftFunctor.{u + 1, u} Λ)).app
        M) ≪≫
    (toProEt X).sheafPullbackConstantSheafIso (ModuleCat.{u + 1} Λ) (smallEtaleTopology X)
      (ProEt.topology X) _

/-- The forward map of {name}`proetaleComparisonConstantSheafIso`: the identification of
{name}`proetaleComparison_def`, then the inverse image of the comparison of the lifted constant
sheaf with the constant sheaf of the lift, followed by the inverse image of constant sheaves along
{lean}`toProEt X`. -/
theorem proetaleComparisonConstantSheafIso_hom (M : ModuleCat.{u} Λ) :
    (proetaleComparisonConstantSheafIso X Λ M).hom =
      eqToHom (Functor.congr_obj (proetaleComparison_def X Λ) _) ≫
        (proetalePullback X (ModuleCat.{u + 1} Λ)).map
          ((constantCommuteCompose (smallEtaleTopology X)
            (ModuleCat.uliftFunctor.{u + 1, u} Λ)).hom.app M) ≫
        ((toProEt X).sheafPullbackConstantSheafIso (ModuleCat.{u + 1} Λ) (smallEtaleTopology X)
          (ProEt.topology X) _).hom := by
  rfl

/-- The inverse map of {name}`proetaleComparisonConstantSheafIso`. -/
theorem proetaleComparisonConstantSheafIso_inv (M : ModuleCat.{u} Λ) :
    (proetaleComparisonConstantSheafIso X Λ M).inv =
      ((toProEt X).sheafPullbackConstantSheafIso (ModuleCat.{u + 1} Λ) (smallEtaleTopology X)
          (ProEt.topology X) _).inv ≫
        (proetalePullback X (ModuleCat.{u + 1} Λ)).map
          ((constantCommuteCompose (smallEtaleTopology X)
            (ModuleCat.uliftFunctor.{u + 1, u} Λ)).inv.app M) ≫
        eqToHom (Functor.congr_obj (proetaleComparison_def X Λ) _).symm := by
  rfl

end

end AlgebraicGeometry.Scheme
