/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Stalks
import scripts.DocRoles

set_option doc.verso true

/-!
# Stalks of inverse images of sheaves

Let $`f : X \longrightarrow Y` be a continuous map and $`F` a sheaf on $`Y` valued in a concrete
category admitting sheafification on $`X`. The stalk at $`x` of the inverse image sheaf $`f^{-1} F`
is the stalk of $`F` at $`f(x)` ({forward}`TopCat.Sheaf.stalkPullbackIso`). Mathlib's
{name}`TopCat.Presheaf.stalkPullbackIso` gives this for the presheaf inverse image, and
{name}`TopCat.Sheaf.pullback` is the sheafification of that presheaf
({name}`TopCat.Sheaf.pullbackIso`), which does not change stalks
({name}`TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify`). In particular the stalks of the
restriction of a sheaf to a subspace are its stalks at the points of the subspace.
-/

public section

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable (A : Type*) [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y : TopCat.{u}}

/-- The stalk at {lean}`x` of the inverse image $`f^{-1} F` of a sheaf is the stalk of {lean}`F` at
{lean}`f x`. This is Mathlib's {name}`TopCat.Presheaf.stalkPullbackIso` for the presheaf inverse
image, followed by the invariance of stalks under sheafification. -/
def stalkPullbackIso (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) :
    F.presheaf.stalk (f x) ≅ ((pullback A f).obj F).presheaf.stalk x :=
  -- The instance is passed explicitly: `isIso_stalkFunctor_map_toSheafify` is stated for a map in
  -- `X.Presheaf A`, and instance search does not find it for the same map elaborated here.
  Presheaf.stalkPullbackIso A f F.presheaf x ≪≫
    @asIso _ _ _ _ _
      (isIso_stalkFunctor_map_toSheafify x ((Presheaf.pullback A f).obj F.presheaf)) ≪≫
    (stalkFunctor A x).mapIso ((sheafToPresheaf _ A).mapIso ((pullbackIso A f).app F)).symm

/-- {name}`TopCat.Sheaf.stalkPullbackIso` is Mathlib's stalk map
{name}`TopCat.Presheaf.stalkPullbackHom` for the presheaf inverse image, followed by the stalk maps
of the sheafification unit and of the identification {name}`TopCat.Sheaf.pullbackIso` of the sheaf
inverse image with the sheafified presheaf inverse image. -/
theorem stalkPullbackIso_hom (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) :
    (stalkPullbackIso A f F x).hom = Presheaf.stalkPullbackHom A f F.presheaf x ≫
      (stalkFunctor A x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((Presheaf.pullback A f).obj F.presheaf)) ≫
      (stalkFunctor A x).map ((pullbackIso A f).inv.app F).hom :=
  (rfl)

end TopCat.Sheaf
