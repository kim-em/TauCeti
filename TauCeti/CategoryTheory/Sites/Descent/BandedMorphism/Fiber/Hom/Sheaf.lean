/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import scripts.DocRoles

set_option doc.verso true

/-!
# The sheaves of fibre morphisms of band-preserving transformations

Let pseudofunctors $`F, G` from {name}`CategoryTheory.LocallyDiscrete` $`C^{\mathrm{op}}` to
{name}`CategoryTheory.Cat` carry $`A`-bandings $`bF`, $`bG`, let $`G` be a prestack for a
Grothendieck topology $`J`, and fix objects $`x` of the fibre of $`F` and $`y` of the fibre of $`G`
over $`U`. For a band-preserving transformation $`X : F \longrightarrow G`, the sheaf $`H_X` on
$`(\operatorname{Over}(U), \operatorname{over}(J, U))` of local morphisms from $`y` to $`X_U x` is
Mathlib's {name (full := CategoryTheory.Pseudofunctor.sheafHom)}`sheafHom` of $`G`, $`J`, $`y` and
$`X_U x`. An arrow $`m : X \longrightarrow Y` of $`\operatorname{HomCategory}(bF, bG)` acts on these
sheaves by postcomposition with the pullback of its component $`m_U x`, and this makes
$`X \mapsto H_X` a functor
{forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor)}`BandedMorphism.fiberHomSheafFunctor`
from band-preserving transformations to sheaves of types (Olsson, Remark 31.5; Groechenig, Wyss and
Ziegler, §2.2.1). It is the composite of the evaluation functor
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.componentFunctor)}`BandedMorphism.componentFunctor`
applied to $`bF`, $`bG`, $`U`, $`x`, sending $`X \mapsto X_U x` with Mathlib's sheaf of morphisms
out of $`y`, made functorial in its target by
{name (full := CategoryTheory.Pseudofunctor.sheafHomFunctor)}`Pseudofunctor.sheafHomFunctor`.

When the fibres of $`G` are groupoids, every arrow of
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.HomCategory)}`HomCategory` is invertible,
so it acts by an isomorphism of sheaves
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafMapIso)}`BandedMorphism.fiberHomSheafMapIso`).
The sections of $`H_X` over $`t : T \longrightarrow U` are then isomorphisms
$`G(t) y \cong G(t) (X_U x)` by Mathlib's
{name (full := CategoryTheory.Groupoid.isoEquivHom)}`Groupoid.isoEquivHom`, and when $`G` is a gerbe
they exist locally over every $`t : T \longrightarrow U`, by
{name (full := CategoryTheory.Pseudofunctor.coversTop_presheafHom)}`Pseudofunctor.coversTop_presheafHom`
applied to
{name (scope := "TauCeti.CategoryTheory.Sites.Descent.IsGerbe")}`CategoryTheory.Pseudofunctor.IsGerbe.exists_covering_hom`,
though possibly with no global section.

## Main declarations

In the namespace {forward}`CategoryTheory.Pseudofunctor.BandedMorphism`:

* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor)}`fiberHomSheafFunctor`
  applied to $`bF`, $`bG`, $`J`, $`U`, $`x`, $`y`: $`X \mapsto`
  {name (full := CategoryTheory.Pseudofunctor.sheafHom)}`sheafHom` of $`G`, $`J`, $`y` and $`X_U x`,
  with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor_obj)}`fiberHomSheafFunctor_obj`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor_obj_obj)}`fiberHomSheafFunctor_obj_obj`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor_map_hom)}`fiberHomSheafFunctor_map_hom`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor_map_hom_app)}`fiberHomSheafFunctor_map_hom_app`.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafMapIso)}`fiberHomSheafMapIso`,
  with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafMapIso_hom)}`fiberHomSheafMapIso_hom`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafMapIso_inv)}`fiberHomSheafMapIso_inv`.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Remark 31.5
* [Michael Groechenig, Dimitri Wyss and Paul
  Ziegler](https://link.springer.com/content/pdf/10.1007/s00222-020-00957-8.pdf), §2.2.1
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}

variable (bF bG) in
/-- *The sheaf of fibre morphisms*, as a functor of the band-preserving transformation: for a
prestack {lean}`G`, the functor sending $`X` to the sheaf $`\operatorname{sheafHom}(G, J, y, X_U x)`
of local morphisms from {lean}`y` to $`X_U x` on {lean}`(Over U, J.over U)`, an arrow
$`m : X \longrightarrow Y` acting by postcomposition with the pullback of $`m_U x`. -/
noncomputable abbrev fiberHomSheafFunctor (J : GrothendieckTopology C) [G.IsPrestack J] (U : C)
    (x : F.obj (.mk (op U))) (y : G.obj (.mk (op U))) :
    HomCategory bF bG ⥤ Sheaf (J.over U) (Type v') :=
  componentFunctor bF bG U x ⋙ G.sheafHomFunctor J y

variable [G.IsPrestack J] {U : C} (x : F.obj (.mk (op U))) (y : G.obj (.mk (op U)))

/-- The sheaf assigned to {lean}`X` is Mathlib's sheaf of morphisms from {lean}`y` to $`X_U x`. -/
theorem fiberHomSheafFunctor_obj (X : HomCategory bF bG) :
    (fiberHomSheafFunctor bF bG J U x y).obj X =
      G.sheafHom J y ((X.obj.app (.mk (op U))).toFunctor.obj x) :=
  (rfl)

/-- The underlying presheaf of the sheaf assigned to {lean}`X` is Mathlib's presheaf of morphisms
from {lean}`y` to $`X_U x`. -/
theorem fiberHomSheafFunctor_obj_obj (X : HomCategory bF bG) :
    ((fiberHomSheafFunctor bF bG J U x y).obj X).obj =
      G.presheafHom y ((X.obj.app (.mk (op U))).toFunctor.obj x) :=
  (rfl)

/-- An arrow $`m : X \longrightarrow Y` acts on the underlying presheaves by postcomposition with
$`m_U x`. -/
theorem fiberHomSheafFunctor_map_hom {X Y : HomCategory bF bG} (m : X ⟶ Y) :
    ((fiberHomSheafFunctor bF bG J U x y).map m).hom =
      G.presheafHomPostcomp y ((m.hom.as.app (.mk (op U))).toNatTrans.app x) :=
  (rfl)

/-- An arrow $`m : X \longrightarrow Y` sends a local morphism {lean}`p` over
$`t : T \longrightarrow U` to {lean}`p` followed by the pullback of $`m_U x` along $`t`. -/
theorem fiberHomSheafFunctor_map_hom_app {X Y : HomCategory bF bG} (m : X ⟶ Y)
    (T : (Over U)ᵒᵖ) (p : ((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj T) :
    ((fiberHomSheafFunctor bF bG J U x y).map m).hom.app T p =
      p ≫ (G.map T.unop.hom.op.toLoc).toFunctor.map
        ((m.hom.as.app (.mk (op U))).toNatTrans.app x) :=
  G.presheafHomPostcomp_app_apply y _ T p

variable [∀ U : C, IsGroupoid (G.obj (.mk (op U)))]

/-- *An arrow of band-preserving transformations acts by an isomorphism of fibre morphism
sheaves*: the image of {lean}`homIso m` under {name}`fiberHomSheafFunctor`. -/
noncomputable def fiberHomSheafMapIso {X Y : HomCategory bF bG} (m : X ⟶ Y) :
    (fiberHomSheafFunctor bF bG J U x y).obj X ≅ (fiberHomSheafFunctor bF bG J U x y).obj Y :=
  (fiberHomSheafFunctor bF bG J U x y).mapIso (homIso m)

@[simp]
theorem fiberHomSheafMapIso_hom {X Y : HomCategory bF bG} (m : X ⟶ Y) :
    (fiberHomSheafMapIso x y m).hom = (fiberHomSheafFunctor bF bG J U x y).map m := by
  rw [fiberHomSheafMapIso, Functor.mapIso_hom, homIso_hom]

/-- The inverse of
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafMapIso)}`fiberHomSheafMapIso`
applied to {lean}`m` is the action of the inverse arrow {lean}`(homIso m).inv`. -/
@[simp]
theorem fiberHomSheafMapIso_inv {X Y : HomCategory bF bG} (m : X ⟶ Y) :
    (fiberHomSheafMapIso x y m).inv =
      (fiberHomSheafFunctor bF bG J U x y).map (homIso m).inv :=
  (rfl)

end CategoryTheory.Pseudofunctor.BandedMorphism
