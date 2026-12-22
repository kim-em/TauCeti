/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.MonoidalClosed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import scripts.DocRoles

set_option doc.verso true

/-!
# The closed monoidal category of sheaves of modules

Let $`R` be a sheaf of commutative rings on a small site. This file makes sheaves of $`R`-modules
into a closed symmetric monoidal category. Consequently, tensoring on the left has the internal Hom
functor as a right adjoint; Mathlib's standard
{name (full := CategoryTheory.ihom.adjunction)}`ihom.adjunction`,
{name (full := CategoryTheory.ihom.ev)}`ihom.ev`, and
{name (full := CategoryTheory.ihom.coev)}`ihom.coev` provide the tensor--Hom adjunction, evaluation,
and coevaluation.

Presheaves of modules form a closed monoidal category by
{name}`TauCeti.PresheafOfModules.monoidalClosed`. Day's reflection theorem transports this closed
structure across the reflective sheafification adjunction. Thus the internal Hom of sheaves is
the sheafification of the presheaf internal Hom.

## Main declarations

* {forward}`TauCeti.SheafOfModules.presheafMonoidalClosed` transfers the closed structure of
  {name}`TauCeti.PresheafOfModules.monoidalClosed` to presheaves of modules over the ring presheaf
  underlying $`R`;
* {forward}`TauCeti.SheafOfModules.monoidalClosed` gives the closed structure on sheaves of modules;
* {forward}`TauCeti.SheafOfModules.monoidalPreadditive` makes tensoring additive in each variable;
* {forward}`SheafOfModules.ihom_obj` and {forward}`SheafOfModules.ihom_map` describe the internal
  Hom on objects and morphisms by sheafification.
* {forward}`SheafOfModules.dual` is the internal Hom into the unit. An isomorphism $`e : M \cong N`
  induces $`\operatorname{dual}(M) \cong \operatorname{dual}(N)` by evaluating
  {name (scope := "TauCeti.CategoryTheory.Monoidal.Closed.Basic")}`CategoryTheory.Iso.ihomCongrLeft`
  of $`e` at the unit.

The use of the special adjoint functor theorem and Day reflection follows the construction of
closed monoidal structures on sheaf categories in Mathlib's
{module}`Mathlib.CategoryTheory.Monoidal.Braided.Reflection` and
{module -checked}`Mathlib.Condensed.Light.Monoidal`.
-/

public section

open CategoryTheory

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})

namespace TauCeti.SheafOfModules

/-- The closed monoidal structure on presheaves of modules over the ring presheaf underlying
{lean}`R`, transferred from {name}`TauCeti.PresheafOfModules.monoidalClosed` so that instance search
finds it at {lean}`(ringCatSheaf R).obj`. -/
instance presheafMonoidalClosed :
    MonoidalClosed (PresheafOfModules.{u} (ringCatSheaf R).obj) :=
  inferInstanceAs (MonoidalClosed (PresheafOfModules.{u}
    (R.obj ⋙ forget₂ CommRingCat RingCat.{u})))

/-- The closed symmetric monoidal structure on sheaves of {lean}`R`-modules. It is obtained from the
closed structure on presheaves of modules by Day's reflection theorem. -/
instance monoidalClosed : MonoidalClosed (SheafOfModules.{u} (ringCatSheaf R)) :=
  Monoidal.Reflective.monoidalClosed
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj))

/-- The tensor product of sheaves of modules is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf R)) :=
  monoidalPreadditive_of_isLeftAdjoint _

end TauCeti.SheafOfModules

namespace SheafOfModules

open TauCeti.SheafOfModules (ringCatSheaf)

variable {R} (M : SheafOfModules.{u} (ringCatSheaf R))

-- Day reflection chooses the composite of the inclusion, presheaf internal Hom and
-- sheafification as its right adjoint. Both formulas thus hold by definition.

/-- The internal Hom of sheaves of modules is the sheafification of the internal Hom of their
underlying presheaves of modules. -/
@[simp]
theorem ihom_obj (N : SheafOfModules.{u} (ringCatSheaf R)) :
    (ihom M).obj N =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((ihom M.val).obj N.val) := rfl

/-- On morphisms, the internal Hom of sheaves of modules is induced by sheafification from the
internal Hom of presheaves of modules. -/
@[simp]
theorem ihom_map {N P : SheafOfModules.{u} (ringCatSheaf R)} (f : N ⟶ P) :
    (ihom M).map f =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((ihom M.val).map f.val) := rfl

/-- The internal-Hom dual of a sheaf of modules. -/
abbrev dual : SheafOfModules.{u} (ringCatSheaf R) :=
  (ihom M).obj (unit (ringCatSheaf R))

end SheafOfModules

end
