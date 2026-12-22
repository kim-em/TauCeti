/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.CategoryTheory.Subobject.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Noetherian modules as Noetherian objects of {name}`ModuleCat`

A bundled module is a Noetherian object of {name}`ModuleCat` $`R` (Mathlib's
{name}`CategoryTheory.IsNoetherianObject`: its subobjects satisfy the ascending chain condition)
exactly when it is a Noetherian module, since {name}`ModuleCat.subobjectModule` of $`M` identifies
its subobjects with its submodules ({forward}`ModuleCat.isNoetherianObject_iff`). This is the
Noetherian counterpart of
{name (scope := "TauCeti.Algebra.Category.ModuleCat.Artinian")}`ModuleCat.isArtinianObject_iff`.
Over a Noetherian ring the object property is equivalent to finite generation
({forward}`ModuleCat.isNoetherianObject_iff_finite`).
-/

public section

namespace ModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- A bundled {lean}`R`-module is a Noetherian object of {lean}`ModuleCat R` iff it is a Noetherian
{lean}`R`-module. -/
@[simp]
theorem isNoetherianObject_iff (M : ModuleCat.{u} R) :
    IsNoetherianObject M ↔ IsNoetherian R M := by
  rw [isNoetherianObject_iff_of_orderIso (subobjectModule M), isNoetherian_iff]

/-- Over a Noetherian ring, the Noetherian objects of the module category are exactly
the finitely generated modules. -/
theorem isNoetherianObject_iff_finite [IsNoetherianRing R] (M : ModuleCat.{u} R) :
    isNoetherianObject M ↔ Module.Finite R M :=
  (isNoetherianObject.is_iff M).symm.trans <| (isNoetherianObject_iff M).trans
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end ModuleCat
