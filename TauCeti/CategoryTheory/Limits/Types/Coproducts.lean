/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Coproducts in the category of types

This file records the colimit cofan presenting a type $`M : \operatorname{Type} u` as the coproduct
of $`M` copies of {forward_lean}`PUnit.{u + 1}` ({forward}`TauCeti.Types.isColimitPUnitCofan`).
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.Types

/-- A type {lean}`M : Type u` is the categorical coproduct of {lean}`M` copies of
{lean}`PUnit.{u + 1}` via the singleton-picking inclusions
{lean}`fun m : M ↦ (fun _ : PUnit.{u + 1} ↦ m)`. -/
noncomputable def isColimitPUnitCofan (M : Type u) :
    IsColimit (Cofan.mk M (fun m ↦ TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ m))) :=
  Cofan.IsColimit.mk _ (fun s ↦ TypeCat.ofHom fun m ↦ s.inj m PUnit.unit)
    (fun s m ↦ by ext ⟨⟩; rfl)
    (fun s f hf ↦ by ext m; exact congrArg (fun g ↦ g PUnit.unit) (hf m))

/-- The universal map out of {lean}`isColimitPUnitCofan M` sends $`m : M` to
the image of {lean}`PUnit.unit` under the $`m`-th inclusion of {lean}`s`, i.e. it is
{lean}`fun m : M ↦ s.inj m PUnit.unit`. -/
@[simp]
theorem isColimitPUnitCofan_desc (M : Type u)
    (s : Cofan (fun _ : M ↦ PUnit.{u + 1})) :
    (isColimitPUnitCofan M).desc s = TypeCat.ofHom fun m ↦ s.inj m PUnit.unit :=
  (rfl)

/-- The universal map out of {lean}`isColimitPUnitCofan M` evaluates at $`m : M` by applying the
{lean}`m`-th injection of the target cofan to {name}`PUnit.unit`. -/
theorem isColimitPUnitCofan_desc_apply (M : Type u)
    (s : Cofan (fun _ : M ↦ PUnit.{u + 1})) (m : M) :
    (isColimitPUnitCofan M).desc s m = s.inj m PUnit.unit :=
  (rfl)

end TauCeti.Types
