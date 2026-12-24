/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Free
public import TauCeti.CategoryTheory.Preadditive.Semiperfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Semiperfectness of the linearization of a thin category

For a commutative ring $`R` and a thin category $`C`, for instance a preorder, the endomorphism ring
of each object of {forward_lean (ns := CategoryTheory)}`Free R C` is $`R`
({name}`CategoryTheory.Free.endAlgEquiv`). Hence {forward_lean (ns := CategoryTheory)}`Free R C` is
a semiperfect category when $`R` is a semiperfect ring
({forward}`TauCeti.isSemiperfectCategory_free`), for instance a field.
-/

public section

open CategoryTheory

namespace TauCeti

variable (R : Type*) [CommRing R] (C : Type*) [Category C] [Quiver.IsThin C]

/-- *The linearization of a thin category over a semiperfect ring is semiperfect*: its
endomorphism rings are the ring of scalars. -/
instance isSemiperfectCategory_free [IsSemiperfectRing R] : IsSemiperfectCategory (Free R C) where
  isSemiperfectRing_end X := (Free.endAlgEquiv R (C := C) X).toRingEquiv.isSemiperfectRing

end TauCeti
