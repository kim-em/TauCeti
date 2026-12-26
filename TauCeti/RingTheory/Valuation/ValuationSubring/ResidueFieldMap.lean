/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue-field map of a pulled-back valuation subring

Let $`A` be a valuation subring of a field $`K` and $`f : k \to K` a ring homomorphism of fields.
The inclusion $`\operatorname{comap}(A, f) \to A` given by $`f` is a local homomorphism
({name}`ValuationSubring.isLocalHom_restrict`), so it induces a map
$`\kappa(\operatorname{comap}(A, f)) \to \kappa(A)` of residue fields.

## Main definitions and results

* {forward}`ValuationSubring.residueFieldMapComap`: the map
  $`\kappa(\operatorname{comap}(A, f)) \to \kappa(A)` of residue fields induced by $`f`.
* {forward}`ValuationSubring.residueFieldMapComap_residue`: it sends the residue of $`a` to the
  residue of $`f(a)`.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K k : Type*} [Field K] [Field k] (A : ValuationSubring K)

/-- The map $`\kappa(\operatorname{comap}(A, f)) \to \kappa(A)` of residue fields induced by a ring
homomorphism {lean}`f : k →+* K`: the inclusion {lean}`A.comap f → A` given by {lean}`f` is a local
homomorphism ({name}`ValuationSubring.isLocalHom_restrict`). -/
noncomputable def residueFieldMapComap (f : k →+* K) :
    ResidueField (A.comap f) →+* ResidueField A :=
  haveI := A.isLocalHom_restrict f rfl
  ResidueField.map (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp)

/-- The map $`\kappa(\operatorname{comap}(A, f)) \to \kappa(A)` sends the residue of {lean}`a` to
the residue of {lean}`f a`. -/
@[simp]
theorem residueFieldMapComap_residue (f : k →+* K) (a : A.comap f) :
    A.residueFieldMapComap f (residue (A.comap f) a) =
      residue A ⟨f a, mem_comap.mp a.property⟩ := by
  have := A.isLocalHom_restrict f rfl
  rw [residueFieldMapComap, ResidueField.map_residue]
  exact congrArg (residue A) (Subtype.ext (RingHom.coe_restrict_apply ..))

end ValuationSubring
