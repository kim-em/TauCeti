/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.RepresentationTheory.ExteriorPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of linear automorphisms

The induced map $`f \mapsto \bigwedge^n f` on the $`n`-th exterior power is the exterior power
{name}`Representation.exteriorPower` of the tautological representation of {name}`Module.End` $`R`
$`M` on $`M`. On units it gives a group homomorphism of linear automorphisms.

## Main definitions

* {forward}`LinearMap.GeneralLinearGroup.exteriorPowerHom`: the action $`f \mapsto \bigwedge^n f` of
  linear automorphisms of $`M` on $`\bigwedge_R^n M`.
-/

public section

namespace LinearMap.GeneralLinearGroup

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)

/-- *Exterior powers of linear automorphisms*: $`f \mapsto \bigwedge^n f`. -/
noncomputable def exteriorPowerHom :
    GeneralLinearGroup R M →* GeneralLinearGroup R (⋀[R]^n M) :=
  Units.map (Representation.exteriorPower (MonoidHom.id (Module.End R M)) n)

variable {R M n} in
@[simp]
theorem coe_exteriorPowerHom (f : GeneralLinearGroup R M) :
    (exteriorPowerHom R M n f : Module.End R (⋀[R]^n M)) =
      exteriorPower.map n (f : Module.End R M) :=
  Representation.exteriorPower_apply _ n (f : Module.End R M)

end LinearMap.GeneralLinearGroup
