/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated restriction of topological representations

This file supplements Mathlib's restriction {name}`TopRep.res` φ of a topological representation
along a monoid homomorphism $`\varphi` with its behaviour under composition: restricting along
$`\varphi` and then along $`\psi` is restricting along {name}`MonoidHom.comp` φ ψ, restricting along
the identity does nothing, and so restricting along a group isomorphism and then along its inverse
gives the representation back.

## Main results

* {forward}`TopRep.res_res`:
  $`\operatorname{Res}_{\psi}(\operatorname{Res}_{\varphi} X) = \operatorname{Res}_{\varphi \circ \psi} X`.
* {forward}`TopRep.res_id`: $`\operatorname{Res}_{\mathrm{id}} X = X`.
* {forward}`TopRep.res_symm_res`: $`\operatorname{Res}_{e^{-1}} (\operatorname{Res}_e X) = X` for
  $`e : H \simeq_{*} G`.
-/

public section

namespace TopRep

variable {k G H K : Type*} [Ring k] [TopologicalSpace k] [Group G] [Group H] [Monoid K]

/-- Restricting along {lean}`φ` and then along {lean}`ψ` is restricting along the composite
{lean}`φ.comp ψ`. -/
@[simp]
theorem res_res (φ : H →* G) (ψ : K →* H) (X : TopRep k G) :
    res ψ (res φ X) = res (φ.comp ψ) X :=
  rfl

/-- Restricting along the identity gives back the representation. -/
@[simp]
theorem res_id (X : TopRep k G) : res (MonoidHom.id G) X = X :=
  rfl

-- Not `@[simp]`: `simp` already proves it from `res_res`,
-- `MulEquiv.toMonoidHom_comp_toMonoidHom_symm` and `res_id`.
/-- Restricting along {lean}`e : H ≃* G` and then along $`e^{-1}` gives back the representation. -/
theorem res_symm_res (e : H ≃* G) (X : TopRep k G) :
    res e.symm.toMonoidHom (res e.toMonoidHom X) = X := by
  simp

end TopRep
