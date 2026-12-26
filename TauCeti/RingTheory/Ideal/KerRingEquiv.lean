/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels along ring isomorphisms

Precomposing a ring homomorphism $`g` with a ring isomorphism $`e` transports its kernel: the kernel
of $`g \circ e` is an ideal $`I` exactly when the kernel of $`g` is the image of $`I` under $`e`
({forward}`RingHom.ker_comp_ringEquiv_eq_iff`). This moves a kernel statement proved for $`g` to any
reparametrisation of its source.
-/

public section

/-- Precomposing with a ring isomorphism {lean}`e` transports kernels: the kernel of $`g \circ e` is
{lean}`I` exactly when the kernel of {lean}`g` is the image of {lean}`I` under {lean}`e`. -/
theorem RingHom.ker_comp_ringEquiv_eq_iff {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (g : S →+* T) (e : R ≃+* S) (I : Ideal R) :
    RingHom.ker (g.comp (e : R →+* S)) = I ↔ RingHom.ker g = I.map e := by
  rw [← RingHom.comap_ker]
  exact ⟨fun h ↦ by rw [← h, Ideal.map_comap_of_surjective _ e.surjective],
    fun h ↦ by rw [h, Ideal.comap_map_of_bijective _ e.bijective]⟩
