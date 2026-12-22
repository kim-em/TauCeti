/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithful flatness of flat bialgebras

A flat commutative bialgebra $`H` over a commutative ring $`R` is faithfully flat over $`R`: the
counit $`H \to R` is a retraction of the unit $`R \to H`, and a flat ring homomorphism with a
retraction is faithfully flat ({name}`RingHom.FaithfullyFlat.of_flat_of_comp_eq_id`). This applies
in particular to the coordinate algebras of smooth affine group schemes.

## Main results

* {forward}`Bialgebra.faithfullyFlat_of_flat`: a flat commutative bialgebra is faithfully flat over
  its base ring.
-/

public section

/-- *A flat commutative bialgebra is faithfully flat over its base ring*: the counit is a
retraction of the unit $`R \to H`. -/
theorem Bialgebra.faithfullyFlat_of_flat {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
    [Module.Flat R H] : Module.FaithfullyFlat R H :=
  RingHom.faithfullyFlat_algebraMap_iff.mp
    (RingHom.FaithfullyFlat.of_flat_of_comp_eq_id (g := (Bialgebra.counitAlgHom R H).toRingHom)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.ext fun x ↦ (Bialgebra.counitAlgHom R H).commutes x))
