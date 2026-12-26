/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local homomorphisms into subalgebras

Unit reflection ({name}`IsLocalHom`) passes from an algebra $`R \to S` to every subalgebra $`T` of
$`S` ({forward}`Subalgebra.isLocalHom_algebraMap`).

## Main results

* {forward}`Subalgebra.isLocalHom_algebraMap`: if $`R \to S` is a local homomorphism, then
  $`R \to T` is a local homomorphism for every $`T`, a {name}`Subalgebra` of $`S` over $`R`.
-/

public section

namespace Subalgebra

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- If $`R \to S` reflects units, then so does $`R \to T` for every subalgebra {lean}`T` of
{lean}`S`. -/
instance isLocalHom_algebraMap [IsLocalHom (algebraMap R S)] (T : Subalgebra R S) :
    IsLocalHom (algebraMap R T) :=
  have : IsLocalHom ((T.val : T →+* S).comp (algebraMap R T)) := by
    rwa [T.val.comp_algebraMap]
  isLocalHom_of_comp _ (T.val : T →+* S)

end Subalgebra
