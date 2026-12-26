/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral trace on extended ideals

Mathlib's {name}`Algebra.intTrace` for $`A` and $`B` is the trace of a finite extension of
integrally closed domains $`B / A`, restricted from the fraction fields to the rings themselves.
This file records that it is compatible with the ideals of the base: the trace carries the extended
ideal $`p \cdot B` of an ideal $`p` of $`A` back into $`p`. This is the case of the trace of the
general fact {name}`LinearMap.apply_mem_of_mem_smul_top`, that an $`A`-linear functional carries
$`p \cdot B` into $`p`, since $`p \cdot B` is the extended ideal $`p \cdot B`.

This is the elementary half of the computation of the trace of an ideal of $`B`. The other half,
which reads the exact image off the different ideal, is in
{module -checked}`TauCeti.RingTheory.DedekindDomain.Different.Trace`.

## Main results

* {forward}`Algebra.intTrace_mem_of_mem_map`: $`\operatorname{Tr}(p \cdot B) \subseteq p`.
-/

public section

namespace Algebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [IsIntegrallyClosed B]
variable [Module.Finite A B] [Module.IsTorsionFree A B]

/-- The integral trace carries the extended ideal $`p \cdot B` of an ideal {lean}`p` of the base
ring back into {lean}`p`: it is an {lean}`A`-linear functional on {lean}`B`, and
$`p \cdot B = p \cdot B`. -/
theorem intTrace_mem_of_mem_map {p : Ideal A} {x : B} (hx : x ∈ p.map (algebraMap A B)) :
    intTrace A B x ∈ p :=
  (intTrace A B).apply_mem_of_mem_smul_top (by rwa [Ideal.smul_top_eq_map])

end Algebra
