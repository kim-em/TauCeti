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
# Principal ideals and their preimages

For a ring homomorphism $`f` into a commutative semiring, the principal ideal $`(a)` lies in the
preimage of the principal ideal $`(b)` exactly when $`b \mid f a`
({forward}`Ideal.span_singleton_le_comap_span_singleton_iff`). This inclusion is the hypothesis of
{name (scope := "Mathlib.RingTheory.Ideal.Quotient.Operations")}`Ideal.quotientMap`, so $`f` induces
a map $`R / (a) \to S / (b)` whenever $`b \mid f a`. For instance, a field extension $`F \to F'`
applied to coefficients induces $`F[t]/(p) \to F'[t]/(q)` for every factor $`q` of the image of
$`p`.

For $`b = f(a)` the inclusion holds over any semiring $`S`
({name (scope := "TauCeti.RingTheory.Ideal.Span.Basic")}`Ideal.span_singleton_le_comap_span_singleton`).
-/

public section

namespace Ideal

/-- The principal ideal $`(a)` lies in the preimage of the principal ideal $`(b)` under a ring
homomorphism {lean}`f` into a commutative semiring exactly when {lean}`b ∣ f a`. This is the
inclusion needed to form the quotient map
{name (scope := "Mathlib.RingTheory.Ideal.Quotient.Operations")}`Ideal.quotientMap`
along {lean}`f`, inducing $`R / (a) \to S / (b)`. -/
theorem span_singleton_le_comap_span_singleton_iff {R S : Type*} [Semiring R] [CommSemiring S]
    {f : R →+* S} {a : R} {b : S} :
    span {a} ≤ (span {b}).comap f ↔ b ∣ f a := by
  rw [span_singleton_le_iff_mem, mem_comap, mem_span_singleton]

end Ideal
