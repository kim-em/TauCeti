/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The complement of a normalised EDS at a divisor

Mathlib's {name}`normEDS_mul_complEDS` proves that the complement witnesses divisibility at every
multiple. This module reindexes that identity at a divisor, using {name}`Int.ediv_mul_cancel`. The
reduced-invariant cancellation in
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant` uses this form
in its residue cases.

## Provenance

Adapted from D. K. Angdinata's
[LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at [dev/modular-curves @
9fec8eba7652][AINTLIB-9fec8eb]. The source declaration is {forward}`normEDS_mul_complEDS_div`; the
upstream file credits David Kurniadi Angdinata as its author.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
-/

public section

variable {R : Type*} [CommRing R] {b c d : R}

/-- *The complement at a divisor.* When $`k \mid n`, the {lean}`k`-complement at index $`n / k`
multiplies {lean}`normEDS b c d k` back up to {lean}`normEDS b c d n`. This is the divisor-indexed
form of Mathlib's {name}`normEDS_mul_complEDS`, which is stated at $`n \cdot k`. -/
theorem normEDS_mul_complEDS_div (k n : ℤ) (hn : k ∣ n) :
    normEDS b c d k * complEDS b c d k (n / k) = normEDS b c d n := by
  rw [normEDS_mul_complEDS, Int.ediv_mul_cancel hn]
