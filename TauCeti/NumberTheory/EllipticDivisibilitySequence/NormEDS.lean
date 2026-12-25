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
# Special values of a normalised elliptic divisibility sequence

Mathlib identifies {lean}`normEDS (2 : ℤ) 3 2` with the identity sequence and computes its
2-complement. This module transports those identities along {name}`Int.castRingHom` to
arbitrary commutative rings.

## Main results

* {forward}`normEDS_two_three_two_eq_intCast`:
  {lean}`∀ {R : Type} [CommRing R], normEDS (2 : R) 3 2 = Int.cast`.
* {forward}`complEDS₂_two_three_two_eq_two`: the 2-complement is constantly $`2` over any
  commutative ring, extending Mathlib's integer-valued result.

## Provenance

Adapted from D. K. Angdinata's
[projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in
AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, branch main at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]). The upstream file credits David
Kurniadi Angdinata as its author. The special values extend its {name}`normEDS_two_three_two` and
its 2-complement lemma
[compl₂EDS\_two\_three\_two][EllipticDivisibilitySequence-1243] from integers to arbitrary
commutative rings.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[EllipticDivisibilitySequence-1243]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1243
-/

public section

/-- *The 2-complement of $`\operatorname{normEDS}(2, 3, 2)` is the constant $`2`, over any
commutative ring*: the complement of {lean}`n` in $`2n` for the integer-cast sequence. -/
@[simp]
theorem complEDS₂_two_three_two_eq_two (R : Type*) [CommRing R] (n : ℤ) :
    complEDS₂ (2 : R) 3 2 n = 2 := by
  have h := map_complEDS₂ (f := Int.castRingHom R) (b := (2 : ℤ)) (c := 3) (d := 2) n
  rw [complEDS₂_two_three_two] at h
  simpa using h.symm

/-- *$`\operatorname{normEDS}(2, 3, 2)` is the integer cast, over any commutative ring.* The
identity on $`\mathbb{Z}` transported along the unique ring map out of it. -/
@[simp]
theorem normEDS_two_three_two_eq_intCast (R : Type*) [CommRing R] :
    normEDS (2 : R) 3 2 = Int.cast := by
  funext n
  have h := map_normEDS (f := Int.castRingHom R) (b := (2 : ℤ)) (c := 3) (d := 2) n
  rw [normEDS_two_three_two] at h
  simpa using h.symm
