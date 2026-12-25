/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The sixth term of a normalised elliptic divisibility sequence

Mathlib computes the terms of {name}`normEDS` up to the fourth ({name}`normEDS_zero`,
{name}`normEDS_one`, {name}`normEDS_two`, {name}`normEDS_three`, {name}`normEDS_four`) and stops.
This file adds the sixth,

$`\operatorname{normEDS}(b, c, d, 6) = (\operatorname{normEDS}(b, c, d, 5) - d^2) \cdot b \cdot c`,

expressed through the fifth rather than expanded. The fifth term does have a closed form,
$`\operatorname{normEDS}(b, c, d, 5) = d \cdot b^4 - c^3`, but the factored shape above is the one
the divisibility arguments downstream consume, so the statement keeps
$`\operatorname{normEDS}(\_, 5)` rather than substituting it.

Adapted from D. K. Angdinata's
[LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main branch at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746], path
[projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence]),
declaration {forward (full := TauCeti.normEDS_six)}`normEDS_six`. That file's header lists
David Kurniadi Angdinata as author; following this repository's convention for adapted material,
the upstream authorship is credited here rather than in the copyright header. J. Xu is acknowledged
for the surrounding LutzNagell development — he authors
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal` and co-authors
[DivisionPolynomialOmega.lean][DivisionPolynomialOmega] at the same revision — as context for this
port, not as an author of the declarations above.

*Adaptations:* converted to this repository's module system, placed in the TauCeti namespace as
{forward}`TauCeti.normEDS_six` (its arguments are ring elements, so no Mathlib type's namespace
would give it dot notation), and restated for Mathlib's current names — the source predates the
renames that produced {name}`complEDS₂` and {name}`normEDS_mul_complEDS₂`. The source
unfolds {name}`complEDS₂` (under its old name) and re-evaluates it at $`3` from the
{name}`preNormEDS` values; Mathlib now has the {attr}`@[simp]` lemma {name}`complEDS₂_three`, so
that evaluation is done by {tactic}`simp`.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] (b c d : R)

/-- *The sixth term of a normalised elliptic divisibility sequence*, through the fifth:
$`W_6 = (W_5 - d^2) b c`. This continues Mathlib's {name}`normEDS_zero` through
{name}`normEDS_four`, which stop at the fourth term. -/
@[simp]
theorem normEDS_six : normEDS b c d 6 = (normEDS b c d 5 - d ^ 2) * b * c := by
  have h := normEDS_mul_complEDS₂ b c d 3
  simp [normEDS, Int.even_iff] at h ⊢
  linear_combination -h

end TauCeti

end
