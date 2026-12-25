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
# The doubling relations of an elliptic sequence

{name}`IsEllipticSequence` of $`W` says that {name}`IsEllipticNet.rel` of $`W, p, q, r, 0` vanishes
for all $`p, q, r`. Mathlib's {name}`IsEllipticNet.rel_odd` and
{forward (full := IsEllipticSequence.rel_even)}`rel_even` evaluate that relator at the two instances
relating a doubled index to its neighbours, but they give the relator's _value_ rather than the
relation that follows from its vanishing.

This file draws that consequence: from {name}`IsEllipticSequence` of $`W`, the doubled-index term
stands in a fixed relation to its neighbours, at both parities. These are the two doubling
recurrences of an elliptic sequence;
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Descent` shows that, under the
usual normalisation hypotheses, they characterise elliptic nets and sequences.

## Main results

* {forward}`IsEllipticSequence.rel_odd`: from {name}`IsEllipticSequence` of $`W`,
  $`W(2 \cdot m + 1) \cdot W(1)^3 = W(m + 2) \cdot W(m)^3 - W(m - 1) \cdot W(m + 1)^3`.
* {forward}`IsEllipticSequence.rel_even`: from {name}`IsEllipticSequence` of $`W`,
  $`W(2 \cdot m) \cdot W(2) \cdot W(1)^2 = W(m) \cdot (W(m - 1)^2 \cdot W(m + 2) - W(m - 2) \cdot W(m + 1)^2)`.

## Implementation notes

The equations *relate* the doubled-index term to its neighbours; they do not determine it. Nothing
here inverts $`W(1)` or $`W(2) \cdot W(1)^2`, and over an arbitrary {name}`CommRing` neither need be
a unit, so solving for $`W(2 \cdot m + 1)` or $`W(2 \cdot m)` requires a hypothesis this file does
not carry.

## Provenance

Adapted from D. K. Angdinata's
[LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main branch at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declarations OddRec, EvenRec,
rel₃_iff_oddRec and rel₃_iff_evenRec. That file's header names
David Kurniadi Angdinata as its author; following this repository's convention for adapted
material the upstream authorship is credited here rather than in the copyright header. J. Xu is
acknowledged for the surrounding LutzNagell development — he authors
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal` and co-authors
[DivisionPolynomialOmega.lean][DivisionPolynomialOmega] at the same revision — as context for this
port, not as an author of the declarations above.

The source states its equivalences against Rel₃, a three-index relation of its own, and carries
OddRec / EvenRec as {lean}`Prop` definitions naming the right-hand sides. Mathlib supplies
Rel₃ as $`\operatorname{rel}(W, p, q, r, 0)` — the shape {name}`IsEllipticSequence` quantifies
over — and supplies {forward (full := IsEllipticSequence.rel_odd)}`rel_odd` /
{forward (full := IsEllipticSequence.rel_even)}`rel_even` as the evaluations at these two instances,
so only the consequence drawn here remains.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
-/

public section

namespace IsEllipticSequence

variable {R : Type*} [CommRing R] {W : ℤ → R}

/-- *The odd doubling relation of an elliptic sequence*: for every {lean}`m`,
{lean}`W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3`. -/
theorem rel_odd (h : IsEllipticSequence W) (m : ℤ) :
    W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3 := by
  linear_combination h (m + 1) m 1 - IsEllipticNet.rel_odd W m

/-- *The even doubling relation of an elliptic sequence*: for every {lean}`m`,
{lean}`W (2 * m) * W 2 * W 1 ^ 2 = W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2)`.
-/
theorem rel_even (h : IsEllipticSequence W) (m : ℤ) :
    W (2 * m) * W 2 * W 1 ^ 2 =
      W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2) := by
  linear_combination h (m + 1) (m - 1) 1 - IsEllipticNet.rel_even W m

end IsEllipticSequence
