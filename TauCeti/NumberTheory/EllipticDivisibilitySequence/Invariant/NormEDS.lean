/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic
public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant of a normalised EDS

For an elliptic net $`W`,
{name (full := IsEllipticNet.invarNum_mul_invarDenom)}`invarNum_mul_invarDenom` gives the
*cross-multiplied* identity
$`\operatorname{invarNum}(W, s, m) \cdot \operatorname{invarDenom}(W, s, n) = \operatorname{invarNum}(W, s, n) \cdot \operatorname{invarDenom}(W, s, m)`.
Over a general {name}`CommRing` that is all it gives: a denominator may vanish or be a zero divisor,
so there is no quotient to call constant —
{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic` makes the same caveat. A
normalised EDS is an elliptic net unconditionally ({name}`IsEllipticNet.normEDS`), so evaluating at
the single index $`n = 2` yields the stated cross-multiplied identity for every other index.

## Main results

* {forward (full := IsEllipticNet.invarNum_normEDS_one_two)}`invarNum_normEDS_one_two`,
  {forward (full := IsEllipticNet.invarDenom_normEDS_one_two)}`invarDenom_normEDS_one_two`: at
  $`s = 1`, $`n = 2` the numerator is $`(d + b^4) \cdot b` and the denominator is $`c \cdot b`.
* {forward (full := IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul)}`invarNum_normEDS_one_mul_eq_invarDenom_mul`:
  the cross-multiplied consequence,
  $`\operatorname{invarNum}(\operatorname{normEDS}(b, c, d), 1, m) \cdot c = \operatorname{invarDenom}(\operatorname{normEDS}(b, c, d), 1, m) \cdot (d + b^4)`,
  for every $`m` and with no hypothesis on $`b`, $`c`, $`d`.

## Implementation notes

Instantiating {name (full := IsEllipticNet.invarNum_mul_invarDenom)}`invarNum_mul_invarDenom` at
$`(s, m, n) = (1, m, 2)` and substituting the two values above gives the target multiplied through
by $`b`:

$`(\operatorname{invarNum}(\operatorname{normEDS}(b, c, d), 1, m) \cdot c) \cdot b = (\operatorname{invarDenom}(\operatorname{normEDS}(b, c, d), 1, m) \cdot (d + b^4)) \cdot b`

Cancelling that $`b` needs $`b` to be a nonzerodivisor, which is *not* implied by
{name}`IsEllipticNet.normEDS` being unconditional — that is a fact about the net property, not about
cancellation. The hypothesis is discharged by universal specialisation: prove the statement over
{lean}`MvPolynomial NormEDSParam ℤ`, where the indeterminate
{lean}`(MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)` _is_ a nonzerodivisor, then
specialise along {name (full := MvPolynomial.aeval)}`aeval`. The private
{forward}`IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem` is the
hypothesis-carrying form, and exists only to be specialised.

*Neither evaluation is a simp lemma*, and the two have different reasons.
{name (full := IsEllipticNet.invarDenom_def)}`invarDenom_def` and
{name (full := IsEllipticNet.invarNum_def)}`invarNum_def` are themselves {attr}`@[simp]`, so at
equal priority they expand the left-hand sides first: neither is in simp normal form, and tagging
either would fail the {name (full := Batteries.Linter.simpNF)}`simpNF` linter. For the denominator
that is the whole story, and it costs nothing — plain {tactic}`simp` reaches $`c \cdot b` unaided.
The numerator is a genuine rewrite the default set does not perform:
its proof needs {tactic}`ring` after the expansions, so {tactic}`simp` alone
does not normalise $`\operatorname{invarNum}(\operatorname{normEDS}(b, c, d), 1, 2)` to
$`(d + b^4) \cdot b`. Raising it to {attr}`@[simp high]`, the escape
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant` uses for its
own numerator lemma, is what is declined here: a module importing both this file and
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant` would then
carry two {attr}`simp high` lemmas rewriting
$`\operatorname{invarNum}(\operatorname{normEDS}(b, c, d), 1, 2)` to different normal forms, since
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant")}`IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul`
fires for every $`m`, including $`2`. That clash is a fact about the consumer's environment rather
than this module's, which is why it is recorded here rather than left to be rediscovered. Both stay
useful as rewrites named explicitly, which is how the proof below uses them.

## Provenance

Adapted from D. K. Angdinata's
[projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in
AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at [dev/modular-curves @
9fec8eba7652][AINTLIB-9fec8eb]. Source declarations the numerator evaluation at $`2`
([:977][EllipticDivisibilitySequence-977]), the denominator evaluation at $`2`
([:980][EllipticDivisibilitySequence-980]), the nonzerodivisor-hypothesis form of the invariant
identity ([:1485][EllipticDivisibilitySequence-1485]) and unconditional invariant lemma (named after
$`\operatorname{invar}_2`) ([:1492][EllipticDivisibilitySequence-1492]). That file's header credits
David Kurniadi Angdinata as author; following this repository's convention for adapted material the
upstream authorship is credited here rather than in the copyright header.

All four are renamed here. The source's unconditional invariant lemma (named after
$`\operatorname{invar}_2`) advertises an index $`2` that its statement never mentions — the $`2`
enters only through the proof — so it is
{forward (full := IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul)}`invarNum_normEDS_one_mul_eq_invarDenom_mul`
below, describing the conclusion, and its hypothesis-carrying helper is
{forward (full := IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem)}`invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem`.
The two evaluations gain the first index: {name (full := IsEllipticNet.invarNum)}`invarNum` and
{name (full := IsEllipticNet.invarDenom)}`invarDenom` take two, and the source's names, ending in
the index $`2`, name only the second, so the indices $`1, 2` at the end of
{forward (full := IsEllipticNet.invarNum_normEDS_one_two)}`invarNum_normEDS_one_two` and
{forward (full := IsEllipticNet.invarDenom_normEDS_one_two)}`invarDenom_normEDS_one_two` are what
distinguish them from an evaluation at some other $`s`. The
source's intermediate invariant step needs no declaration at all: it is this repository's
{name (full := IsEllipticNet.invarNum_mul_invarDenom)}`invarNum_mul_invarDenom` applied to
{name}`IsEllipticNet.normEDS`.

## Placement

{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic` states the invariant of
a general elliptic net and the cross-multiplication identity it satisfies; this file is its
specialisation to {name}`normEDS`. They share the Invariant subject directory rather than sitting
flat beside each other, so that further specialisations have somewhere to go.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[EllipticDivisibilitySequence-977]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L977
[EllipticDivisibilitySequence-980]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L980
[EllipticDivisibilitySequence-1485]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1485
[EllipticDivisibilitySequence-1492]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1492
-/

public section

open MvPolynomial NormEDSParam

open scoped nonZeroDivisors

namespace IsEllipticNet

variable {R : Type*} [CommRing R] {b c d : R}

/-- The numerator of the invariant of {lean}`normEDS b c d` at $`s = 1`, $`n = 2`: it is
$`(d + b^4) \cdot b`.

Not a simp lemma; neither is its denominator counterpart, and the module's implementation notes
say why. -/
theorem invarNum_normEDS_one_two (b c d : R) :
    invarNum (_root_.normEDS b c d) 1 2 = (d + b ^ 4) * b := by
  simp only [invarNum_def, mul_one, Int.reduceAdd, normEDS_four, Int.reduceSub, normEDS_one,
    one_pow, normEDS_three, sub_self, normEDS_zero, mul_zero, add_zero, normEDS_two]
  ring

/-- The denominator of the invariant of {lean}`normEDS b c d` at $`s = 1`, $`n = 2`: it is
$`c \cdot b`. -/
theorem invarDenom_normEDS_one_two (b c d : R) : invarDenom (_root_.normEDS b c d) 1 2 = c * b := by
  simp

/-- {forward}`invarNum_normEDS_one_mul_eq_invarDenom_mul` under a nonzerodivisor hypothesis on
{lean}`b`, which the unconditional form discharges by specialising from the universal parameters. -/
private theorem invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem (hb : b ∈ R⁰) (m : ℤ) :
    invarNum (_root_.normEDS b c d) 1 m * c =
      invarDenom (_root_.normEDS b c d) 1 m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb]
  have h := invarNum_mul_invarDenom (IsEllipticNet.normEDS b c d) 1 m 2
  rw [invarNum_normEDS_one_two, invarDenom_normEDS_one_two] at h
  linear_combination h

/-- *The cross-multiplied invariant identity at $`s = 1`*, for every {lean}`m` and with no
hypothesis on {lean}`b`, {lean}`c`, {lean}`d`.

It is an identity between products, not a statement that a quotient is constant: over a general
{name}`CommRing` a denominator may vanish or be a zero divisor, and if {lean}`c` and $`d + b^4` both
vanish the equation holds vacuously.
{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic` makes the same
distinction where {name}`invarNum_mul_invarDenom` is proved. -/
theorem invarNum_normEDS_one_mul_eq_invarDenom_mul (b c d : R) (m : ℤ) :
    invarNum (_root_.normEDS b c d) 1 m * c =
      invarDenom (_root_.normEDS b c d) 1 m * (d + b ^ 4) := by
  have huniv := invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem
    (b := (X B : MvPolynomial NormEDSParam ℤ)) (c := X C) (d := X D)
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ) B)) m
  have key := congr(aeval (NormEDSParam.rec b c d) $huniv)
  -- `universalNormEDS`'s body is unexposed here, so the rewrite under `invarNum` needs the named
  -- equation; `universalNormEDS_def` is stated at the level of functions for exactly that reason.
  rw [normEDS_eq_aeval (b := b) (c := c) (d := d), ← Function.comp_def, ← map_invarNum,
    ← map_invarDenom, universalNormEDS_def]
  simpa only [map_mul, map_add, map_pow, aeval_X] using key

end IsEllipticNet
