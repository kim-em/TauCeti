/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EllipticDivisibilitySequence.ComplAux
public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Complement
public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.NormEDS
public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Six
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced invariant of a normalised EDS

For a normalised EDS $`\operatorname{normEDS}(b, c, d)`, the invariant of {name}`IsEllipticNet` at
$`s = 1` carries a factor that is constant in the index: {name}`IsEllipticNet.invarNum` is divisible
by $`b = W(2)`. This file names the quotient {forward}`reducedInvarNum` and *proves* that
cancellation.

The reduced numerator is a sum rather than a quotient: {forward}`reducedInvarNum` is defined
outright as

$`\operatorname{reducedInvarNum}(b, c, d, m) = \operatorname{complEDS₂}(b, c, d, m) + \operatorname{normEDS}(b, c, d, m)^3 \cdot b + 2 \cdot \operatorname{complEDS₂Aux}(b, c, d, m)`,

and
{forward (full := IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul)}`invarNum_normEDS_one_eq_reducedInvarNum_mul`
is what identifies it as the cancellation, {name (full := IsEllipticNet.invarNum)}`invarNum` being
{forward}`reducedInvarNum` times $`b`. Read the other way,
{forward}`complEDS₂_eq_reducedInvarNum_sub` expresses the second complement through the invariant —
the step by which the elliptic-net identities reach the division polynomials in the Lutz–Nagell
development.

## Main definitions

* {forward}`reducedInvarNum`: the invariant numerator of a normalised EDS with one factor of $`b`
  cancelled.
* {forward}`reducedInvarDenom`: the invariant denominator with the factor $`b \cdot c` cancelled — a
  six-way split on {forward_lean}`m % 6`, since which of $`W(m+1)`, $`W(m)`, $`W(m-1)` gives up
  $`b = W(2)` and $`c = W(3)` depends on the residue.

## Main results

* {forward}`IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul`:
  $`\operatorname{invarNum}(\operatorname{normEDS}(b, c, d), 1, m)` is
  $`\operatorname{reducedInvarNum}(b, c, d, m) \cdot b` — the cancellation the reduced numerator is
  named for.
* {forward}`complEDS₂_eq_reducedInvarNum_sub`: the second complement read off the reduced numerator.
* {forward}`map_reducedInvarNum` and {forward}`map_reducedInvarDenom`: both are natural in the
  coefficient ring, so a specialisation or base change may be pushed through them rather than around
  the unexposed bodies.
* {forward}`IsEllipticNet.invarDenom_normEDS_one_eq_reducedInvarDenom_mul`:
  $`\operatorname{invarDenom}(\operatorname{normEDS}(b, c, d), 1, m)` is
  $`\operatorname{reducedInvarDenom}(b, c, d, m) \cdot (b \cdot c)` — the cancellation the reduced
  denominator is named for, with no hypotheses.
* {forward}`reducedInvarDenom_of_emod_six_eq_zero` and its five siblings: the per-residue
  elimination principle, one lemma per branch, so a consumer holding {forward_lean}`m % 6 = r`
  reaches its branch without discharging the preceding {tactic}`if` conditions.
* {forward}`reducedInvarDenom_zero`, {forward}`reducedInvarDenom_one`,
  {forward}`reducedInvarDenom_two`: its values at the small indices; the last is what fixes the
  normalisation.
* {forward}`reducedInvarNum_eq_reducedInvarDenom_mul`: the reduced invariant identity,
  $`\operatorname{reducedInvarNum}(b, c, d, m) = \operatorname{reducedInvarDenom}(b, c, d, m) \cdot (d + b^4)`,
  with no hypothesis on $`b`, $`c`, $`d`.

## Both cancellations, and why neither needs a hypothesis

Each reduced quantity comes with the cancellation it is named for:
{forward (full := IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul)}`invarNum_normEDS_one_eq_reducedInvarNum_mul`
for the numerator, and
{forward (full := IsEllipticNet.invarDenom_normEDS_one_eq_reducedInvarDenom_mul)}`invarDenom_normEDS_one_eq_reducedInvarDenom_mul`
for the denominator. Both hold over an arbitrary commutative ring.

The denominator side reads
$`\operatorname{invarDenom}(\operatorname{normEDS}(b, c, d), 1, m) = W(m + 1) \cdot W(m) \cdot W(m - 1)`,
and which of the three factors gives up $`b = W(2)` and $`c = W(3)` depends on $`m` modulo $`6` —
hence the six-way split. Each branch reindexes one or two complements by
{name}`normEDS_mul_complEDS_div`
({module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Complement`),
$`W(k) \cdot \operatorname{complEDS}(b, c, d, k, n / k) = W(n)`, which reindexes Mathlib's
{name}`normEDS_mul_complEDS`, stated at $`W(n \cdot k)`, and which absorbs the
{name}`Int.ediv_mul_cancel` step on the divisibility that {forward_lean}`m % 6 = r` supplies. The
residues $`0`, $`1` and $`5` go through the $`6`-complement once each and rewrite $`W(6)` as
$`(W(5) - d^2) \cdot b \cdot c` ({name}`TauCeti.normEDS_six`,
{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Six`); the residues $`2`, $`3` and $`4`
each split the work between a $`2`-complement and a $`3`-complement.

Note that $`b, c \ne 0` over a domain would *not* by itself make
$`\operatorname{normEDS}(b, c, d, 6)` a nonzerodivisor — that needs
$`\operatorname{normEDS}(b, c, d, 5) - d^2 \ne 0` as well — which is why the unconditional
{name}`normEDS_mul_complEDS` rather than a nonvanishing side condition is what makes this statement
hypothesis-free.

The numerator needs none of this because its cancellation is an identity between polynomial
expressions, proved by {tactic}`ring` from the complement recurrences rather than through a
division.

The other half of the reduced-invariant theory — redInvar\_normEDS ← invar₂\_normEDS ←
invar\_normEDS ← net\_normEDS, written in the source's names — is complete: net\_normEDS is
Mathlib's {name}`IsEllipticNet.normEDS`, invar\_normEDS is
{name (full := IsEllipticNet.invarNum_mul_invarDenom)}`invarNum_mul_invarDenom`
({module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic`), invar₂\_normEDS is
{name (full := IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul)}`invarNum_normEDS_one_mul_eq_invarDenom_mul`
({module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.NormEDS`), and
redInvar\_normEDS is {forward}`reducedInvarNum_eq_reducedInvarDenom_mul` below.

Everything below *except the final identity* is independent of all of that: no other declaration
carries an ellipticity hypothesis, and the source discharges the ellipticity variables over exactly
this block. {forward}`reducedInvarNum_eq_reducedInvarDenom_mul` is the exception — its proof
consumes the two cancellations of this file together with
{name (full := IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul)}`invarNum_normEDS_one_mul_eq_invarDenom_mul`
from the chain above.

## Provenance

Ported from D. K. Angdinata's LutzNagell/EllipticDivisibilitySequence.lean in the AINTLIB
*NagellLutz* project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), at [dev/modular-curves @
9fec8eba7652][AINTLIB-9fec8eb]. The reduced invariant identity was ported later, read at [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]:
{forward}`reducedInvarNum_eq_reducedInvarDenom_mul` adapts that file's redInvar\_normEDS
([:1514][EllipticDivisibilitySequence-1514]) and its private \_of\_mem form adapts
redInvar\_normEDS\_of\_mem\_nonZeroDivisors ([:1506][EllipticDivisibilitySequence-1506]), respelt
{lit}`reducedInvar*` like the rest of this file; both are byte-identical at the two revisions, and
the earlier pin is kept for the block below so each declaration cites the revision it was read at.
Declarations invarNum\_normEDS, redInvarNum, compl₂EDS\_eq\_redInvarNum\_sub,
invarNum\_eq\_redInvarNum\_mul and map\_redInvarNum for the numerator, and redInvarDenom,
redInvarDenom\_zero, redInvarDenom\_one, redInvarDenom\_two, map\_redInvarDenom and
invarDenom\_eq\_redInvarDenom\_mul for the denominator — the source's own names, which this file
respells with _reduced_ written out.

Those names also occur in AINTLIB's *HasseWeil* project, pinned separately at [dev/hasse-weil @
513e83879e2f][AINTLIB-513e838], so the credit above picks between two candidates rather than
recording the only match a search returns. Two details fix it on NagellLutz. That project spells the
cancellation invarDenom\_eq\_redInvarDenom\_mul, where HasseWeil spells it
invarDenom\_normEDS\_eq\_redInvarDenom\_mul; and its map\_redInvarDenom is oriented
$`f(\operatorname{redInvarDenom}(\dots)) = \operatorname{redInvarDenom}(f(b), \dots)`, where
HasseWeil states the converse. This file carries the NagellLutz spelling and the NagellLutz
orientation in both places.

Six declarations here are *not* from that file: the branch lemmas
{forward}`reducedInvarDenom_of_emod_six_eq_zero`, {forward}`reducedInvarDenom_of_emod_six_eq_one`,
{forward}`reducedInvarDenom_of_emod_six_eq_five`, {forward}`reducedInvarDenom_of_emod_six_eq_two`,
{forward}`reducedInvarDenom_of_emod_six_eq_four` and
{forward}`reducedInvarDenom_of_emod_six_eq_three` have no counterpart in the source, which
eliminates the split inline. The cancellation proof below reaches each branch through the
divisor-form identity {name}`normEDS_mul_complEDS_div`
({module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Complement`) directly.

The source's invarDenom\_eq\_redInvarDenom\_mul, which identifies the denominator formula as the
cancelled quotient, is ported here as
{forward}`IsEllipticNet.invarDenom_normEDS_one_eq_reducedInvarDenom_mul`. Both links the source's
proof uses are available: {name}`normEDS_mul_complEDS_div` is ported into
{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Complement`, derived there from Mathlib's
unconditional {name}`normEDS_mul_complEDS` together with {name}`Int.ediv_mul_cancel` rather than
proved afresh, and normEDS\_six\_eq\_mul is {name}`TauCeti.normEDS_six`
({module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Six`).

That file's header names David Kurniadi Angdinata as its author; following this repository's
convention for adapted material the upstream authorship is credited here rather than in the
copyright header.
J. Xu is acknowledged for the surrounding LutzNagell development — he authors
{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal` and co-authors
DivisionPolynomialOmega.lean at the same revision — as context for this port, not as an author of
the declarations above.

The *numerator* declarations sit in *Mathlib PR #13057*, the upstreaming of that AINTLIB file, so
they are portable under this project's rule and deduplicate if and when it lands. That PR does not
carry the denominator side, so nothing added here for the denominator is covered by it — the
deduplication claim scopes to the numerator alone. They are spelt with Mathlib's later names
(compl₂EDS renamed {name}`complEDS₂`, IsEllSequence renamed {name}`IsEllipticSequence`), which
#13057 predates, and follow {module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.ComplAux` in
keeping the {name}`normEDS`-family declarations in the *root* namespace where Mathlib keeps
{name}`normEDS`, {name}`complEDS` and {name}`complEDS₂`. Placement follows each left-hand side, so
{forward}`reducedInvarNum`, {forward}`reducedInvarNum_def`,
{forward}`complEDS₂_eq_reducedInvarNum_sub` and {forward}`map_reducedInvarNum` all sit at root, and
only
{forward (full := IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul)}`invarNum_normEDS_one_eq_reducedInvarNum_mul`,
whose left-hand side is an {name}`IsEllipticNet` term, sits in that namespace.

One adaptation is forced rather than chosen: the source proves invarNum\_normEDS by
{tactic}`simp [invarNum]`, unfolding the definition. That does not port, because
{module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic` exports
{name (full := IsEllipticNet.invarNum)}`invarNum`'s body unexposed — from an importing module
{tactic}`simp [invarNum]` is rejected outright — so the proof goes through the {attr}`@[simp]`
equation lemma {name}`IsEllipticNet.invarNum_def` instead.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[EllipticDivisibilitySequence-1514]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1514
[EllipticDivisibilitySequence-1506]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1506
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
-/

public section

variable {R S : Type*} [CommRing R] [CommRing S] (b c d : R) (m : ℤ)

/-- The invariant numerator of a normalised EDS with one factor of {lean}`b` cancelled. Stated as
the sum it reduces to rather than as a quotient;
{forward}`IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul` is what identifies it as the
cancellation. -/
def reducedInvarNum : R :=
  complEDS₂ b c d m + normEDS b c d m ^ 3 * b + 2 * complEDS₂Aux b c d m

/-- The defining formula for {name}`reducedInvarNum`. The definition body is not exposed, so this
equation lemma is how a consumer computes with it. It is deliberately *not* {attr}`@[simp]`, for the
reason {name}`complEDS₂Aux_def` is not: tagging it would have {tactic}`simp` unfold
{name}`reducedInvarNum` everywhere and defeat the point of naming the term. -/
theorem reducedInvarNum_def : reducedInvarNum b c d m =
    complEDS₂ b c d m + normEDS b c d m ^ 3 * b + 2 * complEDS₂Aux b c d m := (rfl)

/-- The reduced invariant denominator, the counterpart of {name}`reducedInvarNum`.

{forward}`IsEllipticNet.invarDenom_normEDS_one_eq_reducedInvarDenom_mul` is what identifies this
with $`\operatorname{invarDenom}(\operatorname{normEDS}(b, c, d), 1, m)` divided by $`b \cdot c`,
unconditionally over any commutative ring. The paragraph below motivates the shape of the split.

$`\operatorname{invarDenom}(\operatorname{normEDS}(b, c, d), 1, m)` is
$`W(m + 1) \cdot W(m) \cdot W(m - 1)`, and the divisibility $`W(k) \mid W(n \cdot k)` witnessed by
Mathlib's {name}`complEDS` lets $`b = W(2)` and $`c = W(3)` be taken out of that product. Which
factors give them up — and whether one factor supplies both or two factors supply one each — depends
on {lean}`m` modulo $`6`, so the definition is a six-way split on {lean}`m % 6` rather than a single
formula. At residues $`0`, $`1` and $`5` a single factor supplies both: the residue-$`0` case has
$`6 \mid m`, so the middle factor $`W(m)` gives up $`b \cdot c` at once through
{lean}`complEDS b c d 6 (m / 6)`, and the outer two survive whole. At residues $`2`, $`3` and $`4`
the work is split between two factors, one giving up {lean}`b` through a $`2`-complement and another
giving up {lean}`c` through a $`3`-complement.

The factor {lean}`normEDS b c d 5 - d ^ 2` appearing in the residues $`0`, $`1` and $`5` is
{lean}`normEDS b c d 6` with $`b \cdot c` removed: {name}`TauCeti.normEDS_six` reads
$`W(6) = (W(5) - d^2) \cdot b \cdot c`, so a residue that takes $`b \cdot c` out through the single
$`6`-complement is left carrying the remaining factor. It is not claimed to be a unit: over an
arbitrary commutative ring nothing here proves it invertible. -/
def reducedInvarDenom : R :=
  let C := complEDS b c d
  let W := normEDS b c d
  let r₆ := W 5 - d ^ 2
  if m % 6 = 0 then r₆ * C 6 (m / 6) * W (m + 1) * W (m - 1)
  else if m % 6 = 1 then r₆ * C 6 ((m - 1) / 6) * W (m + 1) * W m
  else if m % 6 = 5 then r₆ * C 6 ((m + 1) / 6) * W m * W (m - 1)
  else if m % 6 = 2 then C 3 ((m + 1) / 3) * C 2 (m / 2) * W (m - 1)
  else if m % 6 = 4 then C 3 ((m - 1) / 3) * C 2 (m / 2) * W (m + 1)
  else C 3 (m / 3) * C 2 ((m - 1) / 2) * W (m + 1)

/-- The defining formula for {name}`reducedInvarDenom`. The definition body is not exposed, so this
equation lemma is how a consumer computes with it.

Not {attr}`@[simp]`, but *not* for {name}`reducedInvarNum_def`'s reason. There the point is that
{tactic}`simp` should never unfold the term at all. Here it should: the whole content of
{name}`reducedInvarDenom` is the residue split, so the six lemmas below,
{forward}`reducedInvarDenom_of_emod_six_eq_zero`, {forward}`reducedInvarDenom_of_emod_six_eq_one`,
{forward}`reducedInvarDenom_of_emod_six_eq_five`, {forward}`reducedInvarDenom_of_emod_six_eq_two`,
{forward}`reducedInvarDenom_of_emod_six_eq_four` and
{forward}`reducedInvarDenom_of_emod_six_eq_three`, _are_ {attr}`@[simp]` and do unfold it — each
into a single product, once the residue is known.

What is wrong is unfolding it into the six-way {tactic}`if` chain, which is what tagging this lemma
would do: every goal mentioning {name}`reducedInvarDenom` would acquire five undischarged
conditions, and the branch lemmas would then have nothing left to fire on. So the simp normal form
of {lean}`reducedInvarDenom b c d m` is "the selected branch, when {lean}`m % 6` is known, and the
folded term otherwise" — which is exactly this lemma off simp and those six on. -/
theorem reducedInvarDenom_def : reducedInvarDenom b c d m =
    if m % 6 = 0 then
      (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 (m / 6) *
        normEDS b c d (m + 1) * normEDS b c d (m - 1)
    else if m % 6 = 1 then
      (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m - 1) / 6) *
        normEDS b c d (m + 1) * normEDS b c d m
    else if m % 6 = 5 then
      (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m + 1) / 6) *
        normEDS b c d m * normEDS b c d (m - 1)
    else if m % 6 = 2 then
      complEDS b c d 3 ((m + 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m - 1)
    else if m % 6 = 4 then
      complEDS b c d 3 ((m - 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m + 1)
    else
      complEDS b c d 3 (m / 3) * complEDS b c d 2 ((m - 1) / 2) * normEDS b c d (m + 1) := (rfl)

/-- The residue-$`0` branch, selected. The six lemmas of this block, this one and
{forward}`reducedInvarDenom_of_emod_six_eq_one`, {forward}`reducedInvarDenom_of_emod_six_eq_five`,
{forward}`reducedInvarDenom_of_emod_six_eq_two`, {forward}`reducedInvarDenom_of_emod_six_eq_four`
and {forward}`reducedInvarDenom_of_emod_six_eq_three`, are the elimination principle for
{name}`reducedInvarDenom`: the whole content of the definition is the split, so a consumer that
knows {lean}`m % 6` should reach its branch directly rather than rewriting
by {name}`reducedInvarDenom_def` and discharging the preceding {tactic}`if` conditions by hand. -/
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_zero (h : m % 6 = 0) :
    reducedInvarDenom b c d m = (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 (m / 6) *
      normEDS b c d (m + 1) * normEDS b c d (m - 1) := by
  simp [reducedInvarDenom_def, h]

/-- The residue-$`1` branch, selected. -/
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_one (h : m % 6 = 1) :
    reducedInvarDenom b c d m = (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m - 1) / 6) *
      normEDS b c d (m + 1) * normEDS b c d m := by
  simp [reducedInvarDenom_def, h]

/-- The residue-$`5` branch, selected. -/
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_five (h : m % 6 = 5) :
    reducedInvarDenom b c d m = (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m + 1) / 6) *
      normEDS b c d m * normEDS b c d (m - 1) := by
  simp [reducedInvarDenom_def, h]

/-- The residue-$`2` branch, selected. -/
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_two (h : m % 6 = 2) :
    reducedInvarDenom b c d m =
      complEDS b c d 3 ((m + 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m - 1) := by
  simp [reducedInvarDenom_def, h]

/-- The residue-$`4` branch, selected. -/
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_four (h : m % 6 = 4) :
    reducedInvarDenom b c d m =
      complEDS b c d 3 ((m - 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m + 1) := by
  simp [reducedInvarDenom_def, h]

/-- The residue-$`3` branch, selected — the final {kw (of := termIfThenElse)}`else`, so no positive
condition remains. -/
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_three (h : m % 6 = 3) :
    reducedInvarDenom b c d m =
      complEDS b c d 3 (m / 3) * complEDS b c d 2 ((m - 1) / 2) * normEDS b c d (m + 1) := by
  simp [reducedInvarDenom_def, h]

/-- The formula vanishes at $`0`. The factor responsible is the _complement_, not a {name}`normEDS`:
at $`m = 0` the residue-$`0` branch is
$`(W(5) - d^2) \cdot \operatorname{complEDS}(b, c, d, 6, 0) \cdot \operatorname{normEDS}(b, c, d, 1) \cdot \operatorname{normEDS}(b, c, d, -1)`,
whose {name}`normEDS` factors are $`1` and $`-1`, and {name}`complEDS_zero` kills it. -/
-- Not `@[simp]`: with the per-residue lemmas tagged, `simp` derives this from
-- `reducedInvarDenom_of_emod_six_eq_zero`, and `simpNF` rejects the redundant annotation.
theorem reducedInvarDenom_zero : reducedInvarDenom b c d 0 = 0 := by
  simp

/-- It vanishes at $`1` as well, by the same mechanism: at $`m = 1` the residue-$`1` branch is
$`(W(5) - d^2) \cdot \operatorname{complEDS}(b, c, d, 6, (1 - 1) / 6) \cdot \operatorname{normEDS}(b, c, d, 2) \cdot \operatorname{normEDS}(b, c, d, 1)`,
and $`(1 - 1) / 6 = 0`, so {name}`complEDS_zero` applies again. No {lean}`normEDS b c d 0` occurs in
either branch. -/
@[simp]
theorem reducedInvarDenom_one : reducedInvarDenom b c d 1 = 0 := by
  simp

/-- The formula takes the value $`1` at $`2`, the residue-$`2` branch collapsing to
{lean}`complEDS b c d 3 1 * complEDS b c d 2 1 * normEDS b c d 1`. This is the value that fixes the
formula's normalisation. -/
@[simp]
theorem reducedInvarDenom_two : reducedInvarDenom b c d 2 = 1 := by
  simp

/-- *The second complement read off the reduced numerator.* This is the direction the Lutz–Nagell
development uses: it expresses {name}`complEDS₂` through the invariant of the elliptic net, rather
than through its own defining difference. -/
theorem complEDS₂_eq_reducedInvarNum_sub :
    complEDS₂ b c d m =
      reducedInvarNum b c d m - normEDS b c d m ^ 3 * b - 2 * complEDS₂Aux b c d m := by
  rw [reducedInvarNum_def]; ring

namespace IsEllipticNet

/-- *The cancellation {name}`reducedInvarDenom` is named for*: the invariant denominator of a
normalised EDS at $`s = 1` is {name}`reducedInvarDenom` times $`b \cdot c`. This is what identifies
the six-way formula as the denominator with its constant factor removed, and so what gives the
definition its meaning. Unconditional over any commutative ring.

The *priority is load-bearing*, exactly as for the numerator counterpart. {name}`invarDenom_def` is
itself {attr}`@[simp]`, and at equal priority it wins on this term: with a plain {attr}`@[simp]` the
left-hand side would expand to $`W(m + 1) \cdot W(m) \cdot W(m - 1)` and this lemma would never
fire. At {kw (of := prioHigh)}`high` it fires first, and because {name}`reducedInvarDenom_def` is
deliberately not {attr}`@[simp]` the result stays folded at
{lean}`reducedInvarDenom b c d m * (b * c)`. -/
@[simp high]
theorem invarDenom_normEDS_one_eq_reducedInvarDenom_mul :
    invarDenom (_root_.normEDS b c d) 1 m = reducedInvarDenom b c d m * (b * c) := by
  -- Split on `m % 6`. Each branch selects its `reducedInvarDenom` value, then releases `b * c`
  -- from the one index divisible by `6`, or from the pair divisible by `3` and by `2`.
  -- The index-splitting step the branches share: at an index divisible by `n`,
  -- `normEDS_mul_complEDS_div` peels off the `n`-complement and the value of `normEDS` at `n`
  -- comes out as a constant — `b * c` at `6`, `c` at `3`, `b` at `2`.
  have h6 : ∀ k : ℤ, (6 : ℤ) ∣ k →
      _root_.normEDS b c d k =
        (_root_.normEDS b c d 5 - d ^ 2) * complEDS b c d 6 (k / 6) * (b * c) :=
    fun k h ↦ by rw [← normEDS_mul_complEDS_div 6 k h, TauCeti.normEDS_six]; ring
  have h3 : ∀ k : ℤ, (3 : ℤ) ∣ k → _root_.normEDS b c d k = complEDS b c d 3 (k / 3) * c :=
    fun k h ↦ by rw [← normEDS_mul_complEDS_div 3 k h, normEDS_three]; ring
  have h2 : ∀ k : ℤ, (2 : ℤ) ∣ k → _root_.normEDS b c d k = complEDS b c d 2 (k / 2) * b :=
    fun k h ↦ by rw [← normEDS_mul_complEDS_div 2 k h, normEDS_two]; ring
  have hcase : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rw [invarDenom_def]
  rcases hcase with h | h | h | h | h | h
  · rw [reducedInvarDenom_of_emod_six_eq_zero b c d m h, h6 m (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_one b c d m h,
      h6 (m - 1) (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_two b c d m h,
      h3 (m + 1) (by omega), h2 m (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_three b c d m h,
      h3 m (by omega), h2 (m - 1) (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_four b c d m h,
      h3 (m - 1) (by omega), h2 m (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_five b c d m h,
      h6 (m + 1) (by omega)]
    ring

/-- *The cancellation {name}`reducedInvarNum` is named for*: the invariant numerator of a normalised
EDS at $`s = 1` is {name}`reducedInvarNum` times {lean}`b`. The factor of {lean}`b` is constant in
{lean}`m`, which is what makes the reduced form the one the division-polynomial identities are
stated over.

The *priority is load-bearing*, not decoration. {name}`invarNum_def` is itself {attr}`@[simp]`, and
at equal priority it wins on this term: with a plain {attr}`@[simp]` here, {tactic}`simp` still
rewrites $`\operatorname{invarNum}(\operatorname{normEDS}(b, c, d), 1, m)` to the fully expanded
formula and this lemma never fires. At {kw (of := prioHigh)}`high` it fires first, and because
{name}`reducedInvarNum_def` is deliberately _not_ {attr}`@[simp]` the result never unfolds;
{forward}`reducedInvarNum_eq_reducedInvarDenom_mul` carries it one step further, so the simp normal
form is {lean}`reducedInvarDenom b c d m * (d + b ^ 4) * b`. -/
@[simp high]
theorem invarNum_normEDS_one_eq_reducedInvarNum_mul :
    invarNum (_root_.normEDS b c d) 1 m = reducedInvarNum b c d m * b := by
  simp_rw [reducedInvarNum_def, right_distrib, complEDS₂_mul_b, mul_assoc 2 _ b,
    complEDS₂Aux_mul_b]
  simp [invarNum_def]
  ring

end IsEllipticNet

variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)

/-- The reduced numerator is natural in the coefficient ring. -/
-- Not `@[simp]`: with `reducedInvarNum_eq_reducedInvarDenom_mul` in the set, `simp` derives this
-- from `map_reducedInvarDenom`, and `simpNF` rejects the redundant annotation.
theorem map_reducedInvarNum :
    f (reducedInvarNum b c d m) = reducedInvarNum (f b) (f c) (f d) m := by
  simp [reducedInvarNum_def, map_ofNat]

/-- The reduced denominator is natural in the coefficient ring, so a specialisation or base change
may be pushed through it rather than around the unexposed body. The six-way split on {lean}`m % 6`
does not depend on the ring, so a ring map passes it unchanged. -/
@[simp]
theorem map_reducedInvarDenom :
    f (reducedInvarDenom b c d m) = reducedInvarDenom (f b) (f c) (f d) m := by
  simp [reducedInvarDenom_def, apply_ite f]

section ReducedInvariantIdentity

open MvPolynomial NormEDSParam
open scoped nonZeroDivisors

/-- {forward}`reducedInvarNum_eq_reducedInvarDenom_mul` under nonzerodivisor hypotheses on {lean}`b`
and {lean}`c`. -/
private theorem reducedInvarNum_eq_reducedInvarDenom_mul_of_mem (hb : b ∈ R⁰) (hc : c ∈ R⁰) :
    reducedInvarNum b c d m = reducedInvarDenom b c d m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, ← mul_cancel_right_mem_nonZeroDivisors hc,
    ← IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul,
    IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul,
    IsEllipticNet.invarDenom_normEDS_one_eq_reducedInvarDenom_mul]
  ring

/-- *The reduced invariant identity*: for a normalised EDS the reduced numerator is the reduced
denominator times $`d + b^4`, for every {lean}`m` and with no hypothesis on {lean}`b`, {lean}`c`,
{lean}`d` — the source's redInvar\_normEDS. {attr}`@[simp]` as the canonical elimination rule for
{name}`reducedInvarNum`: the rewrite removes the {name}`reducedInvarNum` head, chaining after
{name (full := IsEllipticNet.invarNum_normEDS_one_eq_reducedInvarNum_mul)}`invarNum_normEDS_one_eq_reducedInvarNum_mul`
rather than racing it, and {name}`reducedInvarNum_def` is deliberately outside the simp set. -/
@[simp]
theorem reducedInvarNum_eq_reducedInvarDenom_mul :
    reducedInvarNum b c d m = reducedInvarDenom b c d m * (d + b ^ 4) := by
  -- Prove it where `b` and `c` are nonzerodivisors — the universal parameters — and specialise.
  have huniv := reducedInvarNum_eq_reducedInvarDenom_mul_of_mem
    (b := (X B : MvPolynomial NormEDSParam ℤ)) (c := X C) (d := X D) (m := m)
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ) B))
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ) C))
  simpa only [map_reducedInvarNum, map_reducedInvarDenom, map_mul, map_add, map_pow, aeval_X]
    using congr(aeval (NormEDSParam.rec b c d) $huniv)

end ReducedInvariantIdentity
