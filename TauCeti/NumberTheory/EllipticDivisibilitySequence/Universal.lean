/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Mathlib.RingTheory.MvPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal normalised elliptic divisibility sequence

A normalised EDS over a commutative ring $`R` is determined by three parameters $`b, c, d : R`.
Taking those parameters to be three indeterminates gives the *universal* {name}`normEDS` family

{forward_lean (ns := NormEDSParam)}`universalNormEDS : ℤ → MvPolynomial NormEDSParam ℤ`,

of which every sequence *of the form* $`\operatorname{normEDS}(b, c, d)` is a specialization: it is
{forward (full := NormEDSParam.universalNormEDS)}`universalNormEDS` followed by the evaluation
sending the indeterminates to $`b, c, d`
({forward (full := NormEDSParam.normEDS_eq_aeval)}`normEDS_eq_aeval`), and likewise for
{name}`preNormEDS` and for the two complement sequences
({forward (full := NormEDSParam.preNormEDS_eq_aeval)}`preNormEDS_eq_aeval`,
{forward (full := NormEDSParam.complEDS₂_eq_aeval)}`complEDS₂_eq_aeval`,
{forward (full := NormEDSParam.complEDS_eq_aeval)}`complEDS_eq_aeval`).

Mathlib also proves {name}`IsEllipticDvdSequence.normEDS` and classifies elliptic divisibility
sequences with a nonzerodivisor second term as scalar multiples of {name}`normEDS`, via
{name}`IsEllipticDvdSequence.eq_smul_normEDS`. The specialization identities here concern the
constructed function {name}`normEDS` itself.

The point is that an identity between the terms of a sequence of the form
$`\operatorname{normEDS}(b, c, d)` need only be proved once, over
{lean}`MvPolynomial NormEDSParam ℤ`, and then specialises to every ring and every choice of
parameters. Working universally also buys an integral domain to work in, which the parameters' ring
need not be.

## Main definitions

* {forward}`NormEDSParam`: a three-element index type for the parameters $`b`, $`c`, $`d` of
  {name}`normEDS`.
* {forward (full := NormEDSParam.universalNormEDS)}`universalNormEDS`: {name}`normEDS` over
  $`\mathbb{Z}[B, C, D]`, at the three indeterminates.

## Main results

* {forward (full := NormEDSParam.normEDS_eq_aeval)}`normEDS_eq_aeval`: every sequence of the form
  $`\operatorname{normEDS}(b, c, d)` is
  {forward (full := NormEDSParam.universalNormEDS)}`universalNormEDS` specialised along
  {forward}`NormEDSParam.rec` applied to $`b`, $`c`, $`d`.
* {forward (full := NormEDSParam.universalNormEDS_eq_zero_iff)}`universalNormEDS_eq_zero_iff`: the
  universal sequence vanishes exactly at $`0`.
* {forward (full := NormEDSParam.preNormEDS_eq_aeval)}`preNormEDS_eq_aeval`,
  {forward (full := NormEDSParam.complEDS₂_eq_aeval)}`complEDS₂_eq_aeval`,
  {forward (full := NormEDSParam.complEDS_eq_aeval)}`complEDS_eq_aeval`: the same for the three
  companion sequences, each specialising *its own* construction over $`\mathbb{Z}[B, C, D]` —
  {name}`preNormEDS`, {name}`complEDS₂` and {name}`complEDS` at the three indeterminates — not
  {forward (full := NormEDSParam.universalNormEDS)}`universalNormEDS`, which is only the
  {name}`normEDS` one.

## Implementation notes

The constructors of {forward}`NormEDSParam` are uppercase because they name indeterminates rather
than elements, matching
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Universal")}`WeierstrassCurve.Coeff` in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Universal`, which plays the same role for
the universal Weierstrass curve.

Only {name}`normEDS` gets a named universal object. The three companion sequences are stated against
$`\operatorname{preNormEDS}(X(B), X(C), X(D))` and its analogues written out, since naming each one
would add three definitions whose only use is to be unfolded — the sequences are already determined
by the parameters, and it is the specialization statement that consumers need, not a new name for
its left-hand side. Those three carry an explicit
{lean}`MvPolynomial.X (R := ℤ) (σ := NormEDSParam)`: with the coefficient ring appearing only under
{name}`MvPolynomial.aeval`, elaboration has nothing to pin it to and reports a stuck
{name}`CommSemiring` instance otherwise.

## Provenance

Ported from D. K. Angdinata's
[LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main branch at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declarations [Param][Param-1180],
{forward (full := NormEDSParam.universalNormEDS)}`universalNormEDS`,
{forward (full := NormEDSParam.normEDS_eq_aeval)}`normEDS_eq_aeval`,
[compl₂EDS_eq_aeval][compl₂EDS_eq_aeval-1193] and
{forward (full := NormEDSParam.complEDS_eq_aeval)}`complEDS_eq_aeval`. *[Param][Param-1180] is
spelt {forward}`NormEDSParam` here* — a root-level [Param][Param-1180] says nothing about elliptic
divisibility sequences and makes its namespace equally generic; that rename is an adaptation made in
this repository, not upstream's name. That file's header names David Kurniadi Angdinata as author;
following this repository's convention for adapted material the upstream authorship is credited here
rather than in the copyright header. J. Xu is acknowledged for the surrounding LutzNagell
development — he authors {module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal` and
co-authors [DivisionPolynomialOmega.lean][DivisionPolynomialOmega] at the same revision — as context
for this port, not as an author of the declarations above.

The same declarations sit in *Mathlib PR #13057* (open, last updated 2024-07-31), the upstreaming of
that AINTLIB file, so they are portable under this project's rule and deduplicate when it lands.
[compl₂EDS][compl₂EDS-1033] is spelt {name}`complEDS₂` here, following Mathlib's subsequent
rename of the elliptic-net API ([addMulSub][addMulSub-94] to {name}`IsEllipticNet.atom`,
[net][net-115] to {name}`IsEllipticNet.rel`, [rel₄][rel₄-103] to {name}`IsEllipticNet.atomRel`,
[IsEllSequence][IsEllSequence-374] to {name}`IsEllipticSequence` and [compl₂EDS][compl₂EDS-1033] to
{name}`complEDS₂`), which #13057 predates.

{forward (full := NormEDSParam.preNormEDS_eq_aeval)}`preNormEDS_eq_aeval` is new: the source states
the principle for {name}`normEDS` and the two complements but not for {name}`preNormEDS`, although
Mathlib's {name}`map_preNormEDS` makes it the same one-line proof and consumers reaching for the
pre-normalised sequence would otherwise have to redo it.

{forward (full := NormEDSParam.universalNormEDS_eq_zero_iff)}`universalNormEDS_eq_zero_iff` adapts
the same AINTLIB file's nonvanishing declaration at [dev/modular-curves @
9fec8eba7652][AINTLIB-9fec8eb], stated here as an iff since {name}`normEDS_zero` gives the converse.
It specialises the universal parameters using Mathlib's {name}`normEDS_two_three_two`.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[Param-1180]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1180
[compl₂EDS_eq_aeval-1193]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1193
[compl₂EDS-1033]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L1033
[addMulSub-94]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L94
[net-115]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L115
[rel₄-103]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L103
[IsEllSequence-374]: https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/NumberTheory/EllipticDivisibilitySequence.lean#L374
-/

public section

open MvPolynomial

/-- A three-element index type for the parameters $`b`, $`c`, $`d` of a normalised elliptic
divisibility sequence. It indexes the variables of
$`\operatorname{MvPolynomial}(\operatorname{NormEDSParam}, \mathbb{Z}) = \mathbb{Z}[B, C, D]`, the
ring the universal normalised EDS is defined over; the constructors are uppercase as names of
indeterminates. -/
inductive NormEDSParam : Type | B : NormEDSParam | C : NormEDSParam | D : NormEDSParam

namespace NormEDSParam

variable {R : Type*} [CommRing R] (b c d : R)

/-- *The universal {name}`normEDS`*: {name}`normEDS` over $`\mathbb{Z}[B, C, D]`, at the three
indeterminates. Every sequence of the form $`\operatorname{normEDS}(b, c, d)` is one of its
specializations ({forward}`normEDS_eq_aeval`), so an identity between such terms can be proved here
once and read off for every ring and every choice of parameters. -/
noncomputable def universalNormEDS : ℤ → MvPolynomial NormEDSParam ℤ := normEDS (X B) (X C) (X D)

/-- The defining equation of {name}`universalNormEDS`: {name}`normEDS` at the three indeterminates.
It is the stable name for that expansion, so downstream proofs rewrite with a lemma rather than
unfolding a definition; it does not hide the representation, and its right-hand side is that
representation.

It is stated at the level of functions, not pointwise. Downstream modules cannot see the body, so a
rewrite under a function-valued argument —
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic")}`IsEllipticNet.invarNum`,
{name}`IsEllipticNet` — needs this form; the
pointwise one is {forward_lean}`congrFun universalNormEDS_def n`, and {attr}`@[simp]` rewrites the
head constant, so applied occurrences reach the same normal form either way. -/
@[simp]
theorem universalNormEDS_def :
    (universalNormEDS : ℤ → MvPolynomial NormEDSParam ℤ)
      = normEDS (X NormEDSParam.B) (X NormEDSParam.C) (X NormEDSParam.D) := (rfl)

/-- *Every sequence of the form {lean}`normEDS b c d` is a specialization of the universal one.* -/
theorem normEDS_eq_aeval :
    normEDS b c d = fun n ↦ aeval (NormEDSParam.rec b c d) (universalNormEDS n) := by
  simp_rw [universalNormEDS, map_normEDS, aeval_X]

/-- The pre-normalised sequence of a normalised EDS is likewise a specialization. -/
theorem preNormEDS_eq_aeval :
    preNormEDS b c d =
      fun n ↦ aeval (NormEDSParam.rec b c d) (preNormEDS (X (R := ℤ) B) (X C) (X D) n) := by
  simp_rw [map_preNormEDS, aeval_X]

/-- The second complement sequence of a normalised EDS is likewise a specialization. -/
theorem complEDS₂_eq_aeval :
    complEDS₂ b c d =
      fun n ↦ aeval (NormEDSParam.rec b c d) (complEDS₂ (X (R := ℤ) B) (X C) (X D) n) := by
  simp_rw [map_complEDS₂, aeval_X]

/-- The complement sequence of a normalised EDS is likewise a specialization, in both arguments. -/
theorem complEDS_eq_aeval :
    complEDS b c d =
      fun k n ↦ aeval (NormEDSParam.rec b c d) (complEDS (X (R := ℤ) B) (X C) (X D) k n) := by
  simp_rw [map_complEDS, aeval_X]

/-- *The universal normalised EDS vanishes exactly at $`0`.* Specialising the three
indeterminates at $`(2, 3, 2)` sends {lean}`universalNormEDS n` to {lean}`n` itself, by
{name}`normEDS_two_three_two`, so a vanishing value forces a vanishing index; conversely
{name}`normEDS_zero`. -/
theorem universalNormEDS_eq_zero_iff {n : ℤ} : universalNormEDS n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ by simp [hn]⟩
  apply_fun aeval (NormEDSParam.rec (2 : ℤ) 3 2) at h
  simpa using h

end NormEDSParam
