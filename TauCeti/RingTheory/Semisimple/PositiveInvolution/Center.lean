/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.Algebra.Central.Star
public import TauCeti.RingTheory.Semisimple.PositiveInvolution

import TauCeti.NumberTheory.NumberField.ComplexConjugation.PositiveInvolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The centre of a simple algebra with a positive involution

Let $`B` be a simple $`\mathbb{Q}`-algebra, central and finite-dimensional over a number field $`K`,
with a positive involution $`x \mapsto x^*` ({name}`TauCeti.PositiveInvolution` on $`B`). The
involution restricts to a field automorphism $`\sigma` of the centre $`K` with $`\sigma^2 = id`
({name}`TauCeti.Algebra.centerInvolution` for $`K` and $`B`). It is positive for the field trace:
$`\operatorname{Trd}_{B/\mathbb{Q}}(c) = \deg_K B \cdot \operatorname{Tr}_{K/\mathbb{Q}}(c)` for
$`c \in K` ({name}`TauCeti.Algebra.semisimpleReducedTrace_algebraMap`), so
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \sigma(x)) > 0` for every nonzero $`x \in K`
({forward}`TauCeti.PositiveInvolution.trace_mul_centerInvolution_pos`). By the classification of
positive involutions of number fields, $`K` is totally real with $`\sigma = id`, or $`K` is a CM
field and $`\sigma` is its complex conjugation
({forward}`TauCeti.PositiveInvolution.center_classification`); in either case the fixed field $`K_0`
of $`\sigma` is totally real ({forward}`TauCeti.PositiveInvolution.fixedCenter_totallyReal`).

## Main results

* {forward}`TauCeti.PositiveInvolution.trace_mul_centerInvolution_pos`:
  $`\operatorname{Tr}_{K/\mathbb{Q}}(x \sigma(x)) > 0` for $`x \ne 0`.
* {forward}`TauCeti.PositiveInvolution.trace_mul_centerInvolution_nonneg`:
  $`\operatorname{Tr}_{K/\mathbb{Q}}(x \sigma(x)) \ge 0`.
* {forward}`TauCeti.PositiveInvolution.center_classification`: $`K` is totally real and
  $`\sigma = id`, or $`K` is CM and $`\sigma` is complex conjugation.
* {forward}`TauCeti.PositiveInvolution.fixedCenter_totallyReal`: the fixed field of $`\sigma` is
  totally real.

## References

* J. S. Milne, _Introduction to Shimura varieties_, Proposition 8.10 and Definition 8.11.
* R. Kottwitz, _Points on some Shimura varieties over finite fields_, §5.
-/

public section

open NumberField

namespace TauCeti.PositiveInvolution

variable {B : Type*} [Ring B] [Algebra ℚ B] (P : PositiveInvolution B)
  (K : Type*) [Field K] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B] [NumberField K]
  [IsScalarTower ℚ K B] [FiniteDimensional K B]

/-- *The induced involution is positive for the field trace*:
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \sigma(x)) > 0` for every nonzero $`x \in K`. On the centre,
$`\operatorname{Trd}_{B/\mathbb{Q}}(c) = \deg_K B \cdot \operatorname{Tr}_{K/\mathbb{Q}}(c)`. -/
theorem trace_mul_centerInvolution_pos {x : K} (hx : x ≠ 0) :
    letI := P.toStarRing
    0 < Algebra.trace ℚ K (x * Algebra.centerInvolution K B x) := by
  let := P.toStarRing
  have h := P.semisimpleReducedTrace_mul_star_pos (algebraMap K B x)
    ((map_ne_zero_iff _ (algebraMap K B).injective).mpr hx)
  rwa [← Algebra.algebraMap_centerInvolution, ← map_mul,
    Algebra.semisimpleReducedTrace_algebraMap K, nsmul_pos_iff (Algebra.deg_ne_zero K B)] at h

/-- $`\operatorname{Tr}_{K/\mathbb{Q}}(x \sigma(x)) \ge 0` for every $`x \in K`. -/
theorem trace_mul_centerInvolution_nonneg (x : K) :
    letI := P.toStarRing
    0 ≤ Algebra.trace ℚ K (x * Algebra.centerInvolution K B x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · exact (P.trace_mul_centerInvolution_pos K hx).le

/-- *The centre of a simple algebra with a positive involution is totally real or CM*: either
{lean}`K` is totally real and the involution is the identity on {lean}`K`, or {lean}`K` is a CM
field and the involution is its complex conjugation. -/
theorem center_classification :
    letI := P.toStarRing
    (IsTotallyReal K ∧ Algebra.centerInvolution K B = RingHom.id K) ∨
      ∃ _ : IsCMField K, ∀ x, Algebra.centerInvolution K B x = IsCMField.complexConj K x :=
  NumberField.isTotallyReal_and_eq_id_or_isCMField_and_eq_complexConj_of_trace_mul_nonneg
    (P.trace_mul_centerInvolution_nonneg K)

/-- *The fixed centre is totally real*: the subfield of {lean}`K` fixed by the involution is totally
real. -/
theorem fixedCenter_totallyReal :
    letI := P.toStarRing
    IsTotallyReal ((Algebra.centerInvolution K B).eqLocusField (RingHom.id K)) :=
  NumberField.isTotallyReal_eqLocusField_of_trace_mul_nonneg
    (P.trace_mul_centerInvolution_nonneg K)

end TauCeti.PositiveInvolution
