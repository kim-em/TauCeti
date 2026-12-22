/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugates of star projections

Conjugating a star projection $`p` by an element $`u` such that $`\operatorname{star}(u) \cdot u`
acts as the identity on the range of $`p`, that is $`p \cdot (\operatorname{star}(u) \cdot u) = p`
(for instance an isometry, {forward_lean}`star u * u = 1`), gives the star projection
$`u \cdot p \cdot \operatorname{star}(u)` ({forward}`IsStarProjection.conjugate`); on a Hilbert
space it is the orthogonal projection onto the image under $`u` of the range of $`p`. If moreover
$`p \cdot u \cdot p = 0`, that is $`u` maps the range of $`p` into its orthogonal complement, then
$`p` and $`u \cdot p \cdot \operatorname{star}(u)` are star-orthogonal
({forward}`IsSelfAdjoint.isStarOrtho_conjugate`).

A self-adjoint involution $`J` is such an isometry, with $`\operatorname{star}(J) = J`: when the
range of $`p` is totally isotropic for the form $`(v, w) \mapsto \langle v, J w\rangle`, that is
$`p \cdot J \cdot p = 0`, the projections $`p` and $`J \cdot p \cdot J` are orthogonal.

## Main results

* {forward}`IsStarProjection.conjugate`: $`u \cdot p \cdot \operatorname{star}(u)` is a star
  projection when $`p \cdot (\operatorname{star}(u) \cdot u) = p`.
* {forward}`IsSelfAdjoint.isStarOrtho_conjugate`:
  $`p \perp_{\star} u \cdot p \cdot \operatorname{star}(u)` when $`p` is self-adjoint and
  $`p \cdot u \cdot p = 0`.
-/

public section

open scoped StarRing

variable {R : Type*}

/-- *The conjugate of a star projection {lean}`p` by {lean}`u` is a star projection when
{lean}`star u * u` acts as the identity on the range of {lean}`p`*: if {lean}`p * (star u * u) = p`,
for instance if {lean}`star u * u = 1`, then {lean}`u * p * star u` is a star projection. -/
theorem IsStarProjection.conjugate [Monoid R] [StarMul R] {p u : R} (hp : IsStarProjection p)
    (hu : p * (star u * u) = p) : IsStarProjection (u * p * star u) where
  isIdempotentElem := by
    rw [IsIdempotentElem]
    calc u * p * star u * (u * p * star u) = u * (p * (star u * u) * p) * star u := by
          simp only [mul_assoc]
      _ = u * p * star u := by rw [hu, hp.isIdempotentElem.eq]
  isSelfAdjoint := hp.isSelfAdjoint.conjugate u

/-- *A self-adjoint {lean}`p` with $`p \cdot u \cdot p = 0` is star-orthogonal to its conjugate*
{lean}`u * p * star u`. -/
theorem IsSelfAdjoint.isStarOrtho_conjugate [NonUnitalSemiring R] [StarRing R] {p u : R}
    (hp : IsSelfAdjoint p) (h : p * u * p = 0) : p ⋆⟂ u * p * star u :=
  (hp.isStarOrtho_iff_mul_eq_zero (hp.conjugate u)).2 <| by
    rw [← mul_assoc, ← mul_assoc, h, zero_mul]
