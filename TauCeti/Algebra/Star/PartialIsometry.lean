/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Projection
public import Mathlib.Algebra.Star.PartialIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial isometries in a star semigroup

Mathlib's {name}`IsStarPartialIsometry` $`u` says that
$`u \cdot \operatorname{star}(u) \cdot u = u`. For a bounded operator on a Hilbert space this is the
usual notion: $`\operatorname{star}(u) \cdot u` is then the orthogonal projection onto the initial
space of $`u`, and $`u` is isometric there and zero on its orthogonal complement. Mathlib proves
that the adjoint of a partial isometry is one, that its initial and final projections are star
projections, and the converse in a ring with a proper star. This file adds the order and corner
theory of partial isometries in a star-ordered ring. The Hilbert-space characterizations are in
{module -checked}`TauCeti.Analysis.InnerProductSpace.PartialIsometry`.

## Main statements

* {forward}`IsStarPartialIsometry.of_star_mul_self_eq`: in a ring with a proper star, $`u` is a
  partial isometry once $`\operatorname{star}(u) \cdot u` equals a star projection.
* {forward}`IsStarPartialIsometry.mul_eq_self_of_mul_star_self_le`: a partial isometry $`u` is fixed
  by left multiplication by any star projection $`p \ge u \cdot \operatorname{star}(u)`;
  {forward (full := IsStarPartialIsometry.mul_eq_self_of_star_mul_self_le)}`mul_eq_self_of_star_mul_self_le`
  is the version for right multiplication and $`\operatorname{star}(u) \cdot u`. Conversely,
  {forward}`IsStarPartialIsometry.mul_star_self_le_of_mul_eq_self` and
  {forward}`IsStarPartialIsometry.star_mul_self_le_of_mul_eq_self` bound the final and initial
  projections by any star projection fixing $`u`.
* {forward}`IsStarPartialIsometry.star_mul_self_mul_star_mul_self_of_mul_eq`: if a partial isometry
  $`w` extends a partial isometry $`v`, $`w \cdot (\operatorname{star}(v) \cdot v) = v`, then the
  initial projection of $`v` lies under that of $`w`.
* {forward}`IsStarPartialIsometry.mul_mul_eq_self_of_le`: a partial isometry whose initial and final
  projections lie below a star projection $`q` lies in the corner $`q R q`.
* {forward}`IsStarPartialIsometry.star_mul_mul_eq`: if the final projection of a partial isometry
  $`u` lies below a star projection $`q`, then
  $`\operatorname{star}(u) \cdot q \cdot u = \operatorname{star}(u) \cdot u`.
* {forward}`IsStarPartialIsometry.star_mul_eq_zero_iff`: two partial isometries $`v`, $`w` have
  orthogonal final projections exactly when {forward_lean}`star v * w = 0`.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), the treatment of
  partial isometries and the polar decomposition.
-/

public section

variable {R : Type*}

namespace IsStarPartialIsometry

section Semigroup

variable [Semigroup R] [StarMul R] {u : R}

/-- The defining equation of a partial isometry, reassociated: {lean}`u * (star u * u) = u`. -/
theorem mul_star_mul_self_assoc (hu : IsStarPartialIsometry u) : u * (star u * u) = u := by
  rw [← mul_assoc, hu.mul_star_mul_self]

/-- If {lean}`p` fixes the final projection of a partial isometry {lean}`u` from the left, then it
fixes {lean}`u`: {lean}`p * (u * star u) = u * star u` implies $`p \cdot u = u`. -/
theorem mul_eq_self_of_mul_mul_star_self_eq (hu : IsStarPartialIsometry u) {p : R}
    (hp : p * (u * star u) = u * star u) : p * u = u := by
  rw [← hu.mul_star_mul_self, ← mul_assoc, hp]

/-- If {lean}`p` fixes the initial projection of a partial isometry {lean}`u` from the right, then
it fixes {lean}`u`: {lean}`star u * u * p = star u * u` implies $`u \cdot p = u`. -/
theorem mul_eq_self_of_star_mul_self_mul_eq (hu : IsStarPartialIsometry u) {p : R}
    (hp : star u * u * p = star u * u) : u * p = u := by
  rw [← hu.mul_star_mul_self_assoc, mul_assoc, hp]

end Semigroup

/-- Two partial isometries {lean}`v`, {lean}`w` have orthogonal final projections,
{lean}`(v * star v) * (w * star w) = 0`, if and only if {lean}`star v * w = 0`. -/
theorem star_mul_eq_zero_iff [SemigroupWithZero R] [StarMul R] {v w : R}
    (hv : IsStarPartialIsometry v) (hw : IsStarPartialIsometry w) :
    star v * w = 0 ↔ v * star v * (w * star w) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc v * star v * (w * star w) = v * (star v * w) * star w := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · calc star v * w = star v * v * star v * (w * star w * w) := by
          rw [hv.star_mul_mul_star_self, hw.mul_star_mul_self]
      _ = star v * (v * star v * (w * star w)) * w := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-- In a ring with a proper star, if {lean}`star u * u = p` for a star projection {lean}`p`, then
{lean}`u` is a partial isometry. -/
theorem of_star_mul_self_eq [NonUnitalRing R] [StarRing R] [IsProperStar R]
    {u p : R} (hp : IsStarProjection p) (h : star u * u = p) : IsStarPartialIsometry u :=
  isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (h ▸ hp)

/-- In a star-ordered ring with a proper star, a partial isometry {lean}`u` is fixed by left
multiplication by any star projection {lean}`p` above its final projection: {lean}`u * star u ≤ p`
implies $`p \cdot u = u`. -/
theorem mul_eq_self_of_mul_star_self_le [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : u * star u ≤ p) : p * u = u :=
  hu.mul_eq_self_of_mul_mul_star_self_eq
    ((hu.isStarProjection_mul_star_self.le_iff_mul_eq_right hp).mp h)

/-- In a star-ordered ring with a proper star, a partial isometry {lean}`u` is fixed by right
multiplication by any star projection {lean}`p` above its initial projection: {lean}`star u * u ≤ p`
implies $`u \cdot p = u`. -/
theorem mul_eq_self_of_star_mul_self_le [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : star u * u ≤ p) : u * p = u :=
  hu.mul_eq_self_of_star_mul_self_mul_eq
    ((hu.isStarProjection_star_mul_self.le_iff_mul_eq_left hp).mp h)

/-- In a star-ordered ring with a proper star, a star projection {lean}`p` fixing a partial isometry
{lean}`u` on the left lies above its final projection: $`p \cdot u = u` implies
{lean}`u * star u ≤ p`. -/
theorem mul_star_self_le_of_mul_eq_self [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : p * u = u) : u * star u ≤ p :=
  (hu.isStarProjection_mul_star_self.le_iff_mul_eq_right hp).mpr (by rw [← mul_assoc, h])

/-- In a star-ordered ring with a proper star, a star projection {lean}`p` fixing a partial isometry
{lean}`u` on the right lies above its initial projection: $`u \cdot p = u` implies
{lean}`star u * u ≤ p`. -/
theorem star_mul_self_le_of_mul_eq_self [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : u * p = u) : star u * u ≤ p :=
  (hu.isStarProjection_star_mul_self.le_iff_mul_eq_left hp).mpr (by rw [mul_assoc, h])

/-- In a ring with a proper star, if a partial isometry {lean}`w` extends a partial isometry
{lean}`v`, that is {lean}`w * (star v * v) = v`, then the initial projection of {lean}`v` lies under
that of {lean}`w`: {lean}`star w * w * (star v * v) = star v * v`. -/
theorem star_mul_self_mul_star_mul_self_of_mul_eq [NonUnitalRing R] [StarRing R]
    [IsProperStar R] {v w : R} (hv : IsStarPartialIsometry v) (hw : IsStarPartialIsometry w)
    (h : w * (star v * v) = v) : star w * w * (star v * v) = star v * v := by
  have hP := hv.isStarProjection_star_mul_self
  have hQ := hw.isStarProjection_star_mul_self
  set P := star v * v
  set Q := star w * w with hQ_def
  have h1 : P * Q * P = P := by
    calc P * Q * P = star (w * P) * (w * P) := by
          rw [star_mul, hP.isSelfAdjoint.star_eq]; simp only [hQ_def, mul_assoc]
      _ = P := by rw [h]
  -- With `y = P - Q * P`, `star y * y = P - P * Q * P = 0`.
  have hy : star (P - Q * P) * (P - Q * P) = 0 := by
    rw [star_sub, star_mul Q P, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
    calc (P - P * Q) * (P - Q * P) = P * P - P * Q * P - P * Q * P + P * (Q * Q) * P := by
          noncomm_ring
      _ = 0 := by rw [hQ.isIdempotentElem.eq, h1, hP.isIdempotentElem.eq]; abel
  rw [star_mul_self_eq_zero, sub_eq_zero] at hy
  exact hy.symm

/-- In a star-ordered ring with a proper star, a partial isometry {lean}`u` whose initial and final
projections lie below a star projection {lean}`q` lies in the corner $`q R q`:
$`q \cdot u \cdot q = u`. -/
theorem mul_mul_eq_self_of_le [NonUnitalRing R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [IsProperStar R] {u q : R} (hu : IsStarPartialIsometry u)
    (hq : IsStarProjection q) (h₁ : star u * u ≤ q) (h₂ : u * star u ≤ q) : q * u * q = u := by
  rw [hu.mul_eq_self_of_mul_star_self_le hq h₂, hu.mul_eq_self_of_star_mul_self_le hq h₁]

/-- In a star-ordered ring with a proper star, compressing a star projection {lean}`q` above the
final projection of a partial isometry {lean}`u` gives its initial projection:
{lean}`u * star u ≤ q` implies {lean}`star u * q * u = star u * u`. -/
theorem star_mul_mul_eq [NonUnitalRing R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [IsProperStar R] {u q : R} (hu : IsStarPartialIsometry u)
    (hq : IsStarProjection q) (h : u * star u ≤ q) : star u * q * u = star u * u := by
  rw [mul_assoc, hu.mul_eq_self_of_mul_star_self_le hq h]

end IsStarPartialIsometry
