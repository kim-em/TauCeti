/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of $`\mathbb{H} \cup \partial\mathbb{H}` as complex numbers

Points of $`\mathbb{H} \cup \partial\mathbb{H}` are modelled as {forward_lean}`ℍ ⊕ OnePoint ℝ`: a
point of $`\mathbb{H}` ({name}`Sum.inl`) or an ideal point ({name}`Sum.inr`). Every such point other
than $`\infty` is a complex number of nonnegative imaginary part,
{forward_lean (ns := TauCeti.UpperHalfPlane)}`toComplex p`, and
{forward (full := TauCeti.UpperHalfPlane.toComplex)}`toComplex` is injective away from $`\infty`
({forward (full := TauCeti.UpperHalfPlane.toComplex_injOn)}`toComplex_injOn`).

## Main declarations

* {forward}`TauCeti.UpperHalfPlane.toComplex`: a point of {forward_lean}`ℍ ⊕ OnePoint ℝ` as a
  complex number, with
  {forward (full := TauCeti.UpperHalfPlane.im_toComplex_nonneg)}`im_toComplex_nonneg` and
  {forward (full := TauCeti.UpperHalfPlane.toComplex_injOn)}`toComplex_injOn`.

## Source

Walkden, _Hyperbolic geometry_ (MATH32051 lecture notes, Manchester 2019), §7.1 (the closure
$`\mathbb{H} \cup \partial\mathbb{H}` of the upper half-plane, with
$`\partial\mathbb{H} = \mathbb{R} \cup \{\infty\}`).
-/

public section

noncomputable section

open UpperHalfPlane
open scoped OnePoint

namespace TauCeti.UpperHalfPlane

/-- A point of $`\mathbb{H} \cup \partial\mathbb{H}` other than $`\infty`, as a complex number of
nonnegative imaginary part: a point of $`\mathbb{H}` is itself and a real ideal point $`x` is $`x`.
The value at $`\infty` is $`0` ({forward}`toComplex_inr_infty`), and carries no meaning. -/
def toComplex : ℍ ⊕ OnePoint ℝ → ℂ :=
  Sum.elim (↑) fun ξ ↦ ((OnePoint.elim ξ 0 id : ℝ) : ℂ)

@[simp]
theorem toComplex_inl (z : ℍ) : toComplex (.inl z) = z :=
  (rfl)

@[simp]
theorem toComplex_inr_coe (x : ℝ) : toComplex (.inr (x : OnePoint ℝ)) = x :=
  (rfl)

/-- The junk value of {name}`toComplex` at $`\infty`. -/
@[simp]
theorem toComplex_inr_infty : toComplex (.inr ∞) = 0 :=
  Complex.ofReal_zero

/-- The imaginary part of a point of $`\mathbb{H} \cup \partial\mathbb{H}` is nonnegative. -/
theorem im_toComplex_nonneg (p : ℍ ⊕ OnePoint ℝ) : 0 ≤ (toComplex p).im := by
  rcases p with z | ξ
  · exact z.im_pos.le
  · induction ξ using OnePoint.rec <;> simp

/-- Two points of $`\mathbb{H} \cup \partial\mathbb{H}` other than $`\infty` with the same complex
value are equal. -/
theorem toComplex_injOn : Set.InjOn toComplex {p | p ≠ .inr ∞} := by
  rintro (z | ξ) hp (w | η) hq h
  · exact congrArg _ (UpperHalfPlane.coe_injective h)
  · induction η using OnePoint.rec <;> simp_all [Complex.ext_iff, im_ne_zero z]
  · induction ξ using OnePoint.rec <;> simp_all [Complex.ext_iff, (im_ne_zero w).symm]
  · induction ξ using OnePoint.rec <;> induction η using OnePoint.rec <;> simp_all

end TauCeti.UpperHalfPlane
