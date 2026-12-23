/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TauCeti.Analysis.Complex.NormSq
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights and separation of semicircles centred on the real axis

A point at height at least one lies outside every open unit half-disc centred on the real axis.
Two closed unit half-discs with real centres at least two apart are disjoint in the upper
half-plane.

Let $`z \in \mathbb{H}` lie on or above the semicircle of centre $`m \in \mathbb{R}` and radius
$`\rho`, that is $`\rho^2 \le |z - m|^2`. This file bounds the height $`\operatorname{Im} z` from
below when $`\operatorname{Re} z` lies between $`m` and an endpoint of an arc of that semicircle.

* If the endpoint is a point $`p \in \mathbb{H}` of the semicircle, then
  $`\operatorname{Im} p \le \operatorname{Im} z`
  ({forward}`TauCeti.UpperHalfPlane.im_le_im_of_normSq_sub_le`).
* If the endpoint is the real point $`x` where the semicircle meets $`\mathbb{R}`, the height is not
  bounded below near $`x`, but it satisfies
  $`\rho |\operatorname{Re} z - x| \le (\operatorname{Im} z)^2`. Hence it is bounded below outside a
  horodisc at $`x`: if $`\operatorname{Im} z \le K |z - x|^2`, then
  $`\min \rho (1 / (2K)) \le \operatorname{Im} z`
  ({forward}`TauCeti.UpperHalfPlane.min_le_im_of_sq_sub_eq`).

These are the estimates that make a convex polygon truncated at its ideal vertices compact.
-/

public section

open UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- A point at height at least one lies on or outside the unit semicircle about a real centre. -/
theorem one_le_normSq_sub_of_one_le_im {z : ℍ} (h : 1 ≤ z.im) (c : ℝ) :
    1 ≤ Complex.normSq ((z : ℂ) - c) := by
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im]
  nlinarith [sq_nonneg (z.re - c)]

/-- A point at height greater than one lies strictly outside the unit semicircle about a real
centre. -/
theorem one_lt_normSq_sub_of_one_lt_im {z : ℍ} (h : 1 < z.im) (c : ℝ) :
    1 < Complex.normSq ((z : ℂ) - c) := by
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im]
  nlinarith [sq_nonneg (z.re - c)]

/-- Closed unit half-discs about real centres at least two apart are disjoint in $`\mathbb{H}`. -/
theorem disjoint_setOf_normSq_sub_le_one {a b : ℝ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    Disjoint {z : ℍ | Complex.normSq ((z : ℂ) - a) ≤ 1}
      {z : ℍ | Complex.normSq ((z : ℂ) - b) ≤ 1} := by
  rw [Set.disjoint_left]
  intro z ha hb
  simp only [Set.mem_ofPred_eq, Complex.normSq_sub_ofReal, coe_re, coe_im] at ha hb
  -- The positive height prevents the two discs from touching in the upper half-plane.
  rcases h with hab | hba <;> nlinarith [z.im_pos, sq_nonneg (z.re - a + (z.re - b))]

/-- A point in the closed unit half-disc about {lean}`b` lies strictly outside the unit half-disc
about {lean}`a` when the two real centres are at least two apart. -/
theorem one_lt_normSq_sub_of_normSq_sub_le_one {a b : ℝ} {z : ℍ}
    (h : a + 2 ≤ b ∨ b + 2 ≤ a) (hb : Complex.normSq ((z : ℂ) - b) ≤ 1) :
    1 < Complex.normSq ((z : ℂ) - a) :=
  lt_of_not_ge fun ha ↦ Set.disjoint_left.mp (disjoint_setOf_normSq_sub_le_one h) ha hb

/-- A point $`z \in \mathbb{H}` at least as far from $`m \in \mathbb{R}` as $`p \in \mathbb{H}`,
that is, on or above the semicircle of centre {lean}`m` through {lean}`p`, and whose real part lies
between $`\operatorname{Re} p` and {lean}`m`, is at least as high as {lean}`p`. -/
theorem im_le_im_of_normSq_sub_le {m : ℝ} {p z : ℍ}
    (h : Complex.normSq ((p : ℂ) - m) ≤ Complex.normSq ((z : ℂ) - m))
    (hre : (z.re - p.re) * (z.re - m) ≤ 0) : p.im ≤ z.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, coe_re, coe_im] at h
  -- `Re z` is at least as close to `m` as `Re p`
  have hsq : (z.re - m) ^ 2 ≤ (p.re - m) ^ 2 := by nlinarith
  nlinarith [p.im_pos, z.im_pos]

/-- Above a semicircle of centre {lean}`m` and radius {name}`ρ` ending at the real point {lean}`x`,
a point {lean}`z` whose real part lies between {lean}`x` and {lean}`m`, and which lies outside the
horodisc $`\operatorname{Im} z > K |z - x|^2` at {lean}`x`, has height at least
$`\min \rho (1 / (2K))`. -/
theorem min_le_im_of_sq_sub_eq {m ρ x K : ℝ} {z : ℍ}
    (hx : (x - m) ^ 2 = ρ ^ 2) (hz : ρ ^ 2 ≤ Complex.normSq ((z : ℂ) - m))
    (hre : (z.re - x) * (z.re - m) ≤ 0) (hh : z.im ≤ K * Complex.normSq ((z : ℂ) - x)) :
    min ρ (1 / (2 * K)) ≤ z.im := by
  have hy := z.im_pos
  have hK : 0 < K := pos_of_mul_pos_left (hy.trans_le hh) (Complex.normSq_nonneg _)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, coe_re, coe_im] at hz hh
  by_contra hlt
  obtain ⟨hyρ, hyK⟩ := lt_min_iff.1 (not_le.1 hlt)
  rw [lt_div_iff₀ (by positivity)] at hyK
  set u := z.re - x
  set y := z.im
  nlinarith

end TauCeti.UpperHalfPlane
