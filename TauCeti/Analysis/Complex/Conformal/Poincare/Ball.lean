/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperbolic balls of the Poincaré disc are Euclidean discs

The hyperbolic (Poincaré) metric {name}`TauCeti.hyperbolicDist` on the open unit disc is
{name}`Real.artanh` of the pseudo-hyperbolic expression
$`p(z, a) = \|(z - a) / (1 - \operatorname{conj}(a) \cdot z)\|`, and both are visibly non-Euclidean:
the metric blows up at the boundary circle, and $`p` is a Moebius quotient rather than a norm.
Nevertheless the hyperbolic ball of radius $`R` is the pseudo-hyperbolic ball of radius
{forward_lean}`Real.tanh R`, and every pseudo-hyperbolic ball of radius $`t \in [0, 1)` is a
Euclidean disc. This file proves that, with the centre and radius computed explicitly.

Fix $`a` in the disc and a pseudo-hyperbolic radius $`t \in [0, 1)`. Writing
$`D = 1 - t^2 \cdot \|a\|^2`, which is positive, put

* {forward_lean}`TauCeti.pseudoHyperbolicCenter a t = ((1 - t ^ 2) / D) • a`,
* {forward_lean}`TauCeti.pseudoHyperbolicRadius a t = t * (1 - ‖a‖ ^ 2) / D`.

Then $`\{z \in \mathbb{D} \mid p(z, a) < t\}` is exactly the Euclidean disc of that centre and
radius ({forward}`TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball`), and likewise for $`\le` and
$`=` with the closed disc and the circle. Substituting {forward_lean}`t = Real.tanh R` converts
these into statements about the hyperbolic metric, since {name}`Real.artanh` and {name}`Real.tanh`
are inverse increasing bijections between $`(-1, 1)` and $`\mathbb{R}`: the hyperbolic ball of
centre $`a` and radius $`R` is the Euclidean disc of centre
{forward_lean (ns := TauCeti.PoincareDisc)}`pseudoHyperbolicCenter a (Real.tanh R)` and radius
{forward_lean (ns := TauCeti.PoincareDisc)}`pseudoHyperbolicRadius a (Real.tanh R)`
({forward}`TauCeti.sep_ball_hyperbolicDist_lt_eq_ball`).

## The computation

Everything comes from a single algebraic identity between real quadratics
({forward}`TauCeti.sq_norm_sub_sub_mul_sq_norm_one_sub_conj_mul`):

> $`\|z - a\|^2 - t^2 \cdot \|1 - \operatorname{conj}(a) \cdot z\|^2` >
$`= D \cdot (\|z - \operatorname{pseudoHyperbolicCenter}(a, t)\|^2 - \operatorname{pseudoHyperbolicRadius}(a, t)^2)`,

valid for every $`z : \mathbb{C}` as soon as $`D \ne 0`. Expanding the three norms with
{name}`Complex.normSq_sub` turns each side into a real polynomial in $`\|z\|`, $`\|a\|`,
$`\operatorname{Re}(z \cdot \operatorname{conj}(a))` and $`t`, and the two agree after clearing the
denominator $`D`. Since $`D > 0`, the left side is negative, zero or positive exactly when
$`\|z - c\|` is less than, equal to or greater than the radius, which is the whole content: the
pseudo-hyperbolic condition $`\|z - a\| < t \cdot \|1 - \operatorname{conj}(a) \cdot z\|` is a
Euclidean disc.

Three features of the statement are worth noting. First, the identity — and hence the description of
the sublevel set of $`\|z - a\| - t \cdot \|1 - \operatorname{conj}(a) \cdot z\|` — needs no
hypothesis on $`z` at all; it is only the passage to the _quotient_ $`p(z, a)` that requires $`z` in
the disc, so that the Moebius denominator does not vanish. Second, the resulting Euclidean disc
automatically lies inside the unit disc: $`\|c\| + s < 1` because
$`1 - \|c\| - s = (1 - \|a\|) \cdot (1 - t) \cdot (1 - t \cdot \|a\|) / D`
({forward}`TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one`). So the
restriction to the disc in the set equalities is a genuine description of a subset of $`\mathbb{D}`,
not an artefact. Third, each statement asks of the radius only what it uses. The _pointwise_
comparisons ({forward}`TauCeti.pseudoHyperbolicExpr_lt_iff_mem_ball` and its $`\le`/$`=` companions)
place no bound on $`t` at all: they assume $`0 < D`, which is what turns the identity into a
comparison of discs. That is strictly weaker than $`-1 \le t \le 1`, which implies it
({forward}`TauCeti.one_sub_sq_mul_sq_norm_pos`) and is how every application below discharges it;
for $`a = 0`, where $`D = 1`, every real $`t` is allowed. Positivity of $`D` cannot be dropped: for
$`t < -1` it can fail, and then $`s` is positive while the pseudo-hyperbolic condition is still
unsatisfiable. A negative $`t` is admitted and is vacuous on both sides: $`p` is nonnegative, so the
pseudo-hyperbolic condition is unsatisfiable, and the Euclidean radius $`s` is then negative
({forward}`TauCeti.pseudoHyperbolicRadius_neg`), so the Euclidean disc is empty as well.

The _set-level_ statements assume $`0 < D` as well, and add to it only an _upper_ bound on $`t`,
because they describe the intersection with $`\mathbb{D}` and so need the Euclidean disc to lie
inside it. The endpoint $`t = 1` is admitted by the open ball
({forward}`TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball`, on $`t \le 1`), where $`c = 0` and
$`s = 1` and the description degenerates to the statement that $`p (\cdot, a) < 1` cuts out all of
$`\mathbb{D}`; the closed disc and the circle need $`t < 1`, since at $`t = 1` they would contain
the unit circle, which the pseudo-hyperbolic conditions never reach. No lower bound on $`t` is asked
for: exactly as in the pointwise statements, a negative $`t` empties both sides. It is this range
that makes the statements about the hyperbolic metric unconditional in $`R`, since
{forward_lean}`Real.tanh R` always lies in $`(-1, 1)`
({forward}`TauCeti.one_sub_sq_tanh_mul_sq_norm_pos`).

The Euclidean centre $`c` is _not_ $`a` unless $`a = 0` or $`t = 0`: a hyperbolic ball is a
Euclidean disc, but an off-centre one, its Euclidean centre pulled towards the origin by the factor
$`(1 - t^2) / D`. The hyperbolic centre does lie inside it
({forward}`TauCeti.mem_ball_pseudoHyperbolicCenter`), as it must.

## What this adds

{module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Topology` already identifies the
closed hyperbolic ball _about the origin_ with a Euclidean ball
({name (scope := "TauCeti.Analysis.Complex.Conformal.Poincare.Topology")}`TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh`,
the case $`a = 0`, where the Moebius denominator is $`1` and the computation is immediate) and uses
it for properness. The general centre is what a _local_ argument needs, and it is not a formal
consequence of the special case: the disc automorphism moving $`a` to the origin is a hyperbolic
isometry but not a Euclidean one. Being a Moebius map it does carry the centred Euclidean disc onto
a Euclidean disc — that is the very fact being proved here — but it preserves neither the Euclidean
centre nor the Euclidean radius, so transport through it still leaves both to be computed. Those
transformed values are the point.

Two immediate consequences are recorded: hyperbolic balls are convex for the _Euclidean_ structure
({forward}`TauCeti.convex_sep_ball_hyperbolicDist_lt`), a fact obtained here from Euclidean geometry
alone; geodesic convexity is a different statement; and the balls of the metric space
{name}`TauCeti.PoincareDisc` are characterised in Euclidean terms
({forward}`TauCeti.PoincareDisc.mem_ball_iff`).

## Generality

Everything below is stated for $`\mathbb{C}`. The statements are not merely specialised but
genuinely two-dimensional: the identity above is the complex-analytic Apollonius computation, and
its conclusion — that a Moebius sublevel set is a disc — has no analogue in a general normed space.

## Main definitions

* {forward}`TauCeti.pseudoHyperbolicCenter` — the Euclidean centre of the pseudo-hyperbolic ball.
* {forward}`TauCeti.pseudoHyperbolicRadius` — its Euclidean radius.

## Main results

* {forward}`TauCeti.sq_norm_sub_sub_mul_sq_norm_one_sub_conj_mul` — the Apollonius identity the file
  runs on.
* {forward}`TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one`,
  {forward}`TauCeti.closedBall_pseudoHyperbolicCenter_subset_ball` and
  {forward}`TauCeti.ball_pseudoHyperbolicCenter_subset_ball` — the Euclidean disc lies inside
  $`\mathbb{D}`.
* {forward}`TauCeti.pseudoHyperbolicExpr_lt_iff_mem_ball`,
  {forward}`TauCeti.pseudoHyperbolicExpr_le_iff_mem_closedBall` and
  {forward}`TauCeti.pseudoHyperbolicExpr_eq_iff_mem_sphere` — the pointwise form.
* {forward}`TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball`,
  {forward}`TauCeti.sep_ball_pseudoHyperbolicExpr_le_eq_closedBall` and
  {forward}`TauCeti.sep_ball_pseudoHyperbolicExpr_eq_eq_sphere` — pseudo-hyperbolic balls, closed
  balls and circles are Euclidean ones.
* {forward}`TauCeti.sep_ball_hyperbolicDist_lt_eq_ball`,
  {forward}`TauCeti.sep_ball_hyperbolicDist_le_eq_closedBall` and
  {forward}`TauCeti.sep_ball_hyperbolicDist_eq_eq_sphere` — the same for the hyperbolic metric, with
  {forward_lean}`t = Real.tanh R`.
* {forward}`TauCeti.PoincareDisc.mem_ball_iff`, {forward}`TauCeti.PoincareDisc.mem_closedBall_iff`
  and {forward}`TauCeti.PoincareDisc.mem_sphere_iff` — the balls, closed balls and spheres of the
  Poincaré metric space, read on the Euclidean disc.

Together these complete the basic ball API of the hyperbolic metric on $`\mathbb{D}`.

The closest formal precedent anywhere is Mathlib's _upper half-plane_ model,
{module -checked}`Mathlib.Analysis.Complex.UpperHalfPlane.Metric`, which does carry the analogous
ball description, and whose API shape the development below follows:
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.center` applied to
$`z` and $`r` is the Euclidean centre of the hyperbolic ball of centre $`z` and radius $`r`,
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.cmp_dist_eq_cmp_dist_coe_center`
and its consequences
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.dist_lt_iff_dist_coe_center_lt`,
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.dist_le_iff_dist_coe_center_le`
and
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.dist_eq_iff_dist_coe_center_eq`
are the pointwise comparisons, and
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.image_coe_ball`,
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.image_coe_closedBall`
and
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.Metric")}`UpperHalfPlane.image_coe_sphere`
are the set-level identifications. What is supplied here is the disc-model counterpart: the two
models are conformally but not Euclidean-equivalent, so the formulas differ
($`\operatorname{Im}(z) \cdot \cosh(r)` and $`\operatorname{Im}(z) \cdot \sinh(r)` on $`\mathbb{H}`,
against {forward}`TauCeti.pseudoHyperbolicCenter` and {forward}`TauCeti.pseudoHyperbolicRadius`
here), and Mathlib has no metric on $`\mathbb{D}` to state them about. Nothing here duplicates that
file; the parallel is one of shape, and it is what fixes the shape of the API below.

## References

* L. V. Ahlfors, _Conformal Invariants_, Ch. 1.
* J. B. Garnett and D. E. Marshall, _Harmonic Measure_, Ch. I §1.
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §1.2.
-/

public section

namespace TauCeti

open _root_.Complex Metric Set
open scoped ComplexConjugate

variable {a z : ℂ} {t R : ℝ}

/-! ### The Euclidean centre and radius -/

/-- The Euclidean centre of the pseudo-hyperbolic ball of centre {lean}`a` and radius {lean}`t`: the
hyperbolic centre {lean}`a` pulled towards the origin by the factor
$`(1 - t^2) / (1 - t^2 \cdot \|a\|^2)`. -/
noncomputable def pseudoHyperbolicCenter (a : ℂ) (t : ℝ) : ℂ :=
  ((1 - t ^ 2) / (1 - t ^ 2 * ‖a‖ ^ 2)) • a

/-- The Euclidean radius of the pseudo-hyperbolic ball of centre {lean}`a` and radius {lean}`t`. -/
noncomputable def pseudoHyperbolicRadius (a : ℂ) (t : ℝ) : ℝ :=
  t * (1 - ‖a‖ ^ 2) / (1 - t ^ 2 * ‖a‖ ^ 2)

/-- The defining formula for {name}`TauCeti.pseudoHyperbolicCenter`, so that the advertised
expression is available without unfolding the definition. -/
lemma pseudoHyperbolicCenter_def (a : ℂ) (t : ℝ) :
    pseudoHyperbolicCenter a t = ((1 - t ^ 2) / (1 - t ^ 2 * ‖a‖ ^ 2)) • a := by
  rw [pseudoHyperbolicCenter]

/-- The defining formula for {name}`TauCeti.pseudoHyperbolicRadius`, so that the advertised
expression is available without unfolding the definition. -/
lemma pseudoHyperbolicRadius_def (a : ℂ) (t : ℝ) :
    pseudoHyperbolicRadius a t = t * (1 - ‖a‖ ^ 2) / (1 - t ^ 2 * ‖a‖ ^ 2) := by
  rw [pseudoHyperbolicRadius]

/-- Balls centred at the origin are unmoved: the Euclidean centre of a pseudo-hyperbolic ball
about $`0` is $`0`. -/
@[simp]
lemma pseudoHyperbolicCenter_zero_left (t : ℝ) : pseudoHyperbolicCenter 0 t = 0 := by
  simp [pseudoHyperbolicCenter_def]

/-- Balls centred at the origin have their Euclidean radius equal to the pseudo-hyperbolic one,
so that at the origin the two descriptions of a ball coincide. -/
@[simp]
lemma pseudoHyperbolicRadius_zero_left (t : ℝ) : pseudoHyperbolicRadius 0 t = t := by
  simp [pseudoHyperbolicRadius_def]

/-- A ball of radius $`0` is centred at its hyperbolic centre. -/
@[simp]
lemma pseudoHyperbolicCenter_zero_right (a : ℂ) : pseudoHyperbolicCenter a 0 = a := by
  simp [pseudoHyperbolicCenter_def]

/-- A ball of radius $`0` has Euclidean radius $`0`. -/
@[simp]
lemma pseudoHyperbolicRadius_zero_right (a : ℂ) : pseudoHyperbolicRadius a 0 = 0 := by
  simp [pseudoHyperbolicRadius_def]

/-- The denominator $`1 - t^2 \cdot \|a\|^2` is positive for a disc centre and a radius in
$`[-1, 1]`. Its positivity — the hypothesis the pointwise results below actually run on — is what
makes the Apollonius identity a genuine comparison of discs rather than a degenerate one. -/
lemma one_sub_sq_mul_sq_norm_pos (ha : ‖a‖ < 1) (ht₀ : -1 ≤ t) (ht₁ : t ≤ 1) :
    0 < 1 - t ^ 2 * ‖a‖ ^ 2 := by
  have hn : 0 ≤ ‖a‖ := norm_nonneg a
  have hn2 : ‖a‖ ^ 2 < 1 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : (0 : ℝ) ≤ 1 - t)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t ^ 2) (sq_nonneg ‖a‖)]

/-- The denominator is positive at the pseudo-hyperbolic radius {lean}`Real.tanh R` of a hyperbolic
ball, whatever the hyperbolic radius {lean}`R`, since {name}`Real.tanh` takes its values in
$`(-1, 1)`. This is how every statement about the hyperbolic metric discharges that hypothesis. -/
lemma one_sub_sq_tanh_mul_sq_norm_pos (ha : ‖a‖ < 1) (R : ℝ) :
    0 < 1 - Real.tanh R ^ 2 * ‖a‖ ^ 2 :=
  one_sub_sq_mul_sq_norm_pos ha (Real.neg_one_lt_tanh R).le (Real.tanh_lt_one R).le

/-- The Euclidean radius of a pseudo-hyperbolic ball of nonnegative radius is nonnegative. -/
lemma pseudoHyperbolicRadius_nonneg (ha : ‖a‖ < 1) (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) (ht : 0 ≤ t) :
    0 ≤ pseudoHyperbolicRadius a t := by
  have hn : 0 ≤ ‖a‖ := norm_nonneg a
  have hn2 : ‖a‖ ^ 2 < 1 := by nlinarith
  exact div_nonneg (mul_nonneg ht (by linarith)) hD.le

/-- The Euclidean radius of a pseudo-hyperbolic ball of positive radius is positive. -/
lemma pseudoHyperbolicRadius_pos (ha : ‖a‖ < 1) (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) (ht : 0 < t) :
    0 < pseudoHyperbolicRadius a t := by
  have hn : 0 ≤ ‖a‖ := norm_nonneg a
  have hn2 : ‖a‖ ^ 2 < 1 := by nlinarith
  exact div_pos (mul_pos ht (by linarith)) hD

/-- A negative pseudo-hyperbolic radius gives a negative Euclidean radius, so that the Euclidean
disc it describes is empty — as is the pseudo-hyperbolic ball of radius {lean}`t`. -/
lemma pseudoHyperbolicRadius_neg (ha : ‖a‖ < 1) (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) (ht : t < 0) :
    pseudoHyperbolicRadius a t < 0 := by
  have hn : 0 ≤ ‖a‖ := norm_nonneg a
  have hn2 : ‖a‖ ^ 2 < 1 := by nlinarith
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht (by linarith)) hD

/-! ### The Euclidean disc lies inside the unit disc -/

/-- *A pseudo-hyperbolic ball stays inside the unit disc*, quantitatively: the Euclidean centre
and radius satisfy $`\|c\| + s < 1`, because
$`1 - \|c\| - s = (1 - \|a\|) \cdot (1 - t) \cdot (1 - t \cdot \|a\|) / (1 - t^2 \cdot \|a\|^2)`
and each of the three factors is positive. -/
lemma norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one
    (ha : ‖a‖ < 1) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ‖pseudoHyperbolicCenter a t‖ + pseudoHyperbolicRadius a t < 1 := by
  have hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2 := one_sub_sq_mul_sq_norm_pos ha (by linarith) ht₁.le
  have hnum : 0 ≤ (1 - t ^ 2) / (1 - t ^ 2 * ‖a‖ ^ 2) := by
    apply div_nonneg _ hD.le
    nlinarith
  have hcnorm : ‖pseudoHyperbolicCenter a t‖ = (1 - t ^ 2) / (1 - t ^ 2 * ‖a‖ ^ 2) * ‖a‖ := by
    rw [pseudoHyperbolicCenter_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnum]
  have hkey : 0 < (1 - ‖a‖) * (1 - t) * (1 - t * ‖a‖) := by
    refine mul_pos (mul_pos (by linarith) (by linarith)) ?_
    nlinarith
  rw [hcnorm, pseudoHyperbolicRadius_def, div_mul_eq_mul_div, ← add_div, div_lt_one hD]
  nlinarith [hkey]

/-- The closed Euclidean disc describing a pseudo-hyperbolic ball is contained in the open unit
disc; a fortiori so is the open one. -/
lemma closedBall_pseudoHyperbolicCenter_subset_ball (ha : ‖a‖ < 1) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    closedBall (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) ⊆ ball (0 : ℂ) 1 :=
  closedBall_subset_ball' <| by
    simpa [dist_eq_norm, add_comm] using
      norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one ha ht₀ ht₁

/-- The open Euclidean disc describing a pseudo-hyperbolic ball is contained in the open unit disc.
Unlike {name}`TauCeti.closedBall_pseudoHyperbolicCenter_subset_ball` this survives the endpoint
$`t = 1`, where the Euclidean centre is $`0`, the Euclidean radius is $`1` and the two open discs
are equal. -/
lemma ball_pseudoHyperbolicCenter_subset_ball (ha : ‖a‖ < 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ball (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) ⊆ ball (0 : ℂ) 1 := by
  rcases ht₁.lt_or_eq with ht | ht
  · exact ball_subset_closedBall.trans (closedBall_pseudoHyperbolicCenter_subset_ball ha ht₀ ht)
  · subst ht
    have hne : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
    have hc : pseudoHyperbolicCenter a 1 = 0 := by simp [pseudoHyperbolicCenter_def]
    have hs : pseudoHyperbolicRadius a 1 = 1 := by
      rw [pseudoHyperbolicRadius_def, one_pow, one_mul, one_mul, div_self hne]
    intro w hw
    rwa [hc, hs] at hw

/-! ### The Apollonius identity -/

/-- *The Apollonius identity for the Moebius factor.* For every $`z : \mathbb{C}`,

{lean}`‖z - a‖ ^ 2 - t ^ 2 * ‖1 - conj a * z‖ ^ 2`
$`= (1 - t^2 \cdot \|a\|^2)`
$`\cdot` ({lean}`‖z - pseudoHyperbolicCenter a t‖ ^ 2 - pseudoHyperbolicRadius a t ^ 2`).

Both sides are real quadratics in {lean}`z.re` and {lean}`z.im` with the same leading coefficient
$`1 - t^2 \cdot \|a\|^2`, and the definitions of {name}`TauCeti.pseudoHyperbolicCenter` and
{name}`TauCeti.pseudoHyperbolicRadius` are exactly what completes the square. No hypothesis is
placed on {lean}`z`, and the disc hypothesis on {lean}`a` enters only through the nonvanishing of
the denominator. -/
theorem sq_norm_sub_sub_mul_sq_norm_one_sub_conj_mul (a z : ℂ) (t : ℝ)
    (hD : 1 - t ^ 2 * ‖a‖ ^ 2 ≠ 0) :
    ‖z - a‖ ^ 2 - t ^ 2 * ‖1 - conj a * z‖ ^ 2
      = (1 - t ^ 2 * ‖a‖ ^ 2) *
        (‖z - pseudoHyperbolicCenter a t‖ ^ 2 - pseudoHyperbolicRadius a t ^ 2) := by
  have hre : (a * conj z).re = (z * conj a).re := by
    rw [← Complex.conj_re (a * conj z), map_mul, Complex.conj_conj, mul_comm]
  have hshift : ∀ k : ℝ, ‖z - k • a‖ ^ 2
      = ‖z‖ ^ 2 - 2 * k * (z * conj a).re + k ^ 2 * ‖a‖ ^ 2 := by
    intro k
    have hk : (k • a : ℂ) = (k : ℂ) * a := Complex.real_smul
    simp only [← Complex.normSq_eq_norm_sq, hk, Complex.normSq_sub,
      Complex.normSq_ofReal, map_mul, Complex.conj_ofReal, mul_left_comm z (k : ℂ) (conj a),
      Complex.re_ofReal_mul]
    ring
  have hsub : ‖z - a‖ ^ 2
      = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (z * conj a).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have hmoebius : ‖1 - conj a * z‖ ^ 2
      = 1 + ‖a‖ ^ 2 * ‖z‖ ^ 2 - 2 * (z * conj a).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_conj, map_mul, Complex.conj_conj, one_mul, hre]
  rw [pseudoHyperbolicCenter_def, pseudoHyperbolicRadius_def, hshift, hsub, hmoebius]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 - t ^ 2 * ‖a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  field_simp
  subst hDdef
  ring

/-! ### Pseudo-hyperbolic balls are Euclidean discs -/

/-- *The pseudo-hyperbolic ball is a Euclidean disc.* A point {lean}`z` of the unit disc satisfies
{lean}`pseudoHyperbolicExpr z a < t` exactly when it lies in the Euclidean disc of centre
{lean}`TauCeti.pseudoHyperbolicCenter a t` and radius {lean}`TauCeti.pseudoHyperbolicRadius a t`.

Clearing the Moebius denominator — legitimate because {lean}`z` and {lean}`a` lie in the disc —
turns the left-hand condition into {lean}`‖z - a‖ < t * ‖1 - conj a * z‖`, and squaring both sides
makes {name}`TauCeti.sq_norm_sub_sub_mul_sq_norm_one_sub_conj_mul` applicable; the factor
$`1 - t^2 \cdot \|a\|^2` it produces is positive by hypothesis, so it does not affect the sign.

Positivity of that factor is all that is asked of {lean}`t`; it holds in particular for every
$`t \in [-1, 1]` ({name}`TauCeti.one_sub_sq_mul_sq_norm_pos`), and for every real {lean}`t` when
$`a = 0`. A negative {lean}`t` is allowed and makes both sides empty, the Euclidean radius being
negative. -/
theorem pseudoHyperbolicExpr_lt_iff_mem_ball (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) :
    pseudoHyperbolicExpr z a < t ↔
      z ∈ ball (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [mem_ball]
    exact iff_of_false (not_lt.2 (ht.le.trans (pseudoHyperbolicExpr_nonneg z a)))
      (not_lt.2 ((pseudoHyperbolicRadius_neg ha hD ht).le.trans dist_nonneg))
  have hdenpos : 0 < ‖(1 : ℂ) - conj a * z‖ :=
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le ha
  have hid := sq_norm_sub_sub_mul_sq_norm_one_sub_conj_mul a z t hD.ne'
  rw [pseudoHyperbolicExpr_def, norm_div, div_lt_iff₀ hdenpos, mem_ball, dist_eq_norm,
    ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
    ← sq_lt_sq₀ (norm_nonneg _) (pseudoHyperbolicRadius_nonneg ha hD ht), mul_pow]
  constructor <;> intro h <;> nlinarith

/-- *The closed pseudo-hyperbolic ball is a closed Euclidean disc*, the $`\le` companion of
{name}`TauCeti.pseudoHyperbolicExpr_lt_iff_mem_ball` with the same proof, and under the same
hypothesis: at $`t = 1` the closed Euclidean disc is the closed unit disc, and for $`t < 0` both
sides are empty. -/
theorem pseudoHyperbolicExpr_le_iff_mem_closedBall (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) :
    pseudoHyperbolicExpr z a ≤ t ↔
      z ∈ closedBall (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [mem_closedBall]
    exact iff_of_false (not_le.2 (ht.trans_le (pseudoHyperbolicExpr_nonneg z a)))
      (not_le.2 ((pseudoHyperbolicRadius_neg ha hD ht).trans_le dist_nonneg))
  have hdenpos : 0 < ‖(1 : ℂ) - conj a * z‖ :=
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le ha
  have hid := sq_norm_sub_sub_mul_sq_norm_one_sub_conj_mul a z t hD.ne'
  rw [pseudoHyperbolicExpr_def, norm_div, div_le_iff₀ hdenpos, mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    ← sq_le_sq₀ (norm_nonneg _) (pseudoHyperbolicRadius_nonneg ha hD ht), mul_pow]
  constructor <;> intro h <;> nlinarith

/-- *The pseudo-hyperbolic circle is a Euclidean circle.* A point {lean}`z` of the unit disc
satisfies {lean}`pseudoHyperbolicExpr z a = t` exactly when it lies on the Euclidean circle of
centre {lean}`TauCeti.pseudoHyperbolicCenter a t` and radius
{lean}`TauCeti.pseudoHyperbolicRadius a t`: the level set is what the closed disc has and the open
one has not. The endpoint $`t = 1` is allowed, and there — as for $`t < 0` — both sides are empty.

Both directions are the antisymmetry of $`\le` ({name}`le_antisymm_iff`), with the missing
inequality supplied by the $`<` statement through {name}`not_lt`. -/
theorem pseudoHyperbolicExpr_eq_iff_mem_sphere (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) :
    pseudoHyperbolicExpr z a = t ↔
      z ∈ sphere (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) := by
  have hle := pseudoHyperbolicExpr_le_iff_mem_closedBall ha hz hD
  have hlt := pseudoHyperbolicExpr_lt_iff_mem_ball ha hz hD
  rw [mem_closedBall] at hle
  rw [mem_ball] at hlt
  rw [mem_sphere]
  exact le_antisymm_iff.trans
    ((and_congr hle (not_lt.symm.trans ((not_congr hlt).trans not_lt))).trans le_antisymm_iff.symm)

/-- The hyperbolic centre of a ball of positive radius lies in the Euclidean disc describing it —
off centre, but inside. -/
theorem mem_ball_pseudoHyperbolicCenter (ha : ‖a‖ < 1) (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2)
    (ht : 0 < t) :
    a ∈ ball (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) :=
  (pseudoHyperbolicExpr_lt_iff_mem_ball ha ha hD).1 (by simpa using ht)

/-- *A pseudo-hyperbolic ball of the unit disc is a Euclidean disc*, in set form. Beyond the
positivity of $`1 - t^2 \cdot \|a\|^2` shared with the pointwise form, only an upper bound on
{lean}`t` is needed, so that the Euclidean disc lies inside $`\mathbb{D}`. The endpoint $`t = 1` is
allowed, and there both sides are the unit disc; for $`t < 0` both sides are empty. -/
theorem sep_ball_pseudoHyperbolicExpr_lt_eq_ball (ha : ‖a‖ < 1)
    (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) (ht₁ : t ≤ 1) :
    {z ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr z a < t}
      = ball (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [ball_eq_empty.2 (pseudoHyperbolicRadius_neg ha hD ht).le]
    exact eq_empty_of_forall_notMem fun w hw =>
      absurd hw.2 (not_lt.2 (ht.le.trans (pseudoHyperbolicExpr_nonneg w a)))
  ext w
  simp only [mem_ball_zero_iff]
  refine ⟨fun h => (pseudoHyperbolicExpr_lt_iff_mem_ball ha h.1 hD).1 h.2, fun h => ?_⟩
  have hw : ‖w‖ < 1 :=
    mem_ball_zero_iff.1 <| ball_pseudoHyperbolicCenter_subset_ball ha ht ht₁ h
  exact ⟨hw, (pseudoHyperbolicExpr_lt_iff_mem_ball ha hw hD).2 h⟩

/-- *A closed pseudo-hyperbolic ball of the unit disc is a closed Euclidean disc*, in set form. As
for {name}`TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball` the radius is bounded only from above,
here strictly, since at $`t = 1` the closed Euclidean disc would meet the unit circle. For $`t < 0`
both sides are empty. -/
theorem sep_ball_pseudoHyperbolicExpr_le_eq_closedBall (ha : ‖a‖ < 1)
    (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) (ht₁ : t < 1) :
    {z ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr z a ≤ t}
      = closedBall (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [closedBall_eq_empty.2 (pseudoHyperbolicRadius_neg ha hD ht)]
    exact eq_empty_of_forall_notMem fun w hw =>
      absurd hw.2 (not_le.2 (ht.trans_le (pseudoHyperbolicExpr_nonneg w a)))
  ext w
  simp only [mem_ball_zero_iff]
  refine ⟨fun h => (pseudoHyperbolicExpr_le_iff_mem_closedBall ha h.1 hD).1 h.2, fun h => ?_⟩
  have hw : ‖w‖ < 1 :=
    mem_ball_zero_iff.1 <| closedBall_pseudoHyperbolicCenter_subset_ball ha ht ht₁ h
  exact ⟨hw, (pseudoHyperbolicExpr_le_iff_mem_closedBall ha hw hD).2 h⟩

/-- *A pseudo-hyperbolic circle of the unit disc is a Euclidean circle*: the level set is the
difference of the closed and the open disc. The hypotheses are those of
{name}`TauCeti.sep_ball_pseudoHyperbolicExpr_le_eq_closedBall`, of which this is the boundary part.
For $`t < 0` both sides are empty. -/
theorem sep_ball_pseudoHyperbolicExpr_eq_eq_sphere (ha : ‖a‖ < 1)
    (hD : 0 < 1 - t ^ 2 * ‖a‖ ^ 2) (ht₁ : t < 1) :
    {z ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr z a = t}
      = sphere (pseudoHyperbolicCenter a t) (pseudoHyperbolicRadius a t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [sphere_eq_empty_of_neg (pseudoHyperbolicRadius_neg ha hD ht)]
    exact eq_empty_of_forall_notMem fun w hw =>
      absurd (hw.2 ▸ pseudoHyperbolicExpr_nonneg w a) (not_le.2 ht)
  ext w
  simp only [mem_ball_zero_iff]
  refine ⟨fun h => (pseudoHyperbolicExpr_eq_iff_mem_sphere ha h.1 hD).1 h.2, fun h => ?_⟩
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 <| closedBall_pseudoHyperbolicCenter_subset_ball
    ha ht ht₁ (sphere_subset_closedBall h)
  exact ⟨hw, (pseudoHyperbolicExpr_eq_iff_mem_sphere ha hw hD).2 h⟩

/-! ### Hyperbolic balls -/

/-- The hyperbolic distance is below {lean}`R` exactly when the pseudo-hyperbolic expression is
below {lean}`Real.tanh R`: the hyperbolic distance is {name}`Real.artanh` of the pseudo-hyperbolic
expression, and {name}`Real.artanh` is the increasing inverse of {name}`Real.tanh`. -/
lemma hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    hyperbolicDist z a < R ↔ pseudoHyperbolicExpr z a < Real.tanh R := by
  have hp₀ : 0 ≤ pseudoHyperbolicExpr z a := pseudoHyperbolicExpr_nonneg z a
  have hp₁ : pseudoHyperbolicExpr z a < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz ha
  rw [hyperbolicDist_def]
  refine Iff.trans ?_ (Real.artanh_lt_artanh_iff (x := pseudoHyperbolicExpr z a)
    (y := Real.tanh R) ⟨by linarith, hp₁⟩ ⟨Real.neg_one_lt_tanh R, Real.tanh_lt_one R⟩)
  rw [Real.artanh_tanh]

/-- The $`\le` companion of {name}`TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh`. -/
lemma hyperbolicDist_le_iff_pseudoHyperbolicExpr_le_tanh (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    hyperbolicDist z a ≤ R ↔ pseudoHyperbolicExpr z a ≤ Real.tanh R := by
  have hp₀ : 0 ≤ pseudoHyperbolicExpr z a := pseudoHyperbolicExpr_nonneg z a
  have hp₁ : pseudoHyperbolicExpr z a < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz ha
  rw [hyperbolicDist_def]
  refine Iff.trans ?_ (Real.artanh_le_artanh_iff (x := pseudoHyperbolicExpr z a)
    (y := Real.tanh R) ⟨by linarith, hp₁⟩ ⟨Real.neg_one_lt_tanh R, Real.tanh_lt_one R⟩)
  rw [Real.artanh_tanh]

/-- The hyperbolic distance equals {lean}`R` exactly when the pseudo-hyperbolic expression equals
{lean}`Real.tanh R`, the $`=` companion of
{name}`TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh`. -/
lemma hyperbolicDist_eq_iff_pseudoHyperbolicExpr_eq_tanh (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    hyperbolicDist z a = R ↔ pseudoHyperbolicExpr z a = Real.tanh R := by
  have hp₀ : 0 ≤ pseudoHyperbolicExpr z a := pseudoHyperbolicExpr_nonneg z a
  have hp₁ : pseudoHyperbolicExpr z a < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz ha
  rw [hyperbolicDist_def]
  refine ⟨fun h => ?_, fun h => by rw [h, Real.artanh_tanh]⟩
  rw [← h]
  exact (Real.tanh_artanh ⟨by linarith, hp₁⟩).symm

/-- *A hyperbolic ball of the Poincaré disc is a Euclidean disc.* The hyperbolic ball of centre
{lean}`a` and radius {lean}`R` is the Euclidean disc of centre
{lean}`pseudoHyperbolicCenter a (Real.tanh R)` and radius
{lean}`pseudoHyperbolicRadius a (Real.tanh R)`; for $`R < 0` both sides are empty, the Euclidean
radius being negative.

The Euclidean centre is {lean}`a` only for $`a = 0` or $`R = 0`; for $`a \ne 0` the hyperbolic ball
is an off-centre Euclidean disc, pulled towards the origin. For $`a = 0` the Euclidean centre is the
origin and the Euclidean radius is {lean}`Real.tanh R`
({name}`TauCeti.pseudoHyperbolicCenter_zero_left`,
{name}`TauCeti.pseudoHyperbolicRadius_zero_left`). -/
theorem sep_ball_hyperbolicDist_lt_eq_ball (ha : ‖a‖ < 1) :
    {z ∈ ball (0 : ℂ) 1 | hyperbolicDist z a < R}
      = ball (pseudoHyperbolicCenter a (Real.tanh R)) (pseudoHyperbolicRadius a (Real.tanh R)) := by
  rw [← sep_ball_pseudoHyperbolicExpr_lt_eq_ball ha (one_sub_sq_tanh_mul_sq_norm_pos ha R)
    (Real.tanh_lt_one R).le]
  ext w
  simp only [mem_ball_zero_iff]
  exact and_congr_right fun hw => hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh ha hw

/-- *A closed hyperbolic ball of the Poincaré disc is a closed Euclidean disc*, the $`\le`
companion of {name}`TauCeti.sep_ball_hyperbolicDist_lt_eq_ball`.

Specialising to $`a = 0` recovers
{name (scope := "TauCeti.Analysis.Complex.Conformal.Poincare.Topology")}`TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Topology`: the Euclidean centre is
then the origin and the Euclidean radius is {lean}`Real.tanh R`. -/
theorem sep_ball_hyperbolicDist_le_eq_closedBall (ha : ‖a‖ < 1) :
    {z ∈ ball (0 : ℂ) 1 | hyperbolicDist z a ≤ R}
      = closedBall (pseudoHyperbolicCenter a (Real.tanh R))
        (pseudoHyperbolicRadius a (Real.tanh R)) := by
  rw [← sep_ball_pseudoHyperbolicExpr_le_eq_closedBall ha (one_sub_sq_tanh_mul_sq_norm_pos ha R)
    (Real.tanh_lt_one R)]
  ext w
  simp only [mem_ball_zero_iff]
  exact and_congr_right fun hw => hyperbolicDist_le_iff_pseudoHyperbolicExpr_le_tanh ha hw

/-- *A hyperbolic circle of the Poincaré disc is a Euclidean circle*, the $`=` companion of
{name}`TauCeti.sep_ball_hyperbolicDist_lt_eq_ball`. -/
theorem sep_ball_hyperbolicDist_eq_eq_sphere (ha : ‖a‖ < 1) :
    {z ∈ ball (0 : ℂ) 1 | hyperbolicDist z a = R}
      = sphere (pseudoHyperbolicCenter a (Real.tanh R))
        (pseudoHyperbolicRadius a (Real.tanh R)) := by
  rw [← sep_ball_pseudoHyperbolicExpr_eq_eq_sphere ha (one_sub_sq_tanh_mul_sq_norm_pos ha R)
    (Real.tanh_lt_one R)]
  ext w
  simp only [mem_ball_zero_iff]
  exact and_congr_right fun hw => hyperbolicDist_eq_iff_pseudoHyperbolicExpr_eq_tanh ha hw

/-- *Hyperbolic balls are Euclidean-convex.* Being Euclidean discs, the balls of the hyperbolic
metric are convex for the linear structure of $`\mathbb{C}`. This is a different notion from the
geodesic convexity of the hyperbolic metric, which is a separate statement about the hyperbolic
geodesics of {module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic`: it is
convexity for the Euclidean structure, and it has no proof internal to the hyperbolic metric. -/
theorem convex_sep_ball_hyperbolicDist_lt (ha : ‖a‖ < 1) :
    Convex ℝ {z ∈ ball (0 : ℂ) 1 | hyperbolicDist z a < R} := by
  rw [sep_ball_hyperbolicDist_lt_eq_ball ha]
  exact convex_ball _ _

namespace PoincareDisc

/-- *The balls of the Poincaré metric space, read on the Euclidean disc.* A point of
{name}`TauCeti.PoincareDisc` lies in the hyperbolic ball of centre {lean}`x` and radius {lean}`R`
exactly when its Euclidean coordinate lies in the corresponding Euclidean disc; for $`R < 0` both
sides are empty. -/
theorem mem_ball_iff (x w : PoincareDisc) :
    w ∈ ball x R ↔ (toUnitDisc w : ℂ) ∈
      ball (pseudoHyperbolicCenter (toUnitDisc x : ℂ) (Real.tanh R))
        (pseudoHyperbolicRadius (toUnitDisc x : ℂ) (Real.tanh R)) := by
  rw [mem_ball, dist_eq]
  exact (hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh (toUnitDisc x).norm_lt_one
    (toUnitDisc w).norm_lt_one).trans
    (pseudoHyperbolicExpr_lt_iff_mem_ball (toUnitDisc x).norm_lt_one (toUnitDisc w).norm_lt_one
      (one_sub_sq_tanh_mul_sq_norm_pos (toUnitDisc x).norm_lt_one R))

/-- *The closed balls of the Poincaré metric space, read on the Euclidean disc*, the $`\le`
companion of {name}`TauCeti.PoincareDisc.mem_ball_iff`. -/
theorem mem_closedBall_iff (x w : PoincareDisc) :
    w ∈ closedBall x R ↔ (toUnitDisc w : ℂ) ∈
      closedBall (pseudoHyperbolicCenter (toUnitDisc x : ℂ) (Real.tanh R))
        (pseudoHyperbolicRadius (toUnitDisc x : ℂ) (Real.tanh R)) := by
  rw [mem_closedBall, dist_eq]
  exact (hyperbolicDist_le_iff_pseudoHyperbolicExpr_le_tanh (toUnitDisc x).norm_lt_one
    (toUnitDisc w).norm_lt_one).trans
    (pseudoHyperbolicExpr_le_iff_mem_closedBall (toUnitDisc x).norm_lt_one
      (toUnitDisc w).norm_lt_one (one_sub_sq_tanh_mul_sq_norm_pos (toUnitDisc x).norm_lt_one R))

/-- *The spheres of the Poincaré metric space, read on the Euclidean disc*, the $`=` companion of
{name}`TauCeti.PoincareDisc.mem_ball_iff`. -/
theorem mem_sphere_iff (x w : PoincareDisc) :
    w ∈ sphere x R ↔ (toUnitDisc w : ℂ) ∈
      sphere (pseudoHyperbolicCenter (toUnitDisc x : ℂ) (Real.tanh R))
        (pseudoHyperbolicRadius (toUnitDisc x : ℂ) (Real.tanh R)) := by
  rw [mem_sphere, dist_eq]
  exact (hyperbolicDist_eq_iff_pseudoHyperbolicExpr_eq_tanh (toUnitDisc x).norm_lt_one
    (toUnitDisc w).norm_lt_one).trans
    (pseudoHyperbolicExpr_eq_iff_mem_sphere (toUnitDisc x).norm_lt_one
      (toUnitDisc w).norm_lt_one (one_sub_sq_tanh_mul_sq_norm_pos (toUnitDisc x).norm_lt_one R))

end PoincareDisc

end TauCeti
