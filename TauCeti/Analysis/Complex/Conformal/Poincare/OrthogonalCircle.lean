/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Poincare.Betweenness
import TauCeti.Analysis.Complex.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Poincaré geodesics are Euclidean circles orthogonal to the unit circle

{module}`TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic` builds the unit-speed geodesic lines
of the Poincaré disc, {forward_lean}`TauCeti.PoincareDisc.geodesicLine a u`, as the radial geodesics
$`t \mapsto u \cdot \operatorname{tanh}(t)` carried off the origin by a Moebius isometry, and
{module}`TauCeti.Analysis.Complex.Conformal.Poincare.Betweenness` shows that these are _all_ the
geodesic lines. What neither says is what a geodesic looks like in the _Euclidean_ plane away from
the origin: through the origin it is a diameter, and off the origin it is the classical arc of a
circle meeting the unit circle at right angles. This file proves that, and its converse: the
diameters and those arcs are *exactly* the geodesics.

The route is to read "lies on the geodesic through $`a` in direction $`u`" as an equation. Applying
the Moebius isometry that sends $`a` to the origin turns it into "lies on a diameter", which is the
reality of $`\operatorname{conj}(u) \cdot z`; pulling that back through
$`z \mapsto (z - a) / (1 - \operatorname{conj}(a) \cdot z)` and clearing the denominator gives the
equation

$`\operatorname{Im}(\operatorname{conj}(u) \cdot (z - a) \cdot (1 - a \cdot \operatorname{conj}(z))) = 0`,

and {forward}`TauCeti.im_conj_mul_sub_mul_one_sub_mul_conj` rearranges it into the shape of a
Euclidean circle equation, $`\operatorname{Im} (B \cdot z) = A \cdot (\|z\|^2 + 1)` with
$`A = \operatorname{Im}(\operatorname{conj}(u) \cdot a)` and
$`B = \operatorname{conj}(u) - u \cdot \operatorname{conj}(a)^2`. The coefficient of $`\|z\|^2` and
the constant term are _equal_, and that is exactly orthogonality to the unit circle: completing the
square in that equation gives the circle of centre
{forward_lean}`c = TauCeti.orthogonalCircleCenter u a` and radius
{forward_lean}`R = TauCeti.orthogonalCircleRadius u a`, which satisfy $`\|c\|^2 = R^2 + 1`, the
Pythagorean relation saying that the tangent length from $`c` to the unit circle is $`R`. That
relation, and the positivity of the radius, come from the identity

$`\|B\|^2 - 4 \cdot A^2 = \|u\|^2 \cdot (1 - \|a\|^2)^2`

({forward}`TauCeti.normSq_sub_mul_conj_sq_sub_four_mul_sq_im`); reading it at $`\|u\| = 1`, together
with $`\|a\| < 1`, is where those two hypotheses enter. The degenerate case $`A = 0` is exactly the
case in which the geodesic passes through the origin, and then the equation collapses to the
Euclidean diameter $`\operatorname{Im}(\operatorname{conj}(u) \cdot z) = 0`.

## The converse

Reading the same computation backwards realises a _prescribed_ circle. Every circle orthogonal to
the unit circle meets the ray through its centre at a point $`k \cdot w` of the open disc — the near
point, at distance $`k = \|c\| - R` from the origin, which the orthogonality relation identifies
with $`1 / (\|c\| + R) < 1` — and the hyperbolic line through that point perpendicular to the ray
has centre $`((1 + k^2) / (2 \cdot k)) \cdot w` and radius $`(1 - k^2) / (2 \cdot k)`
({forward}`TauCeti.orthogonalCircleCenter_I_mul_ofReal_mul`,
{forward}`TauCeti.orthogonalCircleRadius_I_mul_ofReal_mul`). The orthogonality relation is exactly
what makes those two numbers $`\|c\|` and $`R` again, so the prescribed circle is the circle of that
line ({forward}`TauCeti.exists_orthogonalCircleCenter_eq_orthogonalCircleRadius_eq`). Together with
the diameters, which the radial geodesics already trace, this closes the description into an iff.

## Main results

* {forward}`TauCeti.PoincareDisc.mem_range_radialGeodesic_iff` — a point of the Poincaré disc lies
  on the radial geodesic in direction $`u` exactly when $`\operatorname{conj}(u) \cdot z` is real.
* {forward}`TauCeti.PoincareDisc.mem_range_geodesicLine_iff` — the equation of the geodesic line
  through $`a` in direction $`u`, and
  {forward}`TauCeti.PoincareDisc.toPoincare_zero_mem_range_geodesicLine_iff` — that equation at the
  origin, which is what makes $`\operatorname{Im}(\operatorname{conj}(u) \cdot a)` the geometric
  discriminator of the case split below.
* {forward}`TauCeti.orthogonalCircleCenter` and {forward}`TauCeti.orthogonalCircleRadius` — the
  centre and radius parameters read off by completing the square, which for $`\|u\| = 1`,
  $`\|a\| < 1` and $`\operatorname{Im}(\operatorname{conj}(u) \cdot a) \ne 0` are the centre and
  radius of the Euclidean circle traced by a hyperbolic line missing the origin, together with
  {forward}`TauCeti.orthogonalCircleRadius_pos` and the orthogonality relation
  {forward}`TauCeti.norm_orthogonalCircleCenter_sq`.
* {forward}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere` — a
  geodesic line missing the origin traces
  $`\operatorname{ball}(0, 1) \cap \operatorname{sphere}(c, R)` for that Euclidean circle, which is
  *orthogonal to the unit circle*, $`\|c\|^2 = R^2 + 1`, and the complementary case
  {forward}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im` — a
  geodesic line through the origin traces the Euclidean diameter in its direction, of which
  {forward}`TauCeti.PoincareDisc.range_coe_toUnitDisc_radialGeodesic_eq` is the reading at the base
  point $`0`.
* {forward}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_or` — the two cases
  together: every geodesic line of the Poincaré disc traces the intersection of the disc with a
  Euclidean line through the origin or with a Euclidean circle orthogonal to the unit circle.
* {forward}`TauCeti.PoincareDisc.range_coe_toUnitDisc_eq_ball_inter_or_of_isometry` — the same for
  an arbitrary isometric embedding of the real line, which is the parametrisation-free form of that
  description.
* {forward}`TauCeti.orthogonalCircleCenter_I_mul_ofReal_mul` and
  {forward}`TauCeti.orthogonalCircleRadius_I_mul_ofReal_mul` — the two parameters at the
  perpendicular pair $`u = I \cdot w`, $`a = k \cdot w` for a unit vector $`w`, which for $`k` in
  {lean}`Set.Ioo (0 : ℝ) 1` are the centre and radius of the hyperbolic line through $`k \cdot w`
  perpendicular to the radius through $`w`, and
  {forward}`TauCeti.exists_orthogonalCircleCenter_eq_orthogonalCircleRadius_eq` — every circle
  orthogonal to the unit circle is the circle of a hyperbolic line.
* {forward}`TauCeti.PoincareDisc.exists_range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere` —
  the converse direction in the circular case: every arc
  $`\operatorname{ball}(0, 1) \cap \operatorname{sphere}(c, R)` with $`0 < R` and
  $`\|c\|^2 = R^2 + 1` is traced by a geodesic. The converse for the diameters needs nothing new,
  {forward}`TauCeti.PoincareDisc.range_coe_toUnitDisc_radialGeodesic_eq` being already an equality
  of sets.
* {forward}`TauCeti.PoincareDisc.exists_range_coe_toUnitDisc_geodesicLine_eq_iff` and
  {forward}`TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff` — *the
  classification*: the traces of the geodesics of the Poincaré disc are exactly the Euclidean
  diameters and the arcs of Euclidean circles orthogonal to the unit circle, in the parametrised and
  parametrisation-free readings.

## Generality

Everything is stated for the complex unit disc. The plane-geometry lemmas of the first section ask
nothing of $`a` beyond $`\|a\| < 1` and nothing of $`u` beyond $`\|u\| = 1` — and several of them
ask less: the discriminant identity is homogeneous in $`u` and needs no hypothesis at all, and the
degenerate case needs only $`\|a\| \ne 1`. They are stated for bare complex numbers so that they can
be reused off the {forward_lean (ns := TauCeti.PoincareDisc)}`PoincareDisc` synonym.

## References

* L. V. Ahlfors, _Conformal Invariants_, Ch. 1 (the hyperbolic metric of the disc).
* J. B. Conway, _Functions of One Complex Variable I_ (GTM 11), Ch. III (Moebius transformations
  and circles).
-/

public section

namespace TauCeti

open _root_.Complex Metric Set
open scoped ComplexConjugate

/-! ## The equation of a hyperbolic line in the plane -/

/-- *The geodesic equation is a Euclidean circle equation.* The quantity
$`\operatorname{Im}(\operatorname{conj}(u) \cdot (z - a) \cdot (1 - a \cdot \operatorname{conj}(z)))`,
which cuts out the hyperbolic line through {lean}`a` in direction {lean}`u`, is
$`\operatorname{Im} (B \cdot z) - A \cdot (\|z\|^2 + 1)` for
$`A = \operatorname{Im}(\operatorname{conj}(u) \cdot a)` and
$`B = \operatorname{conj}(u) - u \cdot \operatorname{conj}(a)^2`.

The point of the rearrangement is that the coefficient of $`\|z\|^2` and the constant term are the
same number $`A`. For $`A \ne 0` an equation
$`A \cdot \|z\|^2 - \operatorname{Im} (B \cdot z) + C = 0` describes a circle, and that circle is
orthogonal to the unit circle exactly when $`A = C`, so for $`A \ne 0` the geodesic equation _is_
the equation of such a circle ({forward}`TauCeti.setOf_im_eq_ball_inter_sphere`). For $`A = 0` it is
not a circle equation at all: it is linear, and describes a Euclidean line through the origin
({forward}`TauCeti.setOf_im_eq_ball_inter_setOf_im`). No hypothesis is needed for the rearrangement
itself: this is an identity of real numbers. -/
theorem im_conj_mul_sub_mul_one_sub_mul_conj (u a z : ℂ) :
    (conj u * (z - a) * (1 - a * conj z)).im
      = ((conj u - u * conj a ^ 2) * z).im - (conj u * a).im * (normSq z + 1) := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, pow_two]
  ring

/-- *The discriminant identity behind the radius.* The linear coefficient $`B` and the quadratic
coefficient $`A` of the geodesic equation ({name}`TauCeti.im_conj_mul_sub_mul_one_sub_mul_conj`)
satisfy $`\|B\|^2 - 4 \cdot A^2 = \|u\|^2 \cdot (1 - \|a\|^2)^2`. Both sides are homogeneous of
degree two in {lean}`u`, so no normalisation of {lean}`u` is needed; at $`\|u\| = 1` the right-hand
side is $`(1 - \|a\|^2)^2`.

Completing the square turns the geodesic equation into $`\|z - c\|^2 = \|c\|^2 - 1` with
$`\|c\|^2 = \|B\|^2 / (4 \cdot A^2)`, so this identity is what makes the radius
$`(1 - \|a\|^2) / (2 \cdot |A|)` positive when $`\|u\| = 1` and $`\|a\| < 1`: the circle is a
genuine circle and not a point or the empty set. -/
theorem normSq_sub_mul_conj_sq_sub_four_mul_sq_im (u a : ℂ) :
    normSq (conj u - u * conj a ^ 2) - 4 * (conj u * a).im ^ 2
      = normSq u * (1 - normSq a) ^ 2 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, pow_two]
  ring

/-- Completing the square: with {lean}`c` the centre determined by {lean}`conj c = -I * B / (2 * A)`
and {lean}`R` a radius satisfying the orthogonality relation $`\|c\|^2 = R^2 + 1`, the squared
distance to {lean}`c` is the geodesic equation divided by $`-A`. -/
private lemma mul_normSq_sub_sub_sq {A R : ℝ} {B c : ℂ} (hA : A ≠ 0)
    (hc : conj c = -I * B / ((2 * A : ℝ) : ℂ)) (h1 : normSq c = R ^ 2 + 1) (z : ℂ) :
    A * (normSq (z - c) - R ^ 2) = A * (normSq z + 1) - (B * z).im := by
  have : (2 : ℝ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have hcc : (z * conj c).re = (B * z).im / (2 * A) := by
    rw [hc, ← mul_div_assoc, Complex.div_ofReal_re]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [Complex.normSq_sub, hcc, h1]
  field_simp
  ring

/-! ### The centre and radius of the orthogonal circle -/

/-- The centre parameter {forward_lean}`c = I * conj B / (2 * A)`, with
$`A = \operatorname{Im}(\operatorname{conj}(u) \cdot a)` and
$`B = \operatorname{conj}(u) - u \cdot \operatorname{conj}(a)^2`, read off by completing the square
in the geodesic equation $`\operatorname{Im} (B \cdot z) = A \cdot (\|z\|^2 + 1)` of
{name}`TauCeti.im_conj_mul_sub_mul_one_sub_mul_conj`.

Nothing is asked of {lean}`u` or {lean}`a` here, so on its own this is an algebraic parameter: at
$`A = 0` the division is by zero and the value is $`0`, and $`A \ne 0` alone does not make it the
centre of a genuine circle, since the companion radius {lean}`TauCeti.orthogonalCircleRadius u a`
vanishes at $`\|a\| = 1` and is negative beyond. It is the centre of the Euclidean circle traced by
the hyperbolic line through {lean}`a` in direction {lean}`u` under the hypotheses $`\|u\| = 1`,
$`\|a\| < 1` and $`A \ne 0` of {forward}`TauCeti.setOf_im_eq_ball_inter_sphere`, the last of which
says that that line misses the origin. -/
noncomputable def orthogonalCircleCenter (u a : ℂ) : ℂ :=
  I * conj (conj u - u * conj a ^ 2) / ((2 * (conj u * a).im : ℝ) : ℂ)

/-- The quantity $`R = (1 - \|a\|^2) / (2 \cdot |A|)`, with
$`A = \operatorname{Im}(\operatorname{conj}(u) \cdot a)`, read off by completing the square as in
{name}`TauCeti.orthogonalCircleCenter`.

Nothing is asked of {lean}`u` or {lean}`a` here, so this is a signed algebraic parameter: at
$`A = 0` the division is by zero and the value is $`0`, and for $`A \ne 0` it is negative for
$`\|a\| > 1` (at $`u = 1` and $`a = 2 \cdot I` it is $`-3/4`). Under $`\|a\| < 1` and $`A \ne 0` it
is positive ({forward}`TauCeti.orthogonalCircleRadius_pos`), but it is the radius of the Euclidean
circle traced by the hyperbolic line through {lean}`a` in direction {lean}`u` only once $`\|u\| = 1`
as well ({forward}`TauCeti.setOf_im_eq_ball_inter_sphere`): unlike the centre, $`R` is not invariant
under rescaling {lean}`u`, because $`A` scales with {lean}`u` while the numerator does not. -/
noncomputable def orthogonalCircleRadius (u a : ℂ) : ℝ :=
  (1 - ‖a‖ ^ 2) / (2 * |(conj u * a).im|)

/-- The defining formula for {name}`TauCeti.orthogonalCircleCenter`, so that the advertised
expression is available without unfolding the definition. -/
lemma orthogonalCircleCenter_def (u a : ℂ) :
    orthogonalCircleCenter u a
      = I * conj (conj u - u * conj a ^ 2) / ((2 * (conj u * a).im : ℝ) : ℂ) := by
  rw [orthogonalCircleCenter]

/-- The defining formula for {name}`TauCeti.orthogonalCircleRadius`, so that the advertised
expression is available without unfolding the definition. -/
lemma orthogonalCircleRadius_def (u a : ℂ) :
    orthogonalCircleRadius u a = (1 - ‖a‖ ^ 2) / (2 * |(conj u * a).im|) := by
  rw [orthogonalCircleRadius]

/-- *The radius parameter is positive on the disc, away from the origin.* $`\|a\| < 1` makes the
numerator positive and $`\operatorname{Im}(\operatorname{conj}(u) \cdot a) \ne 0` makes the
denominator positive; no unit direction is needed for that. At $`\|u\| = 1` the second hypothesis
says that the hyperbolic line through {lean}`a` in direction {lean}`u` misses the origin, and
positivity is then what makes the Euclidean set that line traces a genuine circle rather than a
point or the empty set ({forward}`TauCeti.setOf_im_eq_ball_inter_sphere`). -/
lemma orthogonalCircleRadius_pos {u a : ℂ} (ha : ‖a‖ < 1) (hA : (conj u * a).im ≠ 0) :
    0 < orthogonalCircleRadius u a := by
  rw [orthogonalCircleRadius_def]
  have hnum : 0 < 1 - ‖a‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one ha
  have hden : 0 < |(conj u * a).im| := abs_pos.mpr hA
  exact div_pos hnum (by linarith)

/-- *The circle of a hyperbolic line is orthogonal to the unit circle.* The centre
{forward_lean}`c = TauCeti.orthogonalCircleCenter u a` and the parameter
{forward_lean}`R = TauCeti.orthogonalCircleRadius u a` satisfy $`\|c\|^2 = R^2 + 1`. This is
{name}`TauCeti.normSq_sub_mul_conj_sq_sub_four_mul_sq_im` at $`\|u\| = 1`, and as an identity it
needs no bound on $`\|a\|`.

Once $`\|a\| < 1` makes $`R` positive ({name}`TauCeti.orthogonalCircleRadius_pos`), so that the
circle of centre $`c` and radius $`R` is a genuine circle, the relation is Pythagoras for the right
triangle whose legs are the radius $`1` of the unit circle and the radius $`R`, and it then says
precisely that the two circles meet at right angles. -/
lemma norm_orthogonalCircleCenter_sq {u a : ℂ} (hu : ‖u‖ = 1) (hA : (conj u * a).im ≠ 0) :
    ‖orthogonalCircleCenter u a‖ ^ 2 = orthogonalCircleRadius u a ^ 2 + 1 := by
  have hnu : normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  have hkey := normSq_sub_mul_conj_sq_sub_four_mul_sq_im u a
  rw [hnu, one_mul] at hkey
  have hR : orthogonalCircleRadius u a = (1 - normSq a) / (2 * |(conj u * a).im|) := by
    rw [orthogonalCircleRadius_def, Complex.normSq_eq_norm_sq]
  have : (0 : ℝ) < 4 * (conj u * a).im ^ 2 := by positivity
  rw [orthogonalCircleCenter_def, hR, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
    Complex.normSq_mul, Complex.normSq_I, Complex.normSq_conj, Complex.normSq_ofReal, div_pow,
    mul_pow, sq_abs]
  field_simp
  linarith [hkey]

/-- *A hyperbolic line off the origin is an arc of a Euclidean circle orthogonal to the unit
circle.* If $`\|u\| = 1`, $`\|a\| < 1` and the geodesic through {lean}`a` in direction {lean}`u`
misses the origin — which is exactly $`\operatorname{Im}(\operatorname{conj}(u) \cdot a) \ne 0` —
then its plane equation cuts out {forward_lean}`ball 0 1 ∩ sphere c R` for the centre
{forward_lean}`c = TauCeti.orthogonalCircleCenter u a` and the radius
{forward_lean}`R = TauCeti.orthogonalCircleRadius u a`.

That this is a genuine circle, and that it meets the unit circle at right angles, are
{name}`TauCeti.orthogonalCircleRadius_pos` and {name}`TauCeti.norm_orthogonalCircleCenter_sq`. -/
theorem setOf_im_eq_ball_inter_sphere {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (hA : (conj u * a).im ≠ 0) :
    {z : ℂ | ‖z‖ < 1 ∧ (conj u * (z - a) * (1 - a * conj z)).im = 0}
      = ball 0 1 ∩ sphere (orthogonalCircleCenter u a) (orthogonalCircleRadius u a) := by
  have hRpos : 0 < orthogonalCircleRadius u a := orthogonalCircleRadius_pos ha hA
  have hnc : normSq (orthogonalCircleCenter u a) = orthogonalCircleRadius u a ^ 2 + 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact norm_orthogonalCircleCenter_sq hu hA
  have hconjc : conj (orthogonalCircleCenter u a)
      = -I * (conj u - u * conj a ^ 2) / ((2 * (conj u * a).im : ℝ) : ℂ) := by
    rw [orthogonalCircleCenter_def, map_div₀, map_mul, Complex.conj_I, Complex.conj_conj,
      Complex.conj_ofReal]
  ext z
  have hid := mul_normSq_sub_sub_sq hA hconjc hnc z
  have hlink : (conj u * a).im *
      (normSq (z - orthogonalCircleCenter u a) - orthogonalCircleRadius u a ^ 2)
        = -(conj u * (z - a) * (1 - a * conj z)).im := by
    rw [im_conj_mul_sub_mul_one_sub_mul_conj u a z, hid]
    ring
  simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, mem_sphere_iff_norm]
  refine and_congr_right fun _ => ?_
  constructor
  · intro him
    have hzero :
        normSq (z - orthogonalCircleCenter u a) - orthogonalCircleRadius u a ^ 2 = 0 := by
      rw [him, neg_zero] at hlink
      exact (mul_eq_zero.mp hlink).resolve_left hA
    have hsq : ‖z - orthogonalCircleCenter u a‖ ^ 2 = orthogonalCircleRadius u a ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) hRpos.le two_ne_zero).mp hsq
  · intro hdist
    have hsq : normSq (z - orthogonalCircleCenter u a) = orthogonalCircleRadius u a ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hdist]
    rw [hsq, sub_self, mul_zero] at hlink
    linarith [hlink]

/-- *A hyperbolic line through the origin is a Euclidean diameter.* As an equality of sets: if
$`\operatorname{Im}(\operatorname{conj}(u) \cdot a) = 0` — the case excluded in
{name}`TauCeti.setOf_im_eq_ball_inter_sphere` — then the equation cutting out the line through
{lean}`a` in direction {lean}`u` collapses to the reality of $`\operatorname{conj}(u) \cdot z`. The
two equations differ by the scalar factor $`1 - \|a\|^2`, so of {lean}`a` only $`\|a\| \ne 1` is
asked, and of {lean}`u` nothing at all.

The geometric reading needs $`u \ne 0`, which holds for the unit direction {lean}`u` of a geodesic:
then the hypothesis says that {lean}`a` is a real multiple of {lean}`u`, so that the geodesic
through {lean}`a` in direction {lean}`u` is the one through the origin, and the right-hand side is
the Euclidean diameter in direction {lean}`u`. -/
theorem setOf_im_eq_ball_inter_setOf_im {u a : ℂ} (ha : ‖a‖ ≠ 1) (hA : (conj u * a).im = 0) :
    {z : ℂ | ‖z‖ < 1 ∧ (conj u * (z - a) * (1 - a * conj z)).im = 0}
      = ball 0 1 ∩ {z : ℂ | (conj u * z).im = 0} := by
  have hna : (1 : ℝ) - normSq a ≠ 0 := by
    rw [sub_ne_zero, Complex.normSq_eq_norm_sq]
    intro h
    rcases mul_eq_zero.mp (by linear_combination -h : (‖a‖ - 1) * (‖a‖ + 1) = 0) with h1 | h1
    · exact ha (by linarith)
    · linarith [norm_nonneg a]
  -- `conj u * a` is real, so it is its own conjugate `u * conj a`.
  have hsymm : u * conj a = conj u * a := by
    simpa only [map_mul, Complex.conj_conj] using Complex.conj_eq_iff_im.mpr hA
  have hB : conj u - u * conj a ^ 2 = conj u * ((1 - normSq a : ℝ) : ℂ) := by
    have hexp : u * conj a ^ 2 = conj u * (a * conj a) := by
      rw [sq, ← mul_assoc, hsymm, mul_assoc]
    rw [hexp, Complex.mul_conj]
    push_cast
    ring
  ext z
  simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff]
  refine and_congr_right fun _ => ?_
  rw [im_conj_mul_sub_mul_one_sub_mul_conj, hA, zero_mul, sub_zero, hB]
  have hmul : conj u * ((1 - normSq a : ℝ) : ℂ) * z
      = ((1 - normSq a : ℝ) : ℂ) * (conj u * z) := by ring
  rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hna
    · exact h
  · exact fun h => Or.inr h

/-! ### Realising a prescribed orthogonal circle

The lemmas above read off the circle of a given hyperbolic line. This section runs the other way:
it exhibits, for a prescribed circle orthogonal to the unit circle, a base point and a direction
whose circle it is. The base point is the point of the circle nearest the origin and the direction
is perpendicular to the radius through it, so the pair to compute with is $`a = k \cdot w`,
$`u = I \cdot w` for a unit vector $`w` and a real $`k`; that is the normal form the lemmas below
treat. -/

/-- The discriminator $`\operatorname{Im}(\operatorname{conj}(u) \cdot a)` of
{name}`TauCeti.setOf_im_eq_ball_inter_sphere` at the perpendicular pair $`u = I \cdot w`,
$`a = k \cdot w` with $`\|w\| = 1` and {lean}`k` real: it is $`-k`.

Nothing is asked of {lean}`k` beyond being real, so on its own this is an algebraic identity. For
$`|k| < 1`, which is exactly when $`k \cdot w` lies in the open unit disc, it reads geometrically:
the hyperbolic line through $`k \cdot w` perpendicular to the radius through {lean}`w` misses the
origin exactly when $`k \ne 0`. -/
private lemma im_conj_mul_I_mul_mul_ofReal {w : ℂ} (hw : ‖w‖ = 1) (k : ℝ) :
    (conj (I * w) * ((k : ℂ) * w)).im = -k := by
  have hcw : conj w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have h : conj (I * w) * ((k : ℂ) * w) = -((k : ℂ) * I) := by
    rw [map_mul, Complex.conj_I]
    linear_combination (-I * (k : ℂ)) * hcw
  rw [h, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- *The centre parameter at the perpendicular pair.* For a unit {lean}`w` and any real {lean}`k`,
the centre parameter of $`u = I \cdot w`, $`a = k \cdot w` is $`((1 + k^2) / (2 \cdot k)) \cdot w`,
again on the radius through {lean}`w`.

As at {name}`TauCeti.orthogonalCircleCenter` itself, nothing is asked of {lean}`k`, so on its own
this is an algebraic computation: at $`k = 0` the two sides are the two divisions by zero, both
$`0`. It is exactly for $`0 < |k| < 1` that $`k \cdot w` lies in the open unit disc away from the
origin, and for $`0 < k < 1` the value is the centre of the Euclidean circle traced by the
hyperbolic line through $`k \cdot w` in the direction $`I \cdot w` perpendicular to the radius
through {lean}`w`. That reading, together with
{forward}`TauCeti.orthogonalCircleRadius_I_mul_ofReal_mul`, is the computation that makes every
circle orthogonal to the unit circle a hyperbolic line: as {lean}`k` ranges over {lean}`Ioo 0 1` the
centre sweeps out the whole ray beyond the unit circle. -/
@[simp]
lemma orthogonalCircleCenter_I_mul_ofReal_mul {w : ℂ} (hw : ‖w‖ = 1) (k : ℝ) :
    orthogonalCircleCenter (I * w) ((k : ℂ) * w) = (((1 + k ^ 2) / (2 * k) : ℝ) : ℂ) * w := by
  have hcw : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have hB : conj (I * w) - I * w * conj ((k : ℂ) * w) ^ 2
      = -(I * conj w) * (1 + (k : ℂ) ^ 2) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_pow]
    linear_combination (-I * (k : ℂ) ^ 2 * conj w) * hcw
  have hconjB : conj (conj (I * w) - I * w * conj ((k : ℂ) * w) ^ 2)
      = I * w * (1 + (k : ℂ) ^ 2) := by
    rw [hB]
    simp only [map_mul, map_neg, map_add, map_one, map_pow, Complex.conj_I, Complex.conj_conj,
      Complex.conj_ofReal]
    ring
  have hII : I * (I * w * (1 + (k : ℂ) ^ 2)) = -(w * (1 + (k : ℂ) ^ 2)) := by
    linear_combination (w * (1 + (k : ℂ) ^ 2)) * Complex.I_mul_I
  rw [orthogonalCircleCenter_def, im_conj_mul_I_mul_mul_ofReal hw, hconjB, hII]
  push_cast
  ring

/-- *The radius parameter at the perpendicular pair.* The companion of
{name}`TauCeti.orthogonalCircleCenter_I_mul_ofReal_mul`: for a unit {lean}`w` and any real
{lean}`k`, the radius parameter of $`u = I \cdot w`, $`a = k \cdot w` is
$`(1 - k^2) / (2 \cdot |k|)`. Unlike the centre, which is a signed expression in
$`\operatorname{Im}(\operatorname{conj}(u) \cdot a)`, the radius divides by
$`2 \cdot |\operatorname{Im}(\operatorname{conj}(u) \cdot a)| = 2 \cdot |k|`, whence the absolute
value; for $`0 < k` it reads $`(1 - k^2) / (2 \cdot k)`, and at $`k = 0` both sides are the division
by zero, $`0`.

Positivity of the value is the further information $`0 < |k| < 1`, that is, that $`k \cdot w` lies
in the open disc away from the origin; at $`k = 0` the value is $`0` and for $`|k| > 1` it is
negative, so neither describes a circle. It is under $`0 < k < 1` that this is the radius of the
Euclidean circle traced by the hyperbolic line through $`k \cdot w` in the direction $`I \cdot w`.
-/
@[simp]
lemma orthogonalCircleRadius_I_mul_ofReal_mul {w : ℂ} (hw : ‖w‖ = 1) (k : ℝ) :
    orthogonalCircleRadius (I * w) ((k : ℂ) * w) = (1 - k ^ 2) / (2 * |k|) := by
  have hnorm : ‖(k : ℂ) * w‖ = |k| := by
    rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs]
  rw [orthogonalCircleRadius_def, im_conj_mul_I_mul_mul_ofReal hw, hnorm, abs_neg, sq_abs]

/-- *Every circle orthogonal to the unit circle is the circle of a hyperbolic line.* Given a
Euclidean circle of centre {lean}`c` and positive radius {lean}`R` meeting the unit circle at right
angles — the relation $`\|c\|^2 = R^2 + 1` of {name}`TauCeti.norm_orthogonalCircleCenter_sq` — there
are a base point $`a` in the open unit disc and a unit direction $`u` missing the origin whose
hyperbolic line has exactly that centre and radius.

The witnesses are $`a = k \cdot w` and $`u = I \cdot w`, where $`w = c / \|c\|` is the direction of
the centre and $`k = \|c\| - R` is the distance from the origin to the near point of the circle: the
orthogonality relation makes $`k` the reciprocal of $`\|c\| + R`, hence a point of {lean}`Ioo 0 1`,
and the two computations {name}`TauCeti.orthogonalCircleCenter_I_mul_ofReal_mul` and
{name}`TauCeti.orthogonalCircleRadius_I_mul_ofReal_mul` then return {lean}`c` and {lean}`R` on the
nose. -/
theorem exists_orthogonalCircleCenter_eq_orthogonalCircleRadius_eq {c : ℂ} {R : ℝ} (hR : 0 < R)
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) :
    ∃ u a : ℂ, ‖u‖ = 1 ∧ ‖a‖ < 1 ∧ (conj u * a).im ≠ 0 ∧
      orthogonalCircleCenter u a = c ∧ orthogonalCircleRadius u a = R := by
  have hc1 : 1 < ‖c‖ := by nlinarith [norm_nonneg c]
  have hc0 : (‖c‖ : ℝ) ≠ 0 := by linarith
  set k : ℝ := ‖c‖ - R with hkdef
  have hk0 : 0 < k := by rw [hkdef]; nlinarith [norm_nonneg c]
  have hk1 : k < 1 := by rw [hkdef]; nlinarith
  set w : ℂ := c / (‖c‖ : ℂ) with hwdef
  have hcne : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
  have hw : ‖w‖ = 1 := by
    rw [hwdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c),
      div_self hc0]
  refine ⟨I * w, (k : ℂ) * w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_I, hw, one_mul]
  · rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs, abs_of_pos hk0]
    exact hk1
  · rw [im_conj_mul_I_mul_mul_ofReal hw]
    exact neg_ne_zero.mpr hk0.ne'
  · rw [orthogonalCircleCenter_I_mul_ofReal_mul hw, hwdef]
    have hcen : (1 + k ^ 2) / (2 * k) = ‖c‖ := by
      have h : 1 + k ^ 2 = 2 * ‖c‖ * k := by rw [hkdef]; linear_combination -horth
      rw [h]
      field_simp
    rw [hcen]
    field_simp
  · rw [orthogonalCircleRadius_I_mul_ofReal_mul hw, abs_of_pos hk0]
    have h : 1 - k ^ 2 = 2 * R * k := by rw [hkdef]; linear_combination -horth
    rw [h]
    field_simp

/-! ## The geodesics of the Poincaré disc -/

namespace PoincareDisc

/-- The imaginary part of a quotient vanishes exactly when it does after clearing the
denominator. -/
private lemma im_div_eq_zero_iff {w v : ℂ} (hv : v ≠ 0) :
    (w / v).im = 0 ↔ (w * conj v).im = 0 := by
  have hnv : normSq v ≠ 0 := fun h => hv (Complex.normSq_eq_zero.mp h)
  rw [Complex.div_im_eq_im_mul_conj_div_normSq, div_eq_zero_iff]
  simp [hnv]

/-- *The equation of a geodesic through the origin.* A point {lean}`z` of the Poincaré disc lies on
the radial geodesic in direction {lean}`u` exactly when $`\operatorname{conj}(u) \cdot z` is real,
that is, when {lean}`z` lies on the Euclidean diameter in direction {lean}`u`. -/
theorem mem_range_radialGeodesic_iff (u : Circle) (z : PoincareDisc) :
    z ∈ Set.range (radialGeodesic u) ↔ (conj (u : ℂ) * (toUnitDisc z : ℂ)).im = 0 := by
  have huu := Circle.coe_mul_conj u
  constructor
  · rintro ⟨t, rfl⟩
    rw [coe_radialGeodesic]
    have h : conj (u : ℂ) * ((u : ℂ) * (Real.tanh t : ℂ)) = ((Real.tanh t : ℝ) : ℂ) := by
      calc conj (u : ℂ) * ((u : ℂ) * (Real.tanh t : ℂ))
          = ((u : ℂ) * conj (u : ℂ)) * (Real.tanh t : ℂ) := by ring
        _ = ((Real.tanh t : ℝ) : ℂ) := by rw [huu, one_mul]
    rw [h, Complex.ofReal_im]
  · intro h
    let s : ℝ := (conj (u : ℂ) * (toUnitDisc z : ℂ)).re
    have hus : conj (u : ℂ) * (toUnitDisc z : ℂ) = (s : ℂ) := Complex.ext rfl (by simpa using h)
    have hzu : (toUnitDisc z : ℂ) = (u : ℂ) * (s : ℂ) := by
      calc (toUnitDisc z : ℂ) = (u : ℂ) * conj (u : ℂ) * (toUnitDisc z : ℂ) := by
            rw [huu, one_mul]
        _ = (u : ℂ) * (conj (u : ℂ) * (toUnitDisc z : ℂ)) := by ring
        _ = (u : ℂ) * (s : ℂ) := by rw [hus]
    have hsn : |s| = ‖(toUnitDisc z : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hus, norm_mul, norm_conj, Circle.norm_coe,
        one_mul]
    have hs1 : |s| < 1 := hsn ▸ (toUnitDisc z).norm_lt_one
    obtain ⟨t, -, ht⟩ := Real.tanh_surjOn (Set.mem_Ioo.mpr (abs_lt.mp hs1))
    refine ⟨t, toUnitDisc.injective (Complex.UnitDisc.coe_injective ?_)⟩
    rw [coe_radialGeodesic, ht, hzu]

/-- *The equation of a geodesic line.* A point {lean}`z` of the Poincaré disc lies on the geodesic
line through {lean}`a` in direction {lean}`u` exactly when
$`\operatorname{Im}(\operatorname{conj}(u) \cdot (z - a) \cdot (1 - a \cdot \operatorname{conj}(z))) = 0`.

The Moebius isometry sending {lean}`a` to the origin straightens the geodesic into the radial one
({name}`TauCeti.PoincareDisc.unitDiscMoebiusIsometryEquiv_geodesicLine`), where
{name}`TauCeti.PoincareDisc.mem_range_radialGeodesic_iff` applies; clearing the Moebius denominator,
which is nonzero on the disc, gives the polynomial form. -/
theorem mem_range_geodesicLine_iff (a : PoincareDisc) (u : Circle) (z : PoincareDisc) :
    z ∈ Set.range (geodesicLine a u) ↔
      (conj (u : ℂ) * ((toUnitDisc z : ℂ) - (toUnitDisc a : ℂ)) *
        (1 - (toUnitDisc a : ℂ) * conj (toUnitDisc z : ℂ))).im = 0 := by
  have hmem : z ∈ Set.range (geodesicLine a u) ↔
      unitDiscMoebiusIsometryEquiv (toUnitDisc a) z ∈ Set.range (radialGeodesic u) := by
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by rw [unitDiscMoebiusIsometryEquiv_geodesicLine]⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [geodesicLine_def, ht, IsometryEquiv.symm_apply_apply]⟩
  have hne : 1 - conj (toUnitDisc a : ℂ) * (toUnitDisc z : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_unitDisc (toUnitDisc z) (toUnitDisc a)
  have hconj : conj (1 - conj (toUnitDisc a : ℂ) * (toUnitDisc z : ℂ))
      = 1 - (toUnitDisc a : ℂ) * conj (toUnitDisc z : ℂ) := by
    rw [map_sub, map_one, map_mul, Complex.conj_conj]
  rw [hmem, mem_range_radialGeodesic_iff, unitDiscMoebiusIsometryEquiv_apply,
    toUnitDisc_toPoincare, coe_unitDiscMoebius, ← mul_div_assoc, im_div_eq_zero_iff hne, hconj]

/-- *The geodesic line through {lean}`a` in direction {lean}`u` passes through the origin exactly
when $`\operatorname{Im}(\operatorname{conj}(u) \cdot a) = 0`.* This is
{name}`TauCeti.PoincareDisc.mem_range_geodesicLine_iff` read at the origin, and it is what makes
$`\operatorname{Im}(\operatorname{conj}(u) \cdot a)` the geometric discriminator of the case split
below: the vanishing of that number is not an algebraic accident but says that the geodesic contains
the origin, which is exactly when it traces a Euclidean diameter rather than an arc of a circle. -/
theorem toPoincare_zero_mem_range_geodesicLine_iff (a : PoincareDisc) (u : Circle) :
    Complex.UnitDisc.toPoincare 0 ∈ Set.range (geodesicLine a u) ↔
      (conj (u : ℂ) * (toUnitDisc a : ℂ)).im = 0 := by
  rw [mem_range_geodesicLine_iff, toUnitDisc_toPoincare, Complex.UnitDisc.coe_zero, zero_sub,
    map_zero, mul_zero, sub_zero, mul_one, mul_neg, Complex.neg_im, neg_eq_zero]

/-- The plane description of the geodesic line through {lean}`a` in direction {lean}`u`: it traces
the set of points of the open unit disc satisfying the geodesic equation. -/
theorem range_coe_toUnitDisc_geodesicLine_eq (a : PoincareDisc) (u : Circle) :
    Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ))
      = {z : ℂ | ‖z‖ < 1 ∧ (conj (u : ℂ) * (z - (toUnitDisc a : ℂ)) *
          (1 - (toUnitDisc a : ℂ) * conj z)).im = 0} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(toUnitDisc (geodesicLine a u t)).norm_lt_one,
      (mem_range_geodesicLine_iff a u (geodesicLine a u t)).mp ⟨t, rfl⟩⟩
  · rintro ⟨hz, him⟩
    obtain ⟨t, ht⟩ := (mem_range_geodesicLine_iff a u
      (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk z hz))).mpr (by simpa using him)
    exact ⟨t, by simp [ht]⟩

/-- *A geodesic line missing the origin traces an arc of a Euclidean circle orthogonal to the unit
circle.* If $`\operatorname{Im}(\operatorname{conj}(u) \cdot a) \ne 0` — which by
{name}`TauCeti.PoincareDisc.toPoincare_zero_mem_range_geodesicLine_iff` says that the line misses
the origin — the geodesic line of the Poincaré disc through {lean}`a` in direction {lean}`u` sweeps
out {forward_lean}`ball 0 1 ∩ sphere c R` for the Euclidean circle of centre
{name}`TauCeti.orthogonalCircleCenter` and radius {name}`TauCeti.orthogonalCircleRadius`, whose
radius is positive ({name}`TauCeti.orthogonalCircleRadius_pos`) and which satisfies
$`\|c\|^2 = R^2 + 1` ({name}`TauCeti.norm_orthogonalCircleCenter_sq`), the Pythagorean relation
expressing that it meets the unit circle at right angles.

This is the classical picture of the Poincaré disc, and it is
{name}`TauCeti.setOf_im_eq_ball_inter_sphere` read through
{name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq`. -/
theorem range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere (a : PoincareDisc) (u : Circle)
    (hA : (conj (u : ℂ) * (toUnitDisc a : ℂ)).im ≠ 0) :
    Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ))
      = ball 0 1 ∩ sphere (orthogonalCircleCenter (u : ℂ) (toUnitDisc a : ℂ))
          (orthogonalCircleRadius (u : ℂ) (toUnitDisc a : ℂ)) := by
  rw [range_coe_toUnitDisc_geodesicLine_eq,
    setOf_im_eq_ball_inter_sphere (Circle.norm_coe u) (toUnitDisc a).norm_lt_one hA]

/-- *A geodesic line through the origin traces a Euclidean diameter.* The complementary case of
{name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere`: when
$`\operatorname{Im}(\operatorname{conj}(u) \cdot a) = 0` — which by
{name}`TauCeti.PoincareDisc.toPoincare_zero_mem_range_geodesicLine_iff` says that the line passes
through the origin — the base point {lean}`a` is a real multiple of the direction {lean}`u`, so the
geodesic line through {lean}`a` is the radial one and traces the Euclidean diameter in direction
{lean}`u`. -/
theorem range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im (a : PoincareDisc) (u : Circle)
    (hA : (conj (u : ℂ) * (toUnitDisc a : ℂ)).im = 0) :
    Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ))
      = ball 0 1 ∩ {z : ℂ | (conj (u : ℂ) * z).im = 0} := by
  rw [range_coe_toUnitDisc_geodesicLine_eq,
    setOf_im_eq_ball_inter_setOf_im (toUnitDisc a).norm_lt_one.ne hA]

/-- *A geodesic through the origin traces a Euclidean diameter.* The radial geodesic in direction
{lean}`u` sweeps out exactly the intersection of the open unit disc with the Euclidean line through
the origin in direction {lean}`u`.

This is {name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im` at the
base point $`0`, where the geodesic line is the radial one
({name}`TauCeti.PoincareDisc.geodesicLine_toPoincare_zero`). -/
theorem range_coe_toUnitDisc_radialGeodesic_eq (u : Circle) :
    Set.range (fun t : ℝ => ((toUnitDisc (radialGeodesic u t) : Complex.UnitDisc) : ℂ))
      = ball 0 1 ∩ {z : ℂ | (conj (u : ℂ) * z).im = 0} := by
  rw [← geodesicLine_toPoincare_zero u]
  exact range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im _ u (by simp)

/-- *The geodesics of the Poincaré disc, in Euclidean terms.* Every geodesic line of the
Poincaré disc traces either the intersection of the open unit disc with a Euclidean line through
the origin, or its intersection with a Euclidean circle orthogonal to the unit circle
($`\|c\|^2 = R^2 + 1`). Which of the two happens is decided by whether the line passes through
the origin, that being the content of
{name}`TauCeti.PoincareDisc.toPoincare_zero_mem_range_geodesicLine_iff` for the discriminator
$`\operatorname{Im}(\operatorname{conj}(u) \cdot a)` of the case split.

This is the two cases
{name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im` and
{name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere` put together;
the individual statements say which case occurs and, in the circular case, what the centre and
radius are. The implication runs from the geodesic to the Euclidean set it traces; the converse is
{forward}`TauCeti.PoincareDisc.exists_range_coe_toUnitDisc_geodesicLine_eq_iff`, which packages the
two directions into a description of the geodesics. -/
theorem range_coe_toUnitDisc_geodesicLine_eq_ball_inter_or (a : PoincareDisc) (u : Circle) :
    (∃ v : ℂ, ‖v‖ = 1 ∧
        Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ))
          = ball 0 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
      ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
        Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ))
          = ball 0 1 ∩ sphere c R := by
  rcases eq_or_ne (conj (u : ℂ) * (toUnitDisc a : ℂ)).im 0 with hA | hA
  · exact Or.inl ⟨conj (u : ℂ), by rw [norm_conj, Circle.norm_coe],
      range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im a u hA⟩
  · exact Or.inr ⟨_, _, orthogonalCircleRadius_pos (toUnitDisc a).norm_lt_one hA,
      norm_orthogonalCircleCenter_sq (Circle.norm_coe u) hA,
      range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere a u hA⟩

/-- *Every geodesic of the Poincaré disc is a Euclidean diameter or an arc of a Euclidean circle
orthogonal to the unit circle.* Any isometric embedding {lean}`γ : ℝ → PoincareDisc` — which by
{name}`TauCeti.PoincareDisc.existsUnique_eq_geodesicLine` is a
{name}`TauCeti.PoincareDisc.geodesicLine`, with no hypothesis on where it starts — traces either the
intersection of the open unit disc with a Euclidean line through the origin, or its intersection
with a Euclidean circle satisfying the orthogonality relation $`\|c\|^2 = R^2 + 1`.

This is the classical picture of the Poincaré disc, and it is
{name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_or` freed of the
parametrisation: nothing here refers to {name}`geodesicLine`, only to being a geodesic line. It runs
in one direction only, from a geodesic to the Euclidean set it traces; that every such diameter or
orthogonal circular arc is in turn traced by a geodesic is the converse half of
{forward}`TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff`. -/
theorem range_coe_toUnitDisc_eq_ball_inter_or_of_isometry {γ : ℝ → PoincareDisc}
    (hγ : Isometry γ) :
    (∃ v : ℂ, ‖v‖ = 1 ∧
        Set.range (fun t : ℝ => ((toUnitDisc (γ t) : Complex.UnitDisc) : ℂ))
          = ball 0 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
      ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
        Set.range (fun t : ℝ => ((toUnitDisc (γ t) : Complex.UnitDisc) : ℂ))
          = ball 0 1 ∩ sphere c R := by
  obtain ⟨u, hu, -⟩ := existsUnique_eq_geodesicLine hγ
  rw [hu]
  exact range_coe_toUnitDisc_geodesicLine_eq_ball_inter_or (γ 0) u

/-! ### The converse: every such Euclidean set is a geodesic -/

/-- *Every arc of a Euclidean circle orthogonal to the unit circle is traced by a geodesic.* This is
the converse of {name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere`:
a Euclidean circle of positive radius {lean}`R` and centre {lean}`c` subject to the orthogonality
relation $`\|c\|^2 = R^2 + 1` meets the open unit disc in the trace of a geodesic line of the
Poincaré disc.

The base point and direction are supplied by
{name}`TauCeti.exists_orthogonalCircleCenter_eq_orthogonalCircleRadius_eq`: the base point is the
point of the circle nearest the origin and the direction is perpendicular to the radius through it.
-/
theorem exists_range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere {c : ℂ} {R : ℝ} (hR : 0 < R)
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) :
    ∃ (a : PoincareDisc) (u : Circle),
      Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ))
        = ball 0 1 ∩ sphere c R := by
  obtain ⟨u₀, a₀, hu₀, ha₀, hA, hcen, hrad⟩ :=
    exists_orthogonalCircleCenter_eq_orthogonalCircleRadius_eq hR horth
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = u₀ :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 hu₀⟩, rfl⟩
  refine ⟨Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk a₀ ha₀), u, ?_⟩
  have hacoe :
      (toUnitDisc (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk a₀ ha₀)) : ℂ) = a₀ := by
    rw [toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk]
  rw [range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere _ u (by rw [hacoe, hu]; exact hA),
    hacoe, hu, hcen, hrad]

/-- *The geodesics of the Poincaré disc are exactly the Euclidean diameters and the arcs of
Euclidean circles orthogonal to the unit circle.* A subset of the plane is the trace of a
geodesic line of the Poincaré disc if and only if it is the intersection of the open unit disc
with a Euclidean line through the origin or with a Euclidean circle of positive radius satisfying
$`\|c\|^2 = R^2 + 1`.

The forward implication is
{name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_or`, which also says
which of the two cases occurs and, in the circular case, computes the centre and radius. Backwards,
the circular case is
{name}`TauCeti.PoincareDisc.exists_range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere`, while
the diameter case is {name}`TauCeti.PoincareDisc.range_coe_toUnitDisc_radialGeodesic_eq`, which is
already an equality of sets: all that the proof adds there is the direction realising a prescribed
line, $`\operatorname{conj}(v)` rather than $`v`, the conjugation coming from the
$`\operatorname{conj}(u) \cdot z` in which the equation of the radial geodesic is written. -/
theorem exists_range_coe_toUnitDisc_geodesicLine_eq_iff {S : Set ℂ} :
    (∃ (a : PoincareDisc) (u : Circle),
        Set.range (fun t : ℝ => ((toUnitDisc (geodesicLine a u t) : Complex.UnitDisc) : ℂ)) = S) ↔
      (∃ v : ℂ, ‖v‖ = 1 ∧ S = ball 0 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
        ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧ S = ball 0 1 ∩ sphere c R := by
  constructor
  · rintro ⟨a, u, rfl⟩
    rcases range_coe_toUnitDisc_geodesicLine_eq_ball_inter_or a u with
      ⟨v, hv, hS⟩ | ⟨c, R, hR, horth, hS⟩
    · exact Or.inl ⟨v, hv, hS⟩
    · exact Or.inr ⟨c, R, hR, horth, hS⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨c, R, hR, horth, rfl⟩)
    · obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = conj v :=
        ⟨⟨_, mem_sphere_zero_iff_norm.2 (by rw [norm_conj, hv])⟩, rfl⟩
      exact ⟨Complex.UnitDisc.toPoincare 0, u, by
        rw [geodesicLine_toPoincare_zero, range_coe_toUnitDisc_radialGeodesic_eq, hu,
          Complex.conj_conj]⟩
    · exact exists_range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere hR horth

/-- *The geodesics of the Poincaré disc, parametrisation-free.* A subset of the plane is traced by
_some_ isometric embedding of the real line into the Poincaré disc — a geodesic, with no reference
to {name}`TauCeti.PoincareDisc.geodesicLine` — exactly when it is the intersection of the open unit
disc with a Euclidean line through the origin or with a Euclidean circle orthogonal to the unit
circle.

This is {name}`TauCeti.PoincareDisc.exists_range_coe_toUnitDisc_geodesicLine_eq_iff` freed of the
parametrisation, the two readings agreeing because every isometric embedding of the line is a
{name}`geodesicLine` ({name}`TauCeti.PoincareDisc.existsUnique_eq_geodesicLine`) and every
{name}`geodesicLine` is an isometric embedding ({name}`TauCeti.PoincareDisc.isometry_geodesicLine`).
-/
theorem exists_isometry_range_coe_toUnitDisc_eq_iff {S : Set ℂ} :
    (∃ γ : ℝ → PoincareDisc, Isometry γ ∧
        Set.range (fun t : ℝ => ((toUnitDisc (γ t) : Complex.UnitDisc) : ℂ)) = S) ↔
      (∃ v : ℂ, ‖v‖ = 1 ∧ S = ball 0 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
        ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧ S = ball 0 1 ∩ sphere c R := by
  rw [← exists_range_coe_toUnitDisc_geodesicLine_eq_iff]
  constructor
  · rintro ⟨γ, hγ, hS⟩
    obtain ⟨u, hu, -⟩ := existsUnique_eq_geodesicLine hγ
    exact ⟨γ 0, u, by rw [← hu]; exact hS⟩
  · rintro ⟨a, u, rfl⟩
    exact ⟨geodesicLine a u, isometry_geodesicLine a u, rfl⟩

end PoincareDisc

end TauCeti
