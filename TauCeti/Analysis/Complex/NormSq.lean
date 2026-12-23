/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Circles centred on the real line

For two real points $`c_1`, $`c_2` of the complex plane, the difference of the two power functions
$`|z - c|^2 - |C - c|^2` is affine in the real part of $`z` and vanishes when
$`\operatorname{re}(z) = \operatorname{re}(C)`
({forward}`Complex.normSq_sub_ofReal_sub_normSq_sub_ofReal`). Hence the radical axis of two circles
centred on the real line, the set of points with the same power with respect to both, is a vertical
line when the centres are distinct, and it contains every intersection point of the two circles.
This file also records on which side of a second circle the points of such a circle lie, and that a
real point of a circle centred at a real point $`m` lies on the sphere of the same centre and radius
in $`\mathbb{R}` ({forward}`Real.mem_sphere_of_normSq_sub_eq`). Finally, it expresses the square of
the extended norm $`\|w\|_e` through {forward_lean (ns := Complex)}`normSq`
({forward}`Complex.eNorm_sq_eq_ofReal_normSq`), and its fourth power as the square of that
({forward}`Complex.eNorm_pow_four_eq_ofReal_normSq_sq`), and records that a nonnegative real number
$`r` has extended norm {forward_lean}`ENNReal.ofReal r` in $`\mathbb{C}`
({forward}`Complex.eNorm_of_nonneg`). It also writes the inverse of $`x \pm y i` in coordinates,
with denominator $`\operatorname{normSq}(x \pm y(i)) = x^2 + y^2`
({forward}`Complex.inv_ofReal_add_ofReal_mul_I`, {forward}`Complex.inv_ofReal_sub_ofReal_mul_I`).
Under a ring homomorphism to $`\mathbb{C}`, a square root of an integer $`D` has norm $`\sqrt{|}D|`
({forward}`RingHom.norm_apply_eq_sqrt_abs_of_sq_eq_intCast`).

## Main results

* {forward}`RingHom.norm_apply_eq_sqrt_abs_of_sq_eq_intCast`: under a ring homomorphism to
  $`\mathbb{C}`, a square root of an integer $`D` has norm $`\sqrt{|}D|`.
* {forward}`Complex.sq_norm_add_mul_conj`: the squared norm of
  $`z + \mu \cdot \operatorname{conj}(z)` in real coordinates.
* {forward}`Complex.norm_add_ofReal_sq`: the squared norm of a real translate, from
  {name}`Complex.normSq_add`.
* {forward}`Complex.normSq_sub_ofReal`: the squared distance to a real point, in coordinates.
* {forward}`Complex.sub_mul_sub_conj`: the monic quadratic with roots $`r` and
  $`\operatorname{conj}(r)` is $`w^2 - 2 (re(r)) w + \operatorname{normSq}(r)`, with real
  coefficients.
* {forward}`Complex.sq_norm_eq_of_sub_ofReal_sq_eq`: if $`(z - m)^2 = r` with $`m` real and
  $`r \le 0`, then $`\|z\|^2 = m^2 - r`.
* {forward}`Complex.inv_ofReal_add_ofReal_mul_I`, {forward}`Complex.inv_ofReal_sub_ofReal_mul_I`:
  the inverse of $`x \pm y i` in coordinates, $`x / (x^2 + y^2) \mp (y / (x^2 + y^2)) i`.
* {forward}`Complex.one_lt_norm_div_sub_one_iff`: the modulus of $`z / (z - 1)` exceeds one
  precisely to the right of the line {forward_lean (ns := Complex)}`re z = 1 / 2`, except at the
  pole.
* {forward}`TauCeti.setOf_norm_lt_and_norm_div_sub_one_lt`: a disc intersected with a bound on
  $`\|z / (z - 1)\|` is a disc intersected with an Apollonius region.
* {forward}`Complex.norm_div_sub_one_lt_one_of_re_lt_half`: the corresponding bound in the left
  half-plane.
* {forward}`Real.norm_div_sub_one_lt_one_of_lt_half`: the same bound for a real argument.
* {forward}`Complex.normSq_sub_ofReal_sub_normSq_sub_ofReal`: the radical-line identity.
* {forward}`Complex.norm_sq_add_I_mul_div_sqrt_two`: the squared norm of a normalized complex pair.
* {forward}`Complex.lt_normSq_sub_of_le_normSq_sub`: if the second of two circles has its centre to
  the right of the first, and the power of $`a` with respect to the first is at most that with
  respect to the second, the points on or outside the first circle to the left of $`a` lie strictly
  outside the second.
* {forward}`Complex.lt_normSq_sub_of_le_normSq_sub_of_sub_lt_sub`: the same, with the order of the
  centres witnessed by a point to the left of $`a` at which the power with respect to the second
  circle minus that with respect to the first is larger than at $`a`.
* {forward}`Complex.le_normSq_sub_of_le_normSq_sub`: points on or outside one circle, between two of
  its points that lie on or outside a second circle, lie on or outside the second circle.
* {forward}`Complex.norm_one_add_sq_div_sq_of_norm_eq`: on the circle $`\|z\| = R`,
  $`\|1 + z^2 / R^2\|` is $`2 |\operatorname{re}(z)| / R`.
* {forward}`Complex.sqrt_sq_add_sq_le_norm_add_mul_I`: a lower bound from a nonnegative
  real-coordinate margin at a fixed imaginary height.
* {forward}`Complex.norm_le_norm_of_im_eq_of_abs_re_le`: at a fixed imaginary part, the norm
  increases with the absolute value of the real part.
* {forward}`Complex.eNorm_sq_eq_ofReal_normSq`:
  {forward_lean (ns := Complex)}`‖w‖ₑ ^ 2 = ENNReal.ofReal (normSq w)`.
* {forward}`Complex.eNorm_pow_four_eq_ofReal_normSq_sq`:
  {forward_lean (ns := Complex)}`‖w‖ₑ ^ 4 = ENNReal.ofReal (normSq w) ^ 2`.
* {forward}`Complex.eNorm_of_nonneg`:
  {forward_lean (ns := Complex)}`‖((r : ℝ) : ℂ)‖ₑ = ENNReal.ofReal r` for $`0 \le r`.
-/

public section

namespace Complex

/-- The squared norm of a complex number with real part {lean}`x` and imaginary part {lean}`y`,
divided by $`\sqrt{2}`, is $`(x^2 + y^2) / 2`. -/
theorem norm_sq_add_I_mul_div_sqrt_two (x y : ℝ) :
    ‖((x : ℂ) + I * y) / (Real.sqrt 2 : ℝ)‖ ^ 2 = (x ^ 2 + y ^ 2) / 2 := by
  rw [Complex.sq_norm, map_div₀, normSq_ofReal, mul_comm I,
    normSq_add_mul_I, Real.mul_self_sqrt (by norm_num)]

open scoped ComplexConjugate in
/-- Expand the squared norm of {lean}`z + μ * conj z` in real coordinates. -/
theorem sq_norm_add_mul_conj (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- The squared norm of $`z + t` for a complex number {lean}`z` and real {lean}`t`. -/
theorem norm_add_ofReal_sq (z : ℂ) (t : ℝ) :
    ‖z + (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 + 2 * t * z.re := by
  calc
    ‖z + (t : ℂ)‖ ^ 2 = normSq ((t : ℂ) + z) := by rw [add_comm z, Complex.sq_norm]
    _ = _ := by
      rw [normSq_add, normSq_ofReal, re_ofReal_mul, conj_re, normSq_eq_norm_sq]
      ring

/-- The squared distance from {lean}`z` to a real point {lean}`c`, in coordinates. -/
theorem normSq_sub_ofReal (z : ℂ) (c : ℝ) : normSq (z - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
  simp [normSq_apply, sq]

/-- The squared distance from {lean}`z` to a natural-number point on the real axis, in coordinates.
-/
theorem normSq_sub_natCast (z : ℂ) (c : ℕ) :
    normSq (z - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [← ofReal_natCast, normSq_sub_ofReal]

/-- The monic quadratic with roots {lean}`r` and $`\operatorname{conj}(r)` has real coefficients:
$`(w - r)(w - \operatorname{conj}(r)) = w^2 - 2 (re(r)) w + \operatorname{normSq}(r)`. -/
theorem sub_mul_sub_conj (w r : ℂ) :
    (w - r) * (w - (starRingEnd ℂ) r) = w ^ 2 - 2 * (r.re : ℂ) * w + (normSq r : ℂ) := by
  have h := add_conj r
  push_cast at h
  linear_combination (-w) * h + mul_conj r

/-- If $`(z - m)^2 = r` for real {lean}`m` and $`r \le 0`, then {lean}`z` lies on the vertical line
through {lean}`m`, so $`\|z\|^2 = m^2 - r`. -/
theorem sq_norm_eq_of_sub_ofReal_sq_eq {z : ℂ} {m r : ℝ} (hr : r ≤ 0)
    (h : (z - m) ^ 2 = r) : ‖z‖ ^ 2 = m ^ 2 - r := by
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at hre him
  -- `z - m` is purely imaginary, since its square is a nonpositive real number.
  have h0 : z.re - m = 0 := by
    by_contra hne
    have : z.im = 0 := (mul_eq_zero.mp (by linarith : (z.re - m) * z.im = 0)).resolve_left hne
    rw [this] at hre
    nlinarith [lt_of_le_of_ne (sq_nonneg (z.re - m)) (pow_ne_zero 2 hne).symm]
  rw [Complex.sq_norm, normSq_apply, show z.re = m by linarith]
  rw [show z.re = m by linarith] at hre
  nlinarith

/-- The inverse of $`x + y i` in coordinates:
$`(x + y i)^{-1} = x / (x^2 + y^2) - (y / (x^2 + y^2)) i`. -/
theorem inv_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) + y * I)⁻¹ =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
  rw [inv_def, normSq_add_mul_I]
  simp only [map_add, conj_ofReal, map_mul, conj_I]
  push_cast
  ring

/-- The inverse of $`x - y i` in coordinates:
$`(x - y i)^{-1} = x / (x^2 + y^2) + (y / (x^2 + y^2)) i`. -/
theorem inv_ofReal_sub_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) - y * I)⁻¹ =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
  simpa [sub_eq_add_neg, neg_div] using inv_ofReal_add_ofReal_mul_I x (-y)

/-- The transformation $`z \mapsto z / (z - 1)` has modulus greater than one precisely to the right
of the line {lean}`re z = 1 / 2`, except at $`1`, where Lean's division by zero gives zero. -/
theorem one_lt_norm_div_sub_one_iff (z : ℂ) : 1 < ‖z / (z - 1)‖ ↔ z ≠ 1 ∧ 1 / 2 < z.re := by
  by_cases hz : z = 1
  · subst z
    simp
  have hnorm : 1 < ‖z / (z - 1)‖ ↔ ‖z - 1‖ < ‖z‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz)), one_mul]
  rw [and_iff_right hz, hnorm, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  rw [← ofReal_one, normSq_sub_ofReal, normSq_apply z]
  constructor <;> intro h <;> nlinarith only [h]

/-- The modulus of $`z / (z - 1)` is less than one to the left of {lean}`re z = 1 / 2`. -/
theorem norm_div_sub_one_lt_one_of_re_lt_half {z : ℂ} (hz : z.re < 1 / 2) : ‖z / (z - 1)‖ < 1 := by
  have hne : z ≠ 1 := by rintro rfl; norm_num at hz
  have hsq : normSq z < normSq (z - 1) := by
    rw [← ofReal_one, normSq_sub_ofReal, normSq_apply z]
    linarith
  have hnorm : ‖z‖ < ‖z - 1‖ := by
    simpa only [← Complex.sq_norm, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] using hsq
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  exact hnorm

/-- The "radical line" identity: for real centres {lean}`c₁` and {lean}`c₂`, the difference of the
two power functions $`|z - c|^2 - |C - c|^2` of {lean}`z` is affine in {lean}`z.re` and vanishes at
{lean}`C.re`. -/
theorem normSq_sub_ofReal_sub_normSq_sub_ofReal {c₁ c₂ : ℝ} (C z : ℂ) :
    (normSq (z - c₁) - normSq (C - c₁)) -
        (normSq (z - c₂) - normSq (C - c₂)) =
      2 * (c₂ - c₁) * (z.re - C.re) := by
  simp only [normSq_apply, sub_re, sub_im, ofReal_re,
    ofReal_im, sub_zero]
  ring

/-- *The radical line of two circles.* Consider two circles centred on the real axis, the level sets
$`|\cdot - m_1|^2 = r_1` and $`|\cdot - m_2|^2 = r_2`, with $`m_1 < m_2`, and a point {lean}`a`
whose power $`|a - m_1|^2 - r_1` with respect to the first is at most its power with respect to the
second. Then every point {lean}`z` on or outside the first circle to the left of {lean}`a` is
strictly outside the second: the power with respect to the second circle minus the power with
respect to the first grows by $`2 (m_2 - m_1) (\operatorname{Re} a - \operatorname{Re} z)` from
{lean}`a` to {lean}`z`.
-/
theorem lt_normSq_sub_of_le_normSq_sub (z : ℂ) {a : ℂ} {m₁ r₁ m₂ r₂ : ℝ}
    (ha : normSq (a - m₁) - r₁ ≤ normSq (a - m₂) - r₂) (hm : m₁ < m₂)
    (hz₁ : r₁ ≤ normSq (z - m₁)) (hza : z.re < a.re) :
    r₂ < normSq (z - m₂) := by
  have hz := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m₁) (c₂ := m₂) a z
  nlinarith [mul_pos (sub_pos.2 hm) (sub_pos.2 hza)]

/-- *The radical line of two circles, with a witness.* Consider two circles centred on the real
axis, the level sets $`|\cdot - m_1|^2 = r_1` and $`|\cdot - m_2|^2 = r_2`, and a point {lean}`a`
whose power with respect to the first is at most that with respect to the second. Let {lean}`w`, to
the left of {lean}`a`, be a point at which the power with respect to the second circle minus the
power with respect to the first is larger than at {lean}`a`; equivalently, from {lean}`a` to
{lean}`w` the signed change in the squared distance to {lean}`m₂` is greater than the signed change
in the squared distance to {lean}`m₁` (both changes may be negative). Then every point {lean}`z` on
or outside the first circle to the left of {lean}`a` is strictly outside the second. -/
theorem lt_normSq_sub_of_le_normSq_sub_of_sub_lt_sub (z : ℂ) {a w : ℂ} {m₁ r₁ m₂ r₂ : ℝ}
    (ha : normSq (a - m₁) - r₁ ≤ normSq (a - m₂) - r₂)
    (hw : normSq (w - m₁) - normSq (a - m₁) < normSq (w - m₂) - normSq (a - m₂))
    (hz₁ : r₁ ≤ normSq (z - m₁)) (hwa : w.re < a.re) (hza : z.re < a.re) :
    r₂ < normSq (z - m₂) := by
  -- the second centre lies to the right of the first: the second power minus the first grows by
  -- `2 (m₂ - m₁) (Re a - Re w)` from `a` to `w`, to its left
  have hd := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m₁) (c₂ := m₂) a w
  have hm : m₁ < m₂ := by nlinarith
  exact lt_normSq_sub_of_le_normSq_sub z ha hm hz₁ hza

/-- Let {lean}`w₁`, {lean}`w₂` lie on the circle $`|\cdot - m|^2 = r` and on or outside the circle
$`|\cdot - m'|^2 = r'`, for real centres {lean}`m` and {lean}`m'`. Then every point {lean}`z` on or
outside the first circle with real part between those of {lean}`w₁` and {lean}`w₂` lies on or
outside the second. -/
theorem le_normSq_sub_of_le_normSq_sub {w₁ w₂ z : ℂ} {m r m' r' : ℝ}
    (h₁ : normSq (w₁ - m) = r) (h₂ : normSq (w₂ - m) = r)
    (h₁' : r' ≤ normSq (w₁ - m')) (h₂' : r' ≤ normSq (w₂ - m'))
    (hz : r ≤ normSq (z - m)) (h₁z : w₁.re ≤ z.re) (hz₂ : z.re ≤ w₂.re) :
    r' ≤ normSq (z - m') := by
  have e₁ := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m') (c₂ := m) w₁ z
  have e₂ := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m') (c₂ := m) w₂ z
  rcases le_total 0 (m - m') with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.2 h₁z)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 hz₂)]

/-- On the circle $`\|z\| = R`, the factor $`1 + z^2 / R^2` has modulus
$`2 |\operatorname{re}(z)| / R`. This is the cancellation behind the kernel of Newman's contour
argument. -/
theorem norm_one_add_sq_div_sq_of_norm_eq {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) (hR : 0 < R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ = 2 * |z.re| / R := by
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  -- On the circle `R² = z * conj z`, so `R² + z² = z * (conj z + z) = z * 2 re z`.
  have hR2 : (R : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    rw [mul_conj, normSq_eq_norm_sq, hz]; push_cast; ring
  have hkey : 1 + z ^ 2 / (R : ℂ) ^ 2 = z * (z + (starRingEnd ℂ) z) / (R : ℂ) ^ 2 := by
    field_simp
    rw [hR2]
    ring
  rw [hkey, add_conj]
  simp only [norm_div, norm_mul, norm_pow, hz, norm_real, Real.norm_eq_abs,
    abs_two, abs_of_pos hR]
  field_simp

/-- A nonnegative lower bound for the absolute real coordinate gives a Euclidean lower bound
for a complex point at the same imaginary height. -/
theorem sqrt_sq_add_sq_le_norm_add_mul_I {a c t : ℝ} (ha : 0 ≤ a) (hac : a ≤ |c|) :
    Real.sqrt (a ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ := by
  apply (Real.sqrt_le_left (norm_nonneg _)).mpr
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith only [ha, hac, sq_abs c]

/-- A complex number has norm at most that of one with the same imaginary part and a real part
of at least the same absolute value. -/
theorem norm_le_norm_of_im_eq_of_abs_re_le (z : ℂ) {w : ℂ} (him : z.im = w.im)
    (hre : |z.re| ≤ |w.re|) : ‖z‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply, him]
  nlinarith [sq_le_sq.2 hre]

/-- The square of the extended norm of a complex number is its squared norm, in
$`\mathbb{R}\ge0\infty`. -/
theorem eNorm_sq_eq_ofReal_normSq (w : ℂ) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (normSq w) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), normSq_eq_norm_sq]

/-- The fourth power of the extended norm of a complex number is the square of its squared norm,
in $`\mathbb{R}\ge0\infty`. -/
theorem eNorm_pow_four_eq_ofReal_normSq_sq (w : ℂ) :
    ‖w‖ₑ ^ 4 = ENNReal.ofReal (normSq w) ^ 2 := by
  rw [← eNorm_sq_eq_ofReal_normSq, ← pow_mul]

/-- A nonnegative real number cast to $`\mathbb{C}` has extended norm {lean}`ENNReal.ofReal r`: the
extended-norm counterpart of {name}`Complex.norm_of_nonneg`. -/
theorem eNorm_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_of_nonneg hr]

end Complex

namespace TauCeti

/-- For $`r \le 1`, the set of the $`z` with $`\|z\| < r` and $`\|z/(z - 1)\| < s` is the
intersection of the disc $`\|z\| < r` with the region $`\|z\| < s \|z - 1\|`. -/
theorem setOf_norm_lt_and_norm_div_sub_one_lt {r : ℝ} (hr : r ≤ 1) (s : ℝ) :
    {z : ℂ | ‖z‖ < r ∧ ‖z / (z - 1)‖ < s} = Metric.ball 0 r ∩ {z | ‖z‖ < s * ‖z - 1‖} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ball_zero_iff]
  refine and_congr_right fun hz ↦ ?_
  have hz1 : 0 < ‖z - 1‖ :=
    norm_pos_iff.2 (sub_one_ne_zero_of_norm_lt_one (hz.trans_le hr))
  rw [norm_div, div_lt_iff₀ hz1]

end TauCeti

namespace Real

/-- The modulus of $`x / (x - 1)` is less than one for a real $`x < 1 / 2`. -/
theorem norm_div_sub_one_lt_one_of_lt_half {x : ℝ} (hx : x < 1 / 2) : ‖x / (x - 1)‖ < 1 := by
  simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.norm_real] using
    Complex.norm_div_sub_one_lt_one_of_re_lt_half (z := x) (by rwa [Complex.ofReal_re])

/-- A real point {lean}`x` on the circle of centre {lean}`m` and radius $`\rho \ge 0` in
$`\mathbb{C}` lies on the sphere of centre {lean}`m` and radius {lean}`ρ` in $`\mathbb{R}`, since
the inclusion $`\mathbb{R} \to \mathbb{C}` is an isometry. -/
theorem mem_sphere_of_normSq_sub_eq (x : ℝ) {m ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : Complex.normSq ((x : ℂ) - m) = ρ ^ 2) : x ∈ Metric.sphere m ρ := by
  rw [Metric.mem_sphere, ← Complex.isometry_ofReal.dist_eq, dist_eq_norm, Complex.norm_def, h,
    Real.sqrt_sq hρ]

end Real

namespace RingHom

/-- Under a ring homomorphism to $`\mathbb{C}`, a square root of an integer {lean}`D` has norm
$`\sqrt{|}D|`. -/
theorem norm_apply_eq_sqrt_abs_of_sq_eq_intCast {E : Type*} [Ring E] (σ : E →+* ℂ) {D : ℤ}
    {b : E} (hb : b ^ 2 = (D : E)) : ‖σ b‖ = √|(D : ℝ)| := by
  have hs : ‖σ b‖ ^ 2 = |(D : ℝ)| := by
    simpa only [norm_pow, Complex.norm_intCast] using
      congrArg (fun z : ℂ ↦ ‖z‖) (TauCeti.sq_map_of_sq_eq_intCast σ hb)
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

end RingHom
