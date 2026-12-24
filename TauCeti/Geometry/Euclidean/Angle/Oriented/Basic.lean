/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Analysis.InnerProductSpace.TwoDim
import scripts.DocRoles

set_option doc.verso true

/-!
# Real representatives of oriented angles, and oriented angles in complex coordinates

For vectors $`x`, $`y`, $`z` of an oriented real inner product space of dimension two such that $`y`
and $`z` lie on the same open side of the line through $`x` — their oriented angles from $`x` have
the same nonzero sign — Mathlib's {name}`Orientation.oangle_sub_left` gives
$`\operatorname{oangle}(y, z) = \operatorname{oangle}(x, z) - \operatorname{oangle}(x, y)`, and this
identity holds for the real representatives in $`(-\pi, \pi]` as well
({forward}`Orientation.oangle_toReal_sub_of_sign_eq`, from
{name}`Real.Angle.toReal_sub_of_sign_eq`). Consequently the real angles from $`x` add
({forward}`Orientation.oangle_toReal_add_of_sign_eq`), and $`\operatorname{oangle}(y, z)` has
positive sign exactly when the real angle of $`y` from $`x` is smaller than that of $`z`
({forward}`Orientation.oangle_sign_eq_one_iff_toReal_lt_of_sign_eq`).

Reversing the middle vector adds a half-turn: modulo $`2\pi`, the angles from $`u` to $`w` and from
$`-w` to $`v` add up to the angle from $`u` to $`v` plus $`\pi`
({forward}`Orientation.oangle_add_oangle_neg_left`). The sum of the real representatives of the
first two angles is therefore the real representative of the third one plus $`\pi` or minus $`\pi`
({forward}`Orientation.oangle_toReal_add_oangle_neg_left_toReal_eq_add_pi_or_eq_sub_pi`): plus
$`\pi` exactly when this sum is positive
({forward}`Orientation.oangle_toReal_add_oangle_neg_left_toReal`,
{forward}`Orientation.oangle_toReal_add_oangle_neg_left_toReal_eq_add_pi_iff`), and minus $`\pi`
exactly when it is nonpositive
({forward}`Orientation.oangle_toReal_add_oangle_neg_left_toReal_eq_sub_pi_iff`). These are the
general facts {name}`Real.Angle.toReal_add_toReal_eq_add_pi_or_eq_sub_pi`,
{name}`Real.Angle.toReal_add_toReal_eq_add_pi_iff` and
{name}`Real.Angle.toReal_add_toReal_eq_sub_pi_iff` about angles
$`\theta_1 + \theta_2 = \theta + \pi`, applied to the half-turn law.

These are the signed exterior angles at a point where the common boundary arc of two adjacent
plane domains meets their outer boundary: the two domains traverse the common arc in opposite
directions, and the interior angle at a corner is $`\pi` minus the exterior angle. In the first case
the interior angles of the two domains add up to the interior angle of the union, so that the two
exterior angles sum to the exterior angle of the union plus $`\pi`. In the second case the interior
angles of the two domains add up to at least $`2\pi`.

On $`\mathbb{C}` with its standard orientation, the oriented angle from $`w` to $`z` is the argument
of the quotient $`z / w` ({forward}`Complex.oangle_eq_arg_div`), and $`\arg (z / w)` is its real
representative in $`(-\pi, \pi]` ({forward}`Complex.oangle_toReal_eq_arg_div`); Mathlib's
{name (scope := "Mathlib.Analysis.Complex.Angle")}`Complex.angle_eq_abs_arg` is the unoriented
counterpart. So for nonzero $`w` and $`z` the real oriented angle is the difference
$`\arg z - \arg w` exactly when this difference lies in $`(-\pi, \pi]`
({name (scope := "TauCeti.Analysis.SpecialFunctions.Complex.Arg")}`Complex.arg_div_eq_sub_arg_iff`),
for instance when $`w` and $`z` both lie in the open upper, lower or right half-plane
({name (scope := "TauCeti.Analysis.SpecialFunctions.Complex.Arg")}`Complex.arg_div_of_im_pos`,
{name (scope := "TauCeti.Analysis.SpecialFunctions.Complex.Arg")}`Complex.arg_div_of_im_neg`,
{name (scope := "TauCeti.Analysis.SpecialFunctions.Complex.Arg")}`Complex.arg_div_of_re_pos`).

A positively oriented orthonormal basis $`b` of an oriented plane identifies it with $`\mathbb{C}`
by {name}`Complex.isometryOfOrthonormal` applied to $`b`, and this identification preserves oriented
angles ({forward}`Orientation.oangle_isometryOfOrthonormal`). Hence the signed exterior angle at a
corner of a curve in an oriented plane, the real oriented angle from the incoming tangent to the
outgoing one, is $`\arg (z^+ / z^-)`, where $`z^-` and $`z^+` are the complex coordinates of the two
tangents in any such basis.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Chapter 9.
-/

public section

open Real

attribute [local instance] Complex.finrank_real_complex_fact

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
  (o : Orientation ℝ V (Fin 2))

/-- For two vectors {lean}`y`, {lean}`z` on the same open side of the line through {lean}`x` (their
oriented angles from {lean}`x` have the same nonzero sign), the real oriented angle from {lean}`y`
to {lean}`z` is the difference of their real angles from {lean}`x`. -/
theorem oangle_toReal_sub_of_sign_eq {x y z : V} (hs : (o.oangle x y).sign = (o.oangle x z).sign)
    (h0 : (o.oangle x y).sign ≠ 0) :
    (o.oangle y z).toReal = (o.oangle x z).toReal - (o.oangle x y).toReal := by
  rw [← o.oangle_sub_left (o.left_ne_zero_of_oangle_sign_ne_zero h0)
    (o.right_ne_zero_of_oangle_sign_ne_zero h0) (o.right_ne_zero_of_oangle_sign_ne_zero (hs ▸ h0))]
  exact Real.Angle.toReal_sub_of_sign_eq (Real.Angle.sign_ne_zero_iff.1 h0).2 hs.symm

/-- For two vectors {lean}`y`, {lean}`z` on the same open side of the line through {lean}`x`, the
real angles from {lean}`x` add: the angle to {lean}`z` is the angle to {lean}`y` plus the angle from
{lean}`y` to {lean}`z`. -/
theorem oangle_toReal_add_of_sign_eq {x y z : V} (hs : (o.oangle x y).sign = (o.oangle x z).sign)
    (h0 : (o.oangle x y).sign ≠ 0) :
    (o.oangle x z).toReal = (o.oangle x y).toReal + (o.oangle y z).toReal := by
  rw [o.oangle_toReal_sub_of_sign_eq hs h0]
  ring

/-- For two vectors {lean}`y`, {lean}`z` on the same open side of the line through {lean}`x`, the
oriented angle from {lean}`y` to {lean}`z` is positive exactly when the angle of {lean}`y` from
{lean}`x` is smaller than that of {lean}`z`. -/
theorem oangle_sign_eq_one_iff_toReal_lt_of_sign_eq {x y z : V}
    (hs : (o.oangle x y).sign = (o.oangle x z).sign) (h0 : (o.oangle x y).sign ≠ 0) :
    (o.oangle y z).sign = 1 ↔ (o.oangle x y).toReal < (o.oangle x z).toReal := by
  rw [← o.oangle_sub_left (o.left_ne_zero_of_oangle_sign_ne_zero h0)
    (o.right_ne_zero_of_oangle_sign_ne_zero h0) (o.right_ne_zero_of_oangle_sign_ne_zero (hs ▸ h0))]
  exact Real.Angle.sign_sub_pos_iff_toReal_lt_of_sign_eq hs h0

/-- Reversing the middle vector adds a half-turn: for nonzero {lean}`u`, {lean}`w`, {lean}`v`, the
oriented angles from {lean}`u` to {lean}`w` and from $`-w` to {lean}`v` add up to the oriented angle
from {lean}`u` to {lean}`v` plus $`\pi`. -/
theorem oangle_add_oangle_neg_left {u w v : V} (hu : u ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0) :
    o.oangle u w + o.oangle (-w) v = o.oangle u v + π := by
  rw [o.oangle_neg_left hw hv, ← add_assoc, o.oangle_add hu hw hv]

/-- *Exterior angles across a reversed edge.* For nonzero {lean}`u`, {lean}`w`, {lean}`v`, the real
oriented angles $`\alpha_1` from {lean}`u` to {lean}`w` and $`\alpha_2` from $`-w` to {lean}`v`
satisfy $`\alpha_1 + \alpha_2 = \alpha + \pi`, where $`\alpha` is the real oriented angle from
{lean}`u` to {lean}`v`, provided $`0 < \alpha_1 + \alpha_2`. For the exterior angles of two adjacent
domains at an endpoint of their common boundary arc, this hypothesis says that the joined interior
angle $`(\pi - \alpha_1) + (\pi - \alpha_2)` is less than $`2\pi`. -/
theorem oangle_toReal_add_oangle_neg_left_toReal {u w v : V} (hu : u ≠ 0) (hw : w ≠ 0)
    (hv : v ≠ 0) (hpos : 0 < (o.oangle u w).toReal + (o.oangle (-w) v).toReal) :
    (o.oangle u w).toReal + (o.oangle (-w) v).toReal = (o.oangle u v).toReal + π :=
  (Real.Angle.toReal_add_toReal_eq_add_pi_iff (o.oangle_add_oangle_neg_left hu hw hv)).2 hpos

/-- For nonzero {lean}`u`, {lean}`w`, {lean}`v`, the real oriented angles $`\alpha_1` from {lean}`u`
to {lean}`w` and $`\alpha_2` from $`-w` to {lean}`v` satisfy $`\alpha_1 + \alpha_2 = \alpha + \pi`,
where $`\alpha` is the real oriented angle from {lean}`u` to {lean}`v`, if and only if
$`0 < \alpha_1 + \alpha_2`. -/
theorem oangle_toReal_add_oangle_neg_left_toReal_eq_add_pi_iff {u w v : V} (hu : u ≠ 0)
    (hw : w ≠ 0) (hv : v ≠ 0) :
    (o.oangle u w).toReal + (o.oangle (-w) v).toReal = (o.oangle u v).toReal + π ↔
      0 < (o.oangle u w).toReal + (o.oangle (-w) v).toReal :=
  Real.Angle.toReal_add_toReal_eq_add_pi_iff (o.oangle_add_oangle_neg_left hu hw hv)

/-- For nonzero {lean}`u`, {lean}`w`, {lean}`v`, the real oriented angles $`\alpha_1` from {lean}`u`
to {lean}`w` and $`\alpha_2` from $`-w` to {lean}`v` satisfy $`\alpha_1 + \alpha_2 = \alpha - \pi`,
where $`\alpha` is the real oriented angle from {lean}`u` to {lean}`v`, if and only if
$`\alpha_1 + \alpha_2 \le 0`. For the exterior angles of two adjacent domains at an endpoint of
their common boundary arc, this condition says that the joined interior angle
$`(\pi - \alpha_1) + (\pi - \alpha_2)` is at least $`2\pi`. -/
theorem oangle_toReal_add_oangle_neg_left_toReal_eq_sub_pi_iff {u w v : V} (hu : u ≠ 0)
    (hw : w ≠ 0) (hv : v ≠ 0) :
    (o.oangle u w).toReal + (o.oangle (-w) v).toReal = (o.oangle u v).toReal - π ↔
      (o.oangle u w).toReal + (o.oangle (-w) v).toReal ≤ 0 :=
  Real.Angle.toReal_add_toReal_eq_sub_pi_iff (o.oangle_add_oangle_neg_left hu hw hv)

/-- For nonzero {lean}`u`, {lean}`w`, {lean}`v`, the sum of the real oriented angles from {lean}`u`
to {lean}`w` and from $`-w` to {lean}`v` is the real oriented angle from {lean}`u` to {lean}`v` plus
$`\pi` or minus $`\pi`. -/
theorem oangle_toReal_add_oangle_neg_left_toReal_eq_add_pi_or_eq_sub_pi {u w v : V} (hu : u ≠ 0)
    (hw : w ≠ 0) (hv : v ≠ 0) :
    (o.oangle u w).toReal + (o.oangle (-w) v).toReal = (o.oangle u v).toReal + π ∨
      (o.oangle u w).toReal + (o.oangle (-w) v).toReal = (o.oangle u v).toReal - π :=
  Real.Angle.toReal_add_toReal_eq_add_pi_or_eq_sub_pi (o.oangle_add_oangle_neg_left hu hw hv)

/-- The identification of an oriented plane with $`\mathbb{C}` given by a positively oriented
orthonormal basis {lean}`b` preserves oriented angles: the oriented angle from $`x_0 b_0 + y_0 b_1`
to $`x_1 b_0 + y_1 b_1` is the oriented angle from $`x_0 + y_0 i` to $`x_1 + y_1 i` in
$`\mathbb{C}`. -/
theorem oangle_isometryOfOrthonormal {b : OrthonormalBasis (Fin 2) ℝ V}
    (hb : b.toBasis.orientation = o) (z w : ℂ) :
    o.oangle (Complex.isometryOfOrthonormal b z) (Complex.isometryOfOrthonormal b w) =
      Complex.orientation.oangle z w := by
  subst hb
  rw [oangle_map_complex _ _ (Complex.map_isometryOfOrthonormal_symm_orientation b),
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, Complex.oangle]

end Orientation

namespace Complex

/-- The oriented angle from {lean}`w` to {lean}`z` in $`\mathbb{C}` is the argument of $`z / w`. -/
theorem oangle_eq_arg_div (w z : ℂ) : Complex.orientation.oangle w z = arg (z / w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Complex.oangle, ← arg_ofReal_mul (normSq_pos.2 hw) (z / w), normSq_eq_conj_mul_self,
      mul_assoc, mul_div_cancel₀ z hw]

/-- The real representative in $`(-\pi, \pi]` of the oriented angle from {lean}`w` to {lean}`z` in
$`\mathbb{C}` is the argument of $`z / w`. -/
theorem oangle_toReal_eq_arg_div (w z : ℂ) :
    (Complex.orientation.oangle w z).toReal = arg (z / w) := by
  rw [oangle_eq_arg_div, arg_coe_angle_toReal_eq_arg]

end Complex
