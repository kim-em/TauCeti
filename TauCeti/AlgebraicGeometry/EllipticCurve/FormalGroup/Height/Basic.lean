/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
public import TauCeti.RingTheory.FormalGroup.Height.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The height-one locus of the formal group of a Weierstrass curve

Let {forward_lean}`Ê` be the formal group of a Weierstrass curve $`W` over a commutative ring $`R`,
with invariant differential $`P(T)\, dT`, the expansion of $`dx / (2y + a_1x + a_3)` at the point at
infinity. For a prime $`p`, the coefficient of $`T^p` in the multiplication-by-$`p` series
$`[p]_{\hat{E}}(T)` is congruent modulo $`p` to the coefficient of $`T^{p-1}` in $`P`. For a formal
group law over a ring without $`p`-torsion this is
{name}`FormalGroup.natCast_dvd_coeff_nsmulSeries_sub_coeff_invariantDifferential`. The universal
Weierstrass curve lives over the domain $`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6]`, and every
Weierstrass curve is a specialization of it, so the congruence holds for every $`W` and every $`R`.
When $`p = 0` in $`R` it is an equality.

Over a field of characteristic $`p`, {forward_lean}`Ê` has height one exactly when the coefficient
of $`T^p` in $`[p]_{\hat{E}}` is nonzero, hence exactly when the coefficient of $`T^{p-1}` in $`P`
is nonzero. The first coefficients of $`P` are $`1`, $`a_1` and $`a_1^2 + a_2`. In characteristic
$`2` the criterion is therefore $`a_1 \ne 0`, and in characteristic $`3` it is $`a_1^2 + a_2 \ne 0`,
that is $`b_2 \ne 0`. The general-prime classification relating formal-group height to ordinarity
and supersingularity lives in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular` and
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Classification`.

## Main results

* {forward}`WeierstrassCurve.natCast_dvd_coeff_nsmulSeries_formalGroup_sub_coeff_invariantDifferential`:
  the coefficient of $`T^p` in $`[p]_{\hat{E}}` is congruent modulo $`p` to the coefficient of
  $`T^{p-1}` in the invariant differential, over every commutative ring.
* {forward}`WeierstrassCurve.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential`: the two
  coefficients agree in characteristic $`p`.
* {forward}`WeierstrassCurve.height_formalGroup_eq_one_iff`: over a field of characteristic $`p`,
  {forward_lean}`Ê` has height one exactly when the coefficient of $`T^{p-1}` in the invariant
  differential is nonzero.
* {forward}`WeierstrassCurve.height_formalGroup_eq_one_iff_a₁_ne_zero_of_char_two` and
  {forward}`WeierstrassCurve.height_formalGroup_eq_one_iff_b₂_ne_zero_of_char_three`: the explicit
  criteria in characteristic $`2` and $`3`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.4, IV.7, V.3 and
  Appendix A.
-/

public section

namespace WeierstrassCurve

section Ring

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {p : ℕ}

/-- *The coefficient of $`T^p` in $`[p]_{\hat{E}}` modulo {lean}`p`*: for the formal group
{forward_lean}`Ê` of a Weierstrass curve over any commutative ring and a prime {lean}`p`, the
coefficient of $`T^p` in $`[p]_{\hat{E}}(T)` is congruent modulo {lean}`p` to the coefficient of
$`T^{p-1}` in the invariant differential of {forward_lean}`Ê`. -/
theorem natCast_dvd_coeff_nsmulSeries_formalGroup_sub_coeff_invariantDifferential
    (hp : p.Prime) :
    (p : R) ∣ PowerSeries.coeff p ((formalGroup W).nsmulSeries p) -
      PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential := by
  -- the congruence holds for the universal curve, over the domain `ℤ[a₁, a₂, a₃, a₄, a₆]`
  have h := FormalGroup.natCast_dvd_coeff_nsmulSeries_sub_coeff_invariantDifferential
    (formalGroup Universal.curve) hp
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero))
  -- and specializes to `W`
  rw [← map_specialize_formalGroup]
  simpa only [map_natCast, map_sub, FormalGroup.coeff_nsmulSeries_map,
    FormalGroup.coeff_invariantDifferential_map] using map_dvd W.specialize h

/-- In characteristic {lean}`p`, the coefficient of $`T^p` in $`[p]_{\hat{E}}(T)` is the coefficient
of $`T^{p-1}` in the invariant differential of {forward_lean}`Ê`. -/
theorem coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential [CharP R p] (hp : p.Prime) :
    PowerSeries.coeff p ((formalGroup W).nsmulSeries p) =
      PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential := by
  have h := W.natCast_dvd_coeff_nsmulSeries_formalGroup_sub_coeff_invariantDifferential hp
  rwa [CharP.cast_eq_zero R p, zero_dvd_iff, sub_eq_zero] at h

end Ring

section Field

variable {K : Type*} [Field K] (W : WeierstrassCurve K) {p : ℕ}

/-- *The height-one criterion for {forward_lean}`Ê`*: over a field of characteristic {lean}`p`, the
formal group of a Weierstrass curve has height one exactly when the coefficient of $`T^{p-1}` in its
invariant differential is nonzero. -/
theorem height_formalGroup_eq_one_iff [hp : Fact p.Prime] [CharP K p] :
    (formalGroup W).height p = 1 ↔
      PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential ≠ 0 := by
  rw [FormalGroup.height_eq_one_iff,
    W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential hp.out]

/-- In characteristic $`2`, the formal group of a Weierstrass curve has height one exactly when
$`a_1 \ne 0`. -/
theorem height_formalGroup_eq_one_iff_a₁_ne_zero_of_char_two [CharP K 2] :
    (formalGroup W).height 2 = 1 ↔ W.a₁ ≠ 0 := by
  rw [height_formalGroup_eq_one_iff, coeff_one_invariantDifferential_formalGroup]

/-- In characteristic $`3`, the formal group of a Weierstrass curve has height one exactly when
$`b_2 \ne 0`. -/
theorem height_formalGroup_eq_one_iff_b₂_ne_zero_of_char_three [CharP K 3] :
    (formalGroup W).height 3 = 1 ↔ W.b₂ ≠ 0 := by
  -- `b₂ = a₁² + 4a₂` is the quadratic coefficient `a₁² + a₂` of the invariant differential
  have h : W.b₂ = W.a₁ ^ 2 + W.a₂ := by
    rw [b₂]
    linear_combination W.a₂ * CharP.cast_eq_zero K 3
  rw [height_formalGroup_eq_one_iff, coeff_two_invariantDifferential_formalGroup, h]

end Field

end WeierstrassCurve
