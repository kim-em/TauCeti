/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius angles of a rational Weierstrass curve

For a Weierstrass curve $`E` over $`\mathbb{Q}` and a prime $`p`, reduce the minimal equation of
$`E` over $`\mathbb{Q}_p` modulo $`p`. If that reduction is nonsingular, $`E` has good reduction at
$`p` ({name}`WeierstrassCurve.HasGoodReductionAt`), and the trace of Frobenius
$`a_p = p + 1 - \#E_p(\mathbb{F}_p)` satisfies the Hasse bound $`|a_p| \le 2\sqrt{p}`. The
*Frobenius angle* $`\theta_p \in [0, \pi]` is then defined by $`a_p = 2\sqrt{p} \cos \theta_p`;
equivalently, the normalized roots of the Frobenius polynomial $`X^2 - a_p X + p` are
$`\exp(\pm i(\theta_p))`.

These are the objects of the Sato–Tate theorem: for a non-CM elliptic curve over $`\mathbb{Q}`, the
angles $`\theta_p`, taken over the good primes $`p \le x` as $`x \to \infty`, are equidistributed
for the measure $`(2/\pi) \sin^2 \theta \, d\theta` on $`[0, \pi]`. The finite sets of good primes
over which the averages are taken are {name}`WeierstrassCurve.goodReductionPrimes`; this file
defines the angles themselves and proves the properties on which the statement and its proof through
symmetric-power $`L`-functions rest.

The angle is defined at every prime. The minimal equation is the one chosen by Mathlib
({name}`WeierstrassCurve.minimal`); for an elliptic curve the angle is independent of that choice
({forward}`WeierstrassCurve.frobeniusAngle_smul`), while for a singular $`E` it may depend on the
chosen minimal model. At a bad prime the angle is still the arccosine of
$`(p + 1 - \#E_p^{ns}(\mathbb{F}_p)) / (2\sqrt{p})`, counting the nonsingular points of the minimal
reduction, but no Frobenius interpretation is asserted there.

## Main definitions

* {forward_lean}`WeierstrassCurve.frobeniusAngle E p`: the angle
  $`\arccos((p + 1 - \#E_p(\mathbb{F}_p)) / (2\sqrt{p}))`.

## Main results

* {forward}`WeierstrassCurve.frobeniusAngle_def`: the defining formula of the angle, at every prime.
* {forward}`WeierstrassCurve.pi_div_two_lt_frobeniusAngle_iff`: the angle exceeds $`\pi/2` exactly
  when its cosine is negative.
* {forward}`WeierstrassCurve.cos_frobeniusAngle`: at a good prime,
  $`\cos \theta_p = a_p / (2\sqrt{p})`.
* {forward}`WeierstrassCurve.map_localPolynomial_eq_mul`: at a good prime, the local polynomial
  $`1 - a_p T + p T^2` of $`E` factors over $`\mathbb{C}` as
  $`(1 - \alpha(T))(1 - \operatorname{conj}(\alpha, T))` with $`\alpha = \sqrt{p} \exp(i \theta_p)`.
* {forward}`WeierstrassCurve.sqrt_mul_exp_frobeniusAngle_mul_I`: at a good prime, that root is
  $`\alpha = (a_p + i \sqrt{4p - a_p^2}) / 2`, the root of $`X^2 - a_p X + p` with nonnegative
  imaginary part.
* {forward}`WeierstrassCurve.frobeniusAngle_smul`: isomorphic elliptic curves have the same angles.
* {forward}`WeierstrassCurve.card_point_reduction_minimal_baseChange` and
  {forward}`WeierstrassCurve.frobeniusTrace_reduction_minimal_baseChange`: for an integral equation
  $`W` whose discriminant is not divisible by $`p^{12}` (so it is minimal at $`p`), the minimal
  reduction has as many points as $`W` read modulo $`p`; if moreover $`p` does not divide the
  discriminant, the trace $`a_p` entering the angle is $`p + 1 - \#W(\mathbb{Z}/p\mathbb{Z})`. This
  is how the angles of an explicit curve are computed.
* {forward}`WeierstrassCurve.cos_frobeniusAngle_baseChange_of_not_dvd` and
  {forward}`WeierstrassCurve.sqrt_mul_exp_frobeniusAngle_baseChange_of_not_dvd`: $`\cos \theta_p`
  and the Frobenius root of an integral equation at a good prime, in terms of its point count modulo
  $`p`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], V.1.1 and VII.1.
* K. S. Kedlaya, _Notes on the Sato–Tate conjecture_, §24.
-/

public section

namespace WeierstrassCurve

open Polynomial

variable (E : WeierstrassCurve ℚ)

/-- The *Frobenius angle* $`\theta_p \in [0, \pi]` of {lean}`E` at the prime {lean}`p`: the
arccosine of $`(p + 1 - \#E_p(\mathbb{F}_p)) / (2\sqrt{p})`, where $`\#E_p(\mathbb{F}_p)` counts the
nonsingular points, including the point at infinity, of the reduction modulo {lean}`p` of the
minimal equation of {lean}`E` over $`\mathbb{Q}_p`.

At a prime of good reduction, $`a_p = 2\sqrt{p} \cos \theta_p` ({forward}`cos_frobeniusAngle`) and
the roots of the Frobenius polynomial $`X^2 - a_p X + p` are $`\sqrt{p} \exp(\pm i \theta_p)`
({forward}`map_localPolynomial_eq_mul`). At a bad prime the value is defined but carries no
Frobenius interpretation. -/
noncomputable def frobeniusAngle (p : Nat.Primes) : ℝ :=
  Real.arccos (((p : ℝ) + 1 -
      Nat.card (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point) /
    (2 * √(p : ℝ)))

/-- The defining formula of {name}`frobeniusAngle`, valid at every prime, good or bad. -/
theorem frobeniusAngle_def (p : Nat.Primes) :
    E.frobeniusAngle p = Real.arccos (((p : ℝ) + 1 -
      Nat.card (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point) /
        (2 * √(p : ℝ))) :=
  (rfl)

/-- The Frobenius angle is nonnegative. -/
theorem frobeniusAngle_nonneg (p : Nat.Primes) : 0 ≤ E.frobeniusAngle p :=
  Real.arccos_nonneg _

/-- The Frobenius angle is at most $`\pi`. -/
theorem frobeniusAngle_le_pi (p : Nat.Primes) : E.frobeniusAngle p ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The Frobenius angle exceeds $`\pi/2` exactly when its cosine is negative, since it lies in
$`[0, \pi]`. At a good prime this says that the trace of Frobenius $`a_p` is negative. -/
theorem pi_div_two_lt_frobeniusAngle_iff (p : Nat.Primes) :
    Real.pi / 2 < E.frobeniusAngle p ↔ Real.cos (E.frobeniusAngle p) < 0 := by
  rw [← Real.pi_div_two_lt_arccos,
    Real.arccos_cos (E.frobeniusAngle_nonneg p) (E.frobeniusAngle_le_pi p)]

/-- *$`a_p = 2\sqrt{p} \cos \theta_p`*: at a prime of good reduction, the cosine of the Frobenius
angle is the trace of Frobenius of the minimal reduction divided by $`2\sqrt{p}`. The Hasse bound
$`a_p^2 \le 4p` puts this ratio in $`[-1, 1]`. -/
theorem cos_frobeniusAngle {p : Nat.Primes} (hp : E.HasGoodReductionAt p) :
    Real.cos (E.frobeniusAngle p) =
      (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace / (2 * √(p : ℝ)) := by
  set W := ((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]
  have : W.IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction ℤ_[p]).1 (E.hasGoodReductionAt_iff.1 hp)
  have hcard := PadicInt.card_residueField (p := p)
  have ha : (W.frobeniusTrace : ℝ) = (p : ℝ) + 1 - Nat.card W.toAffine.Point := by
    rw [frobeniusTrace_eq_card_point, hcard]
    push_cast
    ring
  have hsq : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * p := by
    exact_mod_cast hcard ▸ W.frobeniusTrace_sq_le_four_mul_card
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hpos : 0 < 2 * √(p : ℝ) := by positivity
  -- the Hasse bound `a_p² ≤ 4p = (2√p)²`, read as `-2√p ≤ a_p ≤ 2√p`
  have habs := abs_le_of_sq_le_sq' (a := (W.frobeniusTrace : ℝ)) (b := 2 * √(p : ℝ))
    (by rw [mul_pow, Real.sq_sqrt hp0.le]; linarith) hpos.le
  rw [frobeniusAngle, ← ha]
  refine Real.cos_arccos ?_ ?_
  · rw [le_div_iff₀ hpos]
    linarith [habs.1]
  · rw [div_le_one hpos]
    exact habs.2

/-- *The local polynomial at a good prime factors through the Frobenius angle*: over $`\mathbb{C}`,
the Euler factor $`1 - a_p T + p T^2` of {lean}`E` at {lean}`p` is
$`(1 - \alpha(T))(1 - \operatorname{conj}(\alpha, T))` with $`\alpha = \sqrt{p} \exp(i \theta_p)`.
So $`\exp(\pm i(\theta_p))` are the normalized Frobenius eigenvalues, and $`\alpha` is the root of
the Frobenius polynomial $`X^2 - a_p X + p` with nonnegative imaginary part. -/
theorem map_localPolynomial_eq_mul {p : Nat.Primes} (hp : E.HasGoodReductionAt p) :
    ((E.baseChange ℚ_[p]).localPolynomial ℤ_[p]).map (Int.castRingHom ℂ) =
      (1 - C (√(p : ℝ) * Complex.exp (E.frobeniusAngle p * Complex.I)) * X) *
        (1 - C (√(p : ℝ) * Complex.exp (-(E.frobeniusAngle p * Complex.I))) * X) := by
  rw [localPolynomial_eq_of_hasGoodReduction _ _ (E.hasGoodReductionAt_iff.1 hp),
    PadicInt.card_residueField]
  set θ := E.frobeniusAngle p
  set a := (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hcos : Real.cos θ = a / (2 * √(p : ℝ)) := E.cos_frobeniusAngle hp
  have hsum : (√(p : ℝ) : ℂ) * Complex.exp (θ * Complex.I) +
      (√(p : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) = a := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, hcos]
    have : (√(p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
    push_cast
    field_simp
    ring
  have hprod : (√(p : ℝ) : ℂ) * Complex.exp (θ * Complex.I) *
      ((√(p : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I))) = (p : ℂ) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le, Complex.ofReal_natCast]
  have hmul (α β : ℂ) : (1 - C α * X) * (1 - C β * X) = 1 - C (α + β) * X + C (α * β) * X ^ 2 := by
    rw [C_add, C_mul]
    ring
  rw [hmul, hsum, hprod]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, map_X]
  simp only [eq_intCast, Int.cast_natCast]

/-- *The Frobenius root with nonnegative imaginary part.* At a prime of good reduction,
$`\alpha = \sqrt{p} \exp(i \theta_p)` is $`(a_p + i \sqrt{4p - a_p^2}) / 2`: its real part is
$`a_p / 2` because $`\cos \theta_p = a_p / (2\sqrt{p})`, and its imaginary part is nonnegative
because $`\theta_p \in [0, \pi]`. So $`\alpha` is the root of the Frobenius polynomial
$`X^2 - a_p X + p` singled out by the Frobenius angle. -/
theorem sqrt_mul_exp_frobeniusAngle_mul_I {p : Nat.Primes} (hp : E.HasGoodReductionAt p) :
    (√(p : ℝ) : ℂ) * Complex.exp (E.frobeniusAngle p * Complex.I) =
      ((((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace +
        √(4 * p - (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace ^ 2) *
          Complex.I) / 2 := by
  have hcos := E.cos_frobeniusAngle hp
  have hsin0 : 0 ≤ Real.sin (E.frobeniusAngle p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (E.frobeniusAngle_nonneg p) (E.frobeniusAngle_le_pi p)
  rw [← Complex.ofReal_intCast]
  generalize E.frobeniusAngle p = θ at hcos hsin0 ⊢
  generalize ((((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace : ℝ) = a
    at hcos ⊢
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hcos' : 2 * √(p : ℝ) * Real.cos θ = a := by
    rw [hcos]
    field_simp
  -- `(2√p sin θ)² = 4p - (2√p cos θ)²`, and `2√p sin θ ≥ 0`
  have hsin : 2 * √(p : ℝ) * Real.sin θ = √(4 * p - a ^ 2) := by
    rw [← hcos', ← Real.sqrt_sq (by positivity : 0 ≤ 2 * √(p : ℝ) * Real.sin θ)]
    congr 1
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sq_sqrt hp0.le]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hsin, ← hcos']
  push_cast
  ring

/-- *Isomorphic elliptic curves over $`\mathbb{Q}` have the same Frobenius angles*, at every prime:
the minimal reductions of two isomorphic curves are isomorphic over $`\mathbb{F}_p`, so they have
the same number of nonsingular points. -/
@[simp]
theorem frobeniusAngle_smul [E.IsElliptic] (C : VariableChange ℚ) (p : Nat.Primes) :
    (C • E).frobeniusAngle p = E.frobeniusAngle p := by
  have hb : (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
    (baseChange_smul_baseChange _ _ _).symm
  obtain ⟨D, hD⟩ := exists_smul_minimal_eq_minimal ℤ_[p] (C.baseChange ℚ_[p]) (E.baseChange ℚ_[p])
  obtain ⟨D', hD'⟩ := exists_smul_reduction_eq_of_isMinimal_smul ℤ_[p] D hD
  rw [frobeniusAngle_def, frobeniusAngle_def]
  simp only [hb]
  rw [← hD', Nat.card_congr (Affine.Point.equivVariableChange _ D')]

/-! ### Integral equations -/

section Integral

variable (W : WeierstrassCurve ℤ) (p : Nat.Primes)

/-- *The minimal reduction of an integral equation minimal at {lean}`p` is counted modulo
{lean}`p`.* If $`p^{12}` does not divide the discriminant of {lean}`W`, the equation is already
minimal over $`\mathbb{Z}_p`, so the minimal reduction used by {name}`frobeniusAngle` is {lean}`W`
read modulo {lean}`p`, up to a change of variables and the identification of the residue field of
$`\mathbb{Z}_p` with {lean}`ZMod p`; in particular it has as many nonsingular points. -/
theorem card_point_reduction_minimal_baseChange (h12 : ¬ (p : ℤ) ^ 12 ∣ W.Δ) :
    Nat.card ((((W.baseChange ℚ).baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  rw [baseChange_baseChange]
  have := W.isMinimal_baseChange_padic_of_not_pow_twelve_dvd p h12
  have : (W.baseChange ℚ_[p]).IsElliptic := by
    rw [isElliptic_iff, baseChange, map_Δ, algebraMap_int_eq, eq_intCast]
    exact (Int.cast_ne_zero.2 fun h ↦ h12 (by rw [h]; exact dvd_zero _)).isUnit
  -- the chosen minimal equation and `W` itself are two minimal models over `ℤ_p`
  obtain ⟨C, hC⟩ := (W.baseChange ℚ_[p]).exists_smul_eq_minimal ℤ_[p]
  obtain ⟨D, hD⟩ := exists_smul_reduction_eq_of_isMinimal_smul ℤ_[p] C hC
  rw [← hD, Nat.card_congr (Affine.Point.equivVariableChange _ D)]
  -- the reduction of `W` over `ℤ_p` is `W` modulo `p`, carried along `ZMod p ≃ 𝔽_p`
  let e := (PadicInt.residueField (p := p)).symm
  have hred : (W.baseChange ℚ_[p]).reduction ℤ_[p] =
      (W.map (Int.castRingHom (ZMod p))).map e.toRingHom := by
    rw [reduction, integralModel_baseChange_eq_map, map_map, map_map]
    exact congrArg _ (RingHom.ext_int _ _)
  classical
  rw [hred]
  exact (Nat.card_congr (Affine.Point.mapAlongAddEquiv e.toRingHom e.bijective).toEquiv).symm

/-- *At a prime of good reduction of an integral equation, $`a_p` is computed modulo {lean}`p`.* If
{lean}`p` does not divide the discriminant of {lean}`W`, the Frobenius trace of the minimal
reduction, which is the $`a_p` of {name}`cos_frobeniusAngle`, is $`p + 1` minus the number of points
of {lean}`W` over {lean}`ZMod p`. -/
theorem frobeniusTrace_reduction_minimal_baseChange (h : ¬ (p : ℤ) ∣ W.Δ) :
    ((((W.baseChange ℚ).baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace =
      (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have := (hasGoodReduction_iff_isElliptic_reduction ℤ_[p]).1
    ((W.baseChange ℚ).hasGoodReductionAt_iff.1 (hasGoodReductionAt_baseChange_of_not_dvd W p h))
  rw [frobeniusTrace_eq_card_point, PadicInt.card_residueField,
    card_point_reduction_minimal_baseChange W p
      fun h12 ↦ h ((dvd_pow_self _ (by norm_num)).trans h12)]

/-- *$`\cos \theta_p` of an integral equation at a prime of good reduction*: if {lean}`p` does not
divide the discriminant of {lean}`W`, then
$`\cos \theta_p = (p + 1 - \#W(\mathbb{Z}/p\mathbb{Z})) / (2\sqrt{p})`. -/
theorem cos_frobeniusAngle_baseChange_of_not_dvd (h : ¬ (p : ℤ) ∣ W.Δ) :
    Real.cos ((W.baseChange ℚ).frobeniusAngle p) =
      ((p : ℝ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point) /
        (2 * √(p : ℝ)) := by
  rw [cos_frobeniusAngle _ (hasGoodReductionAt_baseChange_of_not_dvd W p h),
    frobeniusTrace_reduction_minimal_baseChange W p h]
  norm_num

/-- *The Frobenius root of an integral equation at a prime of good reduction*: if {lean}`p` does not
divide the discriminant of {lean}`W`, then
$`\sqrt{p} \exp(i \theta_p) = (a + i \sqrt{4p - a^2}) / 2` with
$`a = p + 1 - \#W(\mathbb{Z}/p\mathbb{Z})`. -/
theorem sqrt_mul_exp_frobeniusAngle_baseChange_of_not_dvd (h : ¬ (p : ℤ) ∣ W.Δ) :
    (√(p : ℝ) : ℂ) * Complex.exp ((W.baseChange ℚ).frobeniusAngle p * Complex.I) =
      (((p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) +
        √(4 * p - (((p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
          : ℝ) ^ 2) * Complex.I) / 2 := by
  rw [sqrt_mul_exp_frobeniusAngle_mul_I _ (hasGoodReductionAt_baseChange_of_not_dvd W p h),
    frobeniusTrace_reduction_minimal_baseChange W p h]

end Integral

end WeierstrassCurve
