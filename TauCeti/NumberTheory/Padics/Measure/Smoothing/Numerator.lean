/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.PadicUnit
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
import TauCeti.NumberTheory.Padics.Measure.CharacterIntegral
import TauCeti.NumberTheory.Padics.Measure.Smoothing.UnitRestriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The numerators of the smoothed Bernoulli measures of $`p`-adic units

For a unit $`u` of $`\mathbb{Z}_p`, let $`\mu_u` = {name}`Units.padicSmoothedMeasure` $`u` be the
smoothed Bernoulli measure, the integral measure on $`\mathbb{Z}_p` whose Amice transform $`F_u`
solves $`T q_u F_u = q_u - u` for $`q_u = ((1 + T)^u - 1) / T`. This file defines the two numerators
obtained from $`\mu_u` on the units:

* $`\nu_u` = {forward}`Units.padicSmoothedNumerator` $`u = J \mu_u`, the restriction of $`\mu_u` to
  $`\mathbb{Z}_p^x` weighted by $`x^{-1}`, a measure on $`\mathbb{Z}_p` supported on
  $`\mathbb{Z}_p^x`;
* $`\lambda_u` = {forward}`Units.padicIntrinsicNumerator` $`u`, the same measure on the unit group
  $`\mathbb{Z}_p^x` itself, whose extension by zero is $`\nu_u`.

Because $`\psi \mu_u = \mu_u`, the unit restriction of $`\mu_u` is $`\mu_u - \varphi \mu_u`
({name}`Units.unitRestriction_padicSmoothedMeasure`), so its moments acquire the Euler factor at
$`p`, and the positive moments of the numerators are

$`\lambda_u(x^{k + 1}) = \nu_u(x^{k + 1}) = (1 - p^k)(1 - u^{k + 1}) B_{k+1} / (k + 1)`.

Up to the smoothing factor $`1 - u^{k + 1}` and the sign $`(-1)^k`, these are the values
$`(1 - p^k) \zeta(-k)` that the Kubota–Leopoldt zeta function interpolates: $`\lambda_u` is the
numerator of the zeta pseudomeasure in its presentation with denominator $`\delta_u - 1`.

The numerators satisfy the cocycle relations

$`\nu_{u v} = \nu_u + \sigma_u \nu_v`,  $`\lambda_{u v} = \lambda_u + \delta_u * \lambda_v`,

where $`\sigma_u` is pushforward by multiplication by $`u` and $`*` is convolution on
$`\mathbb{Z}_p^x`. They come from the measure cocycle $`\mu_{u v} = \mu_u + u \sigma_u \mu_v`, since
weighting by $`x^{-1}` turns $`\sigma_u` into $`u^{-1} \sigma_u` and so cancels the scalar $`u`.
Commutativity of $`\mathbb{Z}_p^x` then gives the cross-relation
$`(\delta_v - 1) \lambda_u = (\delta_u - 1) \lambda_v`, which makes the quotient
$`\lambda_u / (\delta_u - 1)` independent of $`u`.

## Main definitions

* {forward}`Units.padicSmoothedNumerator` $`u`: the inverse-weight numerator $`\nu_u = J \mu_u` on
  $`\mathbb{Z}_p`.
* {forward}`Units.padicIntrinsicNumerator` $`u`: the numerator $`\lambda_u` on $`\mathbb{Z}_p^x`.

## Main results

* {forward}`Units.weight_id_padicSmoothedNumerator`: $`x \nu_u` is the unit restriction of $`\mu_u`.
* {forward}`Units.ordinaryMoment_padicSmoothedNumerator`,
  {forward}`Units.ordinaryMoment_padicIntrinsicNumerator`: the positive moments of $`\nu_u` and
  $`\lambda_u`.
* {forward}`Units.map_unitsVal_padicIntrinsicNumerator`: the extension of $`\lambda_u` by zero is
  $`\nu_u`.
* {forward}`Units.padicSmoothedNumerator_mul`, {forward}`Units.padicIntrinsicNumerator_mul`: the
  cocycles.
* {forward}`Units.padicIntrinsicNumerator_cross`:
  $`(\delta_v - 1) \lambda_u = (\delta_u - 1) \lambda_v`.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, Essential Number
  Theory 4 (2025), Lemma 4.7, Proposition 4.8, equation (4-3) and §4.3.
-/

public noncomputable section

open PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace Units

open AbstractMeasure TauCeti

/-! ### The inverse-weight numerator on $`\mathbb{Z}_p` -/

/-- The *inverse-weight numerator* $`\nu_u = J \mu_u` of the smoothed Bernoulli measure of a
{lean}`p`-adic unit {lean}`u`: the restriction of $`\mu_u` to $`\mathbb{Z}_p^x`, weighted by
$`x^{-1}`. It is a measure on $`\mathbb{Z}_p` supported on $`\mathbb{Z}_p^x`
({forward}`Units.restrictMultiples_padicSmoothedNumerator`), with $`x \nu_u` the unit restriction of
$`\mu_u` ({forward}`Units.weight_id_padicSmoothedNumerator`). -/
def padicSmoothedNumerator (u : ℤ_[p]ˣ) : D(ℤ_[p], ℤ_[p]) :=
  inverseWeight (padicSmoothedMeasure u)

/-- $`\nu_u` is $`J \mu_u`. -/
theorem padicSmoothedNumerator_def (u : ℤ_[p]ˣ) :
    padicSmoothedNumerator u = inverseWeight (padicSmoothedMeasure u) :=
  (rfl)

/-- $`\nu_u` integrates {lean}`f` to $`\mu_u(x^{-1} f)`, where $`x^{-1}` is extended by $`0` on
$`p\mathbb{Z}_p`.
-/
theorem padicSmoothedNumerator_apply (u : ℤ_[p]ˣ) (f : C(ℤ_[p], ℤ_[p])) :
    padicSmoothedNumerator u f = padicSmoothedMeasure u (ringInverse p ℤ_[p] * f) := by
  rw [padicSmoothedNumerator_def, inverseWeight_apply]

/-- $`\nu_u` is supported on $`\mathbb{Z}_p^x`: its restriction to $`p\mathbb{Z}_p` vanishes. -/
@[simp]
theorem restrictMultiples_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    restrictMultiples (padicSmoothedNumerator u) = 0 :=
  restrictMultiples_inverseWeight _

/-- $`\nu_u` is its own restriction to $`\mathbb{Z}_p^x`. -/
@[simp]
theorem unitRestriction_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    unitRestriction (padicSmoothedNumerator u) = padicSmoothedNumerator u :=
  (unitRestriction_eq_self_iff_restrictMultiples_eq_zero _).2
    (restrictMultiples_padicSmoothedNumerator u)

/-- $`\psi` kills $`\nu_u`, as it kills every measure supported on $`\mathbb{Z}_p^x`. -/
@[simp]
theorem psiMeasure_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    psiMeasure (padicSmoothedNumerator u) = 0 :=
  psiMeasure_inverseWeight _

/-- Weighting $`\nu_u` by the coordinate $`x` gives the unit restriction of $`\mu_u`. -/
theorem weight_id_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    weight (ContinuousMap.id ℤ_[p]) (padicSmoothedNumerator u) =
      unitRestriction (padicSmoothedMeasure u) := by
  have hid : (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], ℤ_[p])) = ContinuousMap.id ℤ_[p] := by
    ext x
    simp
  rw [← hid, padicSmoothedNumerator_def, weight_id_smul_one_inverseWeight]

/-- *Moments of the inverse-weight numerator*: in $`\mathbb{Q}_p`,
$`\nu_u (x^{k + 1}) = (1 - p^k) (1 - u^{k + 1}) B_{k+1} / (k + 1)`. -/
theorem ordinaryMoment_padicSmoothedNumerator (u : ℤ_[p]ˣ) (k : ℕ) :
    (padicSmoothedNumerator u (ContinuousMap.id ℤ_[p] ^ (k + 1)) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  rw [← ordinaryMoment_unitRestriction_padicSmoothedMeasure, ← weight_id_padicSmoothedNumerator,
    weight_apply, pow_succ']

/-- At the unit $`1` the numerator vanishes, since $`\mu_1 = 0`. -/
@[simp]
theorem padicSmoothedNumerator_one : padicSmoothedNumerator (1 : ℤ_[p]ˣ) = 0 := by
  rw [padicSmoothedNumerator_def, padicSmoothedMeasure_one, map_zero]

/-- At the unit $`-1` the numerator vanishes, although $`\mu_{-1} = -\delta_0` does not: $`\delta_0`
is supported on $`p\mathbb{Z}_p`. -/
@[simp]
theorem padicSmoothedNumerator_neg_one : padicSmoothedNumerator (-1 : ℤ_[p]ˣ) = 0 := by
  rw [padicSmoothedNumerator_def, padicSmoothedMeasure_neg_one, map_neg,
    inverseWeight_dirac_of_dvd (dvd_zero _), neg_zero]

/-- *The cocycle of the inverse-weight numerators*: $`\nu_{u v} = \nu_u + \sigma_u \nu_v`, where
$`\sigma_u` is the pushforward by multiplication by {lean}`u`. Unlike the measure cocycle
{name}`Units.padicSmoothedMeasure_mul`, there is no scalar factor {lean}`u`. -/
theorem padicSmoothedNumerator_mul (u v : ℤ_[p]ˣ) :
    padicSmoothedNumerator (u * v) = padicSmoothedNumerator u +
      AbstractMeasure.map (ContinuousMap.mulLeft (u : ℤ_[p])) (padicSmoothedNumerator v) := by
  rw [padicSmoothedNumerator_def, padicSmoothedMeasure_mul, map_add, map_smul,
    inverseWeight_map_mulLeft_unit]
  -- the scalar `u` cancels the factor `u⁻¹` from weighting by `x⁻¹`
  simp [smul_smul, padicSmoothedNumerator_def]

/-! ### The intrinsic numerator on $`\mathbb{Z}_p^x` -/

/-- The *intrinsic numerator* $`\lambda_u` of the smoothed Bernoulli measure of a {lean}`p`-adic
unit {lean}`u`: the inverse-weight numerator $`\nu_u` as a measure on the unit group
$`\mathbb{Z}_p^x`. Its extension by zero to $`\mathbb{Z}_p` is $`\nu_u`
({forward}`Units.map_unitsVal_padicIntrinsicNumerator`). -/
def padicIntrinsicNumerator (u : ℤ_[p]ˣ) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  restrictUnits (padicSmoothedNumerator u)

/-- $`\lambda_u` is the restriction of $`\nu_u` to the unit group. -/
theorem padicIntrinsicNumerator_def (u : ℤ_[p]ˣ) :
    padicIntrinsicNumerator u = restrictUnits (padicSmoothedNumerator u) :=
  (rfl)

/-- *Extension by zero*: the pushforward of $`\lambda_u` along the inclusion
$`\mathbb{Z}_p^x \to \mathbb{Z}_p` is $`\nu_u`. -/
@[simp]
theorem map_unitsVal_padicIntrinsicNumerator (u : ℤ_[p]ˣ) :
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (padicIntrinsicNumerator u) =
      padicSmoothedNumerator u := by
  rw [padicIntrinsicNumerator_def, map_unitsVal_restrictUnits,
    unitRestriction_padicSmoothedNumerator]

/-- *Moments of the intrinsic numerator*: in $`\mathbb{Q}_p`,
$`\lambda_u(x^{k + 1}) = (1 - p^k)(1 - u^{k + 1}) B_{k+1} / (k + 1)`. -/
theorem ordinaryMoment_padicIntrinsicNumerator (u : ℤ_[p]ˣ) (k : ℕ) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter p (k + 1)).toContinuousMap : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  have h : (ContinuousMap.id ℤ_[p] ^ (k + 1)).comp ⟨Units.val, Units.continuous_val⟩ =
      (PadicInt.unitsPowCharacter p (k + 1)).toContinuousMap := by
    ext x
    simp
  rw [← ordinaryMoment_padicSmoothedNumerator, ← map_unitsVal_padicIntrinsicNumerator, map_apply,
    h]

/-- At the unit $`1` the intrinsic numerator vanishes. -/
@[simp]
theorem padicIntrinsicNumerator_one : padicIntrinsicNumerator (1 : ℤ_[p]ˣ) = 0 := by
  rw [padicIntrinsicNumerator_def, padicSmoothedNumerator_one, map_zero]

/-- At the unit $`-1` the intrinsic numerator vanishes. This does not make $`\delta_{-1} - 1` a
smoothing denominator: it is a zero divisor. -/
@[simp]
theorem padicIntrinsicNumerator_neg_one : padicIntrinsicNumerator (-1 : ℤ_[p]ˣ) = 0 := by
  rw [padicIntrinsicNumerator_def, padicSmoothedNumerator_neg_one, map_zero]

/-- *The cocycle of the intrinsic numerators*: $`\lambda_{u v} = \lambda_u + \delta_u * \lambda_v`,
with $`*` the convolution on $`\mathbb{Z}_p^x`. -/
theorem padicIntrinsicNumerator_mul (u v : ℤ_[p]ˣ) :
    padicIntrinsicNumerator (u * v) =
      padicIntrinsicNumerator u + dirac ℤ_[p] u * padicIntrinsicNumerator v := by
  rw [padicIntrinsicNumerator_def, padicSmoothedNumerator_mul, map_add, restrictUnits_map_mulLeft,
    dirac_mul, padicIntrinsicNumerator_def, padicIntrinsicNumerator_def]

/-- *The cross-relation of the intrinsic numerators*:
$`(\delta_v - 1) \lambda_u = (\delta_u - 1) \lambda_v` in the convolution algebra of
$`\mathbb{Z}_p^x`, where $`1 = \delta_1`. -/
theorem padicIntrinsicNumerator_cross (u v : ℤ_[p]ˣ) :
    (dirac ℤ_[p] v - 1) * padicIntrinsicNumerator u =
      (dirac ℤ_[p] u - 1) * padicIntrinsicNumerator v := by
  have h := padicIntrinsicNumerator_mul u v
  rw [mul_comm u v, padicIntrinsicNumerator_mul] at h
  linear_combination h

end Units

section Examples

open Units

/-- At `p = 3` and `u = 1/2` the intrinsic numerator has second moment
`(1 - 3) (1 - 1/4) B₂ / 2 = -1/8`. -/
example (u : ℤ_[3]ˣ) (hu : ((u : ℤ_[3]) : ℚ_[3]) = 1 / 2) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 3 (1 + 1)).toContinuousMap : ℚ_[3]) =
      -1 / 8 := by
  rw [ordinaryMoment_padicIntrinsicNumerator, hu, bernoulli_two]
  norm_num

/-- At `p = 2` and `u = 3` the intrinsic numerator has second moment `2/3`; omitting the Euler
factor `1 - 2` would give `-2/3`. -/
example (u : ℤ_[2]ˣ) (hu : (u : ℤ_[2]) = (3 : ℕ)) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 2 (1 + 1)).toContinuousMap : ℚ_[2]) =
      2 / 3 := by
  rw [ordinaryMoment_padicIntrinsicNumerator, hu, PadicInt.coe_natCast, bernoulli_two]
  norm_num

/-- At `p = 3` and `u = 2` the intrinsic numerator has first moment `0`, because the Euler factor
`1 - 3⁰` vanishes, although `λ_2` itself is not zero: its second moment is `1/2`. -/
example (u : ℤ_[3]ˣ) (hu : (u : ℤ_[3]) = (2 : ℕ)) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 3 (0 + 1)).toContinuousMap : ℚ_[3]) =
        0 ∧
      (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 3 (1 + 1)).toContinuousMap :
        ℚ_[3]) = 1 / 2 := by
  simp only [ordinaryMoment_padicIntrinsicNumerator, hu, PadicInt.coe_natCast]
  norm_num [bernoulli_two]

end Examples
