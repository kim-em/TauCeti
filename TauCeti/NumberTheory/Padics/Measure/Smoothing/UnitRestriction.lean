/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.AmiceOperators
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.PadicUnit
public import TauCeti.NumberTheory.Padics.Measure.Translation
import TauCeti.NumberTheory.Padics.Measure.FrobeniusTrace
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The smoothed Bernoulli measure of a $`p`-adic unit on the units

For a unit $`u` of $`\mathbb{Z}_p`, let $`\mu_u` (that is, {name}`Units.padicSmoothedMeasure`
applied to $`u`) be the smoothed Bernoulli measure on $`\mathbb{Z}_p`, the integral measure whose
Amice transform is the binomial smoothing series $`F_u`, characterized by $`T q_u F_u = q_u - u` for
$`q_u = ((1 + T)^u - 1) / T`. This file shows that $`\mu_u` is fixed by the operator $`\psi`, and
deduces that its unit restriction $`\rho_u = (1 - \varphi \psi) \mu_u` is $`\mu_u - \varphi \mu_u`,
so that its moments acquire the Euler factor at $`p`:

$`\rho_u (x^k) = (1 - p^k) (1 - u^{k + 1}) B_{k+1} / (k + 1)`.

Up to the smoothing factor $`1 - u^{k + 1}` and the sign $`(-1)^k`, these are the values
$`(1 - p^k) \zeta(-k)` that the Kubota–Leopoldt zeta function interpolates. The numerators of the
zeta pseudomeasure built from $`\rho_u` are in
{module -checked}`TauCeti.NumberTheory.Padics.Measure.Smoothing.Numerator`.

The invariance $`\psi \mu_u = \mu_u` is proved on Amice transforms. Since $`\psi` is semilinear,
$`\psi ((1 + T)^{p u} F) = (1 + T)^u \psi F` ({name}`TauCeti.psiSeries_binomialSeries_mul_mul`), the
series $`\psi F_u` satisfies $`((1 + T)^u - 1) \psi F_u = \psi (((1 + T)^{p u} - 1) F_u)`. Writing
$`(1 + T)^{p u} - 1 = S ((1 + T)^u - 1)` with $`S = \sum_{j < p} (1 + T)^{j u}`, the right side is
$`\psi (S q_u) - u \psi S = \psi q_{p u} - u = q_u - u`: $`\psi` kills $`(1 + T)^{j u}` for
$`0 < j < p`, and $`\psi q_{p u} = q_u` follows from $`q_{p u} = f_p \cdot q_u((1 + T)^p - 1)` and
the projection formula {name}`TauCeti.psiSeries_phi_mul`. By uniqueness of the smoothing series,
$`\psi F_u = F_u`. No inverse of $`T` is used.

## Main results

* {forward}`TauCeti.psiSeries_binomialCyclotomicSeries_mul`: $`\psi q_{p u} = q_u` for every
  $`u \in \mathbb{Z}_p`.
* {forward}`TauCeti.psiSeries_binomialSmoothingSeries`: $`\psi F_u = F_u` for every unit $`u` of
  $`\mathbb{Z}_p`.
* {forward}`Units.psiMeasure_padicSmoothedMeasure`: $`\psi \mu_u = \mu_u`.
* {forward}`Units.unitRestriction_padicSmoothedMeasure`: $`\rho_u = \mu_u - \varphi \mu_u`.
* {forward}`Units.amiceTransform_unitRestriction_padicSmoothedMeasure`: the Amice transform of
  $`\rho_u` is $`F_u - F_u ((1 + T)^p - 1)`.
* {forward}`Units.ordinaryMoment_unitRestriction_padicSmoothedMeasure`: the moments of $`\rho_u`.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, Essential Number
  Theory 4 (2025), Lemma 4.7, Proposition 4.8 and equation (4-3).
-/

public noncomputable section

open Finset PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

open AbstractMeasure

/-- $`\psi` kills every power $`(1 + T)^{j u}` with $`0 < j < p` when {lean}`u` is a unit of
$`\mathbb{Z}_p`, so it sends the sum of these powers over $`j < p` to $`1`. -/
private theorem psiSeries_sum_binomialSeries_pow {u : ℤ_[p]} (hu : IsUnit u) :
    psiSeries p (∑ j ∈ range p, binomialSeries ℤ_[p] u ^ j) = 1 := by
  have hp := (Fact.out : p.Prime)
  rw [map_sum, sum_eq_single_of_mem 0 (mem_range.2 hp.pos)]
  · simp
  · intro j hj hj0
    rw [← binomialPow_one_add_X, pow_binomialPow (by simp), binomialPow_one_add_X,
      psiSeries_binomialSeries_of_not_dvd]
    -- the side condition `¬ p ∣ j • u`
    rw [nsmul_eq_mul, hu.dvd_mul_right, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_natCast_iff,
      pow_one]
    exact fun h ↦ hj0 (Nat.eq_zero_of_dvd_of_lt h (mem_range.1 hj))

/-- $`\psi` sends the binomial cyclotomic series $`q_{p u}` to $`q_u`, for every
$`u \in \mathbb{Z}_p`. -/
theorem psiSeries_binomialCyclotomicSeries_mul (u : ℤ_[p]) :
    psiSeries p (binomialCyclotomicSeries ℤ_[p] ((p : ℤ_[p]) * u)) =
      binomialCyclotomicSeries ℤ_[p] u := by
  -- `q_(p u) = f_p · q_u((1 + T) ^ p - 1)`, and `ψ f_p = 1`
  have hp : psiSeries p (cyclotomicSeries p) = 1 := by
    simpa [cyclotomicSeries_def] using psiSeries_sum_binomialSeries_pow (p := p) isUnit_one
  rw [binomialCyclotomicSeries_mul, binomialSeries_nat, binomialCyclotomicSeries_natCast,
    mul_comm, psiSeries_phi_mul, hp, mul_one]

/-- *$`\psi` fixes the binomial smoothing series*: for a unit {lean}`u` of $`\mathbb{Z}_p`,
$`\psi F_u = F_u`. -/
theorem psiSeries_binomialSmoothingSeries {u : ℤ_[p]} (hu : IsUnit (algebraMap ℤ_[p] ℤ_[p] u)) :
    psiSeries p (binomialSmoothingSeries u hu) = binomialSmoothingSeries u hu := by
  set F := binomialSmoothingSeries u hu
  set S : ℤ_[p]⟦X⟧ := ∑ j ∈ range p, binomialSeries ℤ_[p] u ^ j
  -- `(1 + T) ^ (p u) - 1 = S ((1 + T) ^ u - 1)`, hence `q_(p u) = S q_u`
  have hS : S * (binomialSeries ℤ_[p] u - 1) = binomialSeries ℤ_[p] ((p : ℤ_[p]) * u) - 1 := by
    rw [geom_sum_mul, ← binomialPow_one_add_X, pow_binomialPow (by simp), binomialPow_one_add_X,
      nsmul_eq_mul]
  have hSq : S * binomialCyclotomicSeries ℤ_[p] u =
      binomialCyclotomicSeries ℤ_[p] ((p : ℤ_[p]) * u) := X_mul_cancel <| by
    rw [mul_left_comm, X_mul_binomialCyclotomicSeries, hS, X_mul_binomialCyclotomicSeries]
  -- multiplying the defining equation `((1 + T) ^ u - 1) F = q_u - u` of `F` by `S`
  have hF := binomialSmoothingSeries_spec u hu
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hF
  have hSF : (binomialSeries ℤ_[p] ((p : ℤ_[p]) * u) - 1) * F =
      binomialCyclotomicSeries ℤ_[p] ((p : ℤ_[p]) * u) - C u * S := by
    rw [← hS, ← hSq, ← X_mul_binomialCyclotomicSeries]
    linear_combination S * hF
  -- semilinearity of `ψ`: `ψ (((1 + T) ^ (p u) - 1) G) = ((1 + T) ^ u - 1) ψ G`
  have hψ (G : ℤ_[p]⟦X⟧) : psiSeries p ((binomialSeries ℤ_[p] ((p : ℤ_[p]) * u) - 1) * G) =
      (binomialSeries ℤ_[p] u - 1) * psiSeries p G := by
    rw [sub_one_mul, map_sub, psiSeries_binomialSeries_mul_mul, sub_one_mul]
  -- apply `ψ` to `hSF`: it sends `q_(p u)` to `q_u` and `S` to `1`
  rw [eq_binomialSmoothingSeries_iff, X_mul_binomialCyclotomicSeries, Algebra.algebraMap_self,
    RingHom.id_apply, ← hψ, hSF, map_sub, psiSeries_binomialCyclotomicSeries_mul,
    ← smul_eq_C_mul, map_smul, psiSeries_sum_binomialSeries_pow (by simpa using hu),
    smul_eq_C_mul, mul_one]

end TauCeti

namespace Units

open AbstractMeasure TauCeti

/-- *$`\psi` fixes the smoothed Bernoulli measure of a {lean}`p`-adic unit*: $`\psi \mu_u = \mu_u`.
-/
@[simp]
theorem psiMeasure_padicSmoothedMeasure (u : ℤ_[p]ˣ) :
    psiMeasure (padicSmoothedMeasure u) = padicSmoothedMeasure u := by
  refine injective_amiceTransform ?_
  rw [← psiSeries_amiceTransform, amiceTransform_padicSmoothedMeasure,
    psiSeries_binomialSmoothingSeries]

/-- The unit restriction of the smoothed Bernoulli measure of {lean}`u` is $`\mu_u - \varphi \mu_u`.
-/
theorem unitRestriction_padicSmoothedMeasure (u : ℤ_[p]ˣ) :
    unitRestriction (padicSmoothedMeasure u) =
      padicSmoothedMeasure u - phiMeasure (padicSmoothedMeasure u) := by
  rw [unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, psiMeasure_padicSmoothedMeasure]

/-- The unit restriction of the smoothed Bernoulli measure of {lean}`u` integrates {lean}`f` to
$`\mu_u f - (\varphi \mu_u) f`. -/
theorem unitRestriction_padicSmoothedMeasure_apply (u : ℤ_[p]ˣ) (f : C(ℤ_[p], ℤ_[p])) :
    unitRestriction (padicSmoothedMeasure u) f =
      padicSmoothedMeasure u f - phiMeasure (padicSmoothedMeasure u) f := by
  rw [eq_sub_iff_add_eq, ← add_apply, unitRestriction_padicSmoothedMeasure, sub_add_cancel]

/-- The Amice transform of the unit restriction of the smoothed Bernoulli measure of {lean}`u` is
$`F_u - F_u ((1 + T)^p - 1)`. -/
theorem amiceTransform_unitRestriction_padicSmoothedMeasure (u : ℤ_[p]ˣ) :
    (unitRestriction (padicSmoothedMeasure u)).amiceTransform =
      binomialSmoothingSeries (A := ℤ_[p]) (u : ℤ_[p]) (by simp) -
        (binomialSmoothingSeries (A := ℤ_[p]) (u : ℤ_[p]) (by simp)).subst
          ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) := by
  rw [unitRestriction_padicSmoothedMeasure, map_sub, amiceTransform_phiMeasure,
    amiceTransform_padicSmoothedMeasure]

/-- The unit restriction of the smoothed Bernoulli measure of {lean}`u` has total mass zero. -/
theorem unitRestriction_padicSmoothedMeasure_apply_one (u : ℤ_[p]ˣ) :
    unitRestriction (padicSmoothedMeasure u) 1 = 0 := by
  rw [unitRestriction_padicSmoothedMeasure_apply, phiMeasure_apply_one, sub_self]

/-- *Moments of the smoothed Bernoulli measure of {lean}`u` on the units*: in $`\mathbb{Q}_p`, the
unit restriction of $`\mu_u` has moments $`(1 - p^k) (1 - u^{k + 1}) B_{k+1} / (k + 1)`, with
Mathlib's {name}`bernoulli` (so $`B_1 = -1/2`). -/
theorem ordinaryMoment_unitRestriction_padicSmoothedMeasure (u : ℤ_[p]ˣ) (k : ℕ) :
    (unitRestriction (padicSmoothedMeasure u) (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  rw [unitRestriction_padicSmoothedMeasure_apply, phiMeasure_apply_id_pow, PadicInt.coe_sub,
    PadicInt.coe_mul, ordinaryMoment_padicSmoothedMeasure]
  push_cast
  ring

end Units

section Examples

open AbstractMeasure Units

/-- At `p = 3` and `u = 2` the unit restriction of the smoothed measure has first moment `1/2`,
although the smoothed measure itself has first moment `-1/4`. -/
example (u : ℤ_[3]ˣ) (hu : (u : ℤ_[3]) = (2 : ℕ)) :
    (unitRestriction (padicSmoothedMeasure u) (ContinuousMap.id ℤ_[3] ^ 1) : ℚ_[3]) = 1 / 2 := by
  rw [ordinaryMoment_unitRestriction_padicSmoothedMeasure, hu, PadicInt.coe_natCast,
    bernoulli_two]
  norm_num

end Examples
