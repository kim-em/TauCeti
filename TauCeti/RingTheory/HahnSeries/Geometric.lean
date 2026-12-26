/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.PowerSeries.WellKnown
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric series of a positive monomial in Hahn series

Let $`\Gamma` be a partially ordered cancellative additive monoid and $`0 < g`. The multiples
$`n \cdot g` form an ordered copy of $`\mathbb{N}` in $`\Gamma`, so substituting the monomial $`t^g`
for $`X` is an injective ring homomorphism from $`R[\![X]\!]` to
$`R[\![\Gamma]\!]`. It carries the geometric series identity
$`(1 - r X) (1 + r X + r^2 X^2 + \cdots) = 1` to Hahn series: $`1 - r t^g` is a unit with inverse
$`\sum_n r^n t^{n \cdot g}`.

Mathlib proves the invertibility of such series when $`\Gamma` is linearly ordered
({name (scope := "Mathlib.RingTheory.HahnSeries.Summable")}`HahnSeries.isUnit_of_orderTop_pos`).
Exponents ordered by a cone, as for characters of representations, are only partially ordered, and
this file covers that case.

## Main definitions

* {forward}`HahnSeries.ofPowerSeriesSingle` applied to $`hg`: the ring homomorphism from
  $`R[\![X]\!]` to $`R[\![\Gamma]\!]` sending $`X` to $`t^g`, for
  $`0 < g`.

## Main results

* {forward}`HahnSeries.ofPowerSeriesSingle_X`: it sends $`X` to {name}`HahnSeries.single` $`g` $`1`.
* {forward}`HahnSeries.coeff_ofPowerSeriesSingle_nsmul` and
  {forward}`HahnSeries.coeff_ofPowerSeriesSingle_of_forall_ne`: its coefficients.
* {forward}`HahnSeries.one_sub_single_mul_ofPowerSeriesSingle_mk_pow`:
  $`(1 - r t^g) \cdot \sum_n r^n t^{n \cdot g} = 1`.
* {forward}`HahnSeries.isUnit_one_sub_single`: $`1 - r t^g` is a unit.
-/

public section

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] {g : Γ}

section Semiring

variable [Semiring R]

/-- For $`0 < g`, taking multiples of {lean}`g` is strictly monotone. -/
private theorem strictMono_multiplesHom (hg : 0 < g) : StrictMono (multiplesHom Γ g) :=
  nsmul_left_strictMono hg

variable (R) in
/-- For $`0 < g`, the ring homomorphism from $`R[\![X]\!]` to
$`R[\![\Gamma]\!]` substituting the monomial $`t^g` for $`X`: it moves the coefficient
of $`X^n` to the exponent $`n \cdot g`. -/
noncomputable def ofPowerSeriesSingle (hg : 0 < g) : PowerSeries R →+* R⟦Γ⟧ :=
  (embDomainRingHom (multiplesHom Γ g) (strictMono_multiplesHom hg).injective
    fun _ _ ↦ (strictMono_multiplesHom hg).le_iff_le).comp toPowerSeries.symm.toRingHom

/-- The coefficient of {lean}`ofPowerSeriesSingle R hg f` at $`n \cdot g` is the {lean}`n`-th
coefficient of {lean}`f`. -/
@[simp]
theorem coeff_ofPowerSeriesSingle_nsmul (hg : 0 < g) (f : PowerSeries R) (n : ℕ) :
    (ofPowerSeriesSingle R hg f).coeff (n • g) = PowerSeries.coeff n f := by
  rw [ofPowerSeriesSingle, RingHom.comp_apply, embDomainRingHom_apply, ← multiplesHom_apply,
    embDomain_mk_coeff]
  simp

/-- {lean}`ofPowerSeriesSingle R hg f` vanishes away from the multiples of {lean}`g`. -/
theorem coeff_ofPowerSeriesSingle_of_forall_ne (hg : 0 < g) (f : PowerSeries R) {a : Γ}
    (ha : ∀ n : ℕ, n • g ≠ a) : (ofPowerSeriesSingle R hg f).coeff a = 0 := by
  rw [ofPowerSeriesSingle, RingHom.comp_apply, embDomainRingHom_apply]
  exact embDomain_of_notMem_range fun ⟨n, hn⟩ ↦ ha n hn

/-- Substituting $`t^g` for $`X` is injective. -/
theorem ofPowerSeriesSingle_injective (hg : 0 < g) :
    Function.Injective (ofPowerSeriesSingle R hg) := by
  intro f f' h
  ext n
  rw [← coeff_ofPowerSeriesSingle_nsmul hg, h, coeff_ofPowerSeriesSingle_nsmul]

/-- {lean}`ofPowerSeriesSingle R hg` sends $`X` to the monomial $`t^g`. -/
@[simp]
theorem ofPowerSeriesSingle_X (hg : 0 < g) :
    ofPowerSeriesSingle R hg PowerSeries.X = single g 1 := by
  have hX : toPowerSeries.symm (PowerSeries.X : PowerSeries R) = single 1 1 := by
    ext n
    simp [PowerSeries.coeff_X, coeff_single]
  simp [ofPowerSeriesSingle, hX, embDomain_single]

/-- {lean}`ofPowerSeriesSingle R hg` sends constants to constants. -/
@[simp]
theorem ofPowerSeriesSingle_C (hg : 0 < g) (r : R) :
    ofPowerSeriesSingle R hg (PowerSeries.C r) = C r := by
  have hC : toPowerSeries.symm (PowerSeries.C r) = C r := by
    ext n
    simp [PowerSeries.coeff_C, coeff_single]
  simp [ofPowerSeriesSingle, hC]

end Semiring

section CommRing

variable [CommRing R]

/-- *The geometric series of a positive monomial*: for $`0 < g`,
$`(1 - r t^g) \cdot \sum_n r^n t^{n \cdot g} = 1`. -/
theorem one_sub_single_mul_ofPowerSeriesSingle_mk_pow (hg : 0 < g) (r : R) :
    (1 - single g r) * ofPowerSeriesSingle R hg (PowerSeries.mk fun n ↦ r ^ n) = 1 := by
  have h := congrArg (PowerSeries.rescale r) (PowerSeries.mk_one_mul_one_sub_eq_one R)
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_mk,
    Pi.one_apply, mul_one] at h
  simpa [single_mul_single, mul_comm] using congrArg (ofPowerSeriesSingle R hg) h

/-- For $`0 < g`, the series $`1 - r t^g` is a unit, with inverse $`\sum_n r^n t^{n \cdot g}`. -/
theorem isUnit_one_sub_single (hg : 0 < g) (r : R) : IsUnit (1 - single g r) :=
  IsUnit.of_mul_eq_one _ (one_sub_single_mul_ofPowerSeriesSingle_mk_pow hg r)

end CommRing

end HahnSeries
