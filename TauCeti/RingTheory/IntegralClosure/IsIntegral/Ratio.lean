/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic ratio descent for integral elements

Unit reflection and constant-term proportionality for elements integral over a base field
$`K \subseteq R` inside a faithful $`R`-algebra integral domain $`L`.

## Main results

* {forward}`IsIntegral.isUnit_of_isIntegral_eq_mul`: unit reflection for a nonzero integral element
  $`x = z \cdot v`.
* {forward}`IsIntegral.mul_eq_of_isIntegral_of_mul_eq_add_mul`,
  {forward}`IsIntegral.ne_zero_of_isIntegral_of_mul_eq_add_mul`: constant-term proportionality and
  nonvanishing from $`\gamma_0 = a \cdot \gamma_1` and $`p \cdot \gamma_l = w_l + z \cdot u_l`.

## Provenance

Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Crystalline/FixedRatios.lean][FixedRatios]
({forward (full := IsIntegral.isUnit_of_isIntegral_eq_mul)}`isUnit_of_isIntegral_eq_mul`, the
source's lemma deducing a ratio identity from an identity of powers, and the source's lemma on the
existence of such a ratio), generalized to arbitrary commutative rings and integral domains.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FixedRatios]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/FixedRatios.lean
-/

public section

namespace IsIntegral

section IntegralRatio

variable {K R L : Type*} [Field K] [CommRing R] [CommRing L] [IsDomain L]
  [Algebra K R] [Algebra R L] [Algebra K L] [IsScalarTower K R L] [FaithfulSMul R L]

/-- If a nonzero element {lean}`x` integral over a field $`K \subseteq R` factors as
{lean}`algebraMap R L z * v` with $`z : R` and $`v : L` integral over {lean}`R`, then {lean}`z` is a
unit of {lean}`R`. -/
theorem isUnit_of_isIntegral_eq_mul {x v : L} {z : R}
    (hx : IsIntegral K x) (hx₀ : x ≠ 0) (hv : IsIntegral R v)
    (hx_eq : x = algebraMap R L z * v) : IsUnit z := by
  let S : Subalgebra K L := (integralClosure R L).restrictScalars K
  have hxS : IsIntegral K (⟨x, hx.tower_top⟩ : S) :=
    (isIntegral_algHom_iff S.val Subtype.val_injective).mp hx
  obtain ⟨u, hu⟩ := (hxS.isUnit (mt (congrArg Subtype.val) hx₀)).exists_left_inv
  have : FaithfulSMul R (integralClosure R L) := .tower_bot R _ L
  refine .of_map (algebraMap R (integralClosure R L)) z
    (.of_mul_eq_one ⟨u.val * v, u.property.mul hv⟩ (Subtype.ext ?_))
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, OneMemClass.coe_one]
  rw [mul_left_comm, ← hx_eq]
  simpa using congrArg Subtype.val hu

/-- If $`\gamma_0 = a \cdot \gamma_1` in {lean}`L` and $`p \cdot \gamma_l = w_l + z \cdot u_l`
($`l = 0, 1`), with $`a, w_0, w_1` integral over $`K \subseteq R` and {lean}`z` not a unit of
{lean}`R`, then $`a \cdot w_1 = w_0`. -/
theorem mul_eq_of_isIntegral_of_mul_eq_add_mul {a w₀ w₁ : L} {p z γ₀ γ₁ u₀ u₁ : R}
    (ha : IsIntegral K a) (hw₀ : IsIntegral K w₀) (hw₁ : IsIntegral K w₁) (hz : ¬ IsUnit z)
    (hγ : algebraMap R L γ₀ = a * algebraMap R L γ₁)
    (h₀ : algebraMap R L (p * γ₀) = w₀ + algebraMap R L (z * u₀))
    (h₁ : algebraMap R L (p * γ₁) = w₁ + algebraMap R L (z * u₁)) :
    a * w₁ = w₀ := by
  by_contra h_ne
  have h_eq : a * w₁ - w₀ = algebraMap R L z * (algebraMap R L u₀ - algebraMap R L u₁ * a) := by
    have hp : algebraMap R L (p * γ₀) = a * algebraMap R L (p * γ₁) := by
      rw [map_mul, map_mul, hγ]; ring
    rw [h₀, h₁, map_mul, map_mul] at hp
    linear_combination -hp
  exact hz (isUnit_of_isIntegral_eq_mul ((ha.mul hw₁).sub hw₀) (sub_ne_zero.mpr h_ne)
    (isIntegral_algebraMap.sub (isIntegral_algebraMap.mul ha.tower_top)) h_eq)

/-- Under the hypotheses of {name}`mul_eq_of_isIntegral_of_mul_eq_add_mul` with $`w_0, w_1 : R`, if
{lean}`z` and {lean}`p` are coprime in {lean}`R` and {lean}`z` does not divide both {lean}`γ₀` and
{lean}`γ₁`, then $`w_1 \ne 0`. -/
theorem ne_zero_of_isIntegral_of_mul_eq_add_mul {a : L} {w₀ w₁ p z γ₀ γ₁ u₀ u₁ : R}
    (ha : IsIntegral K a) (hw₀ : IsIntegral K (algebraMap R L w₀))
    (hp : IsCoprime z p) (h_not_dvd : ¬ (z ∣ γ₀ ∧ z ∣ γ₁))
    (hγ : algebraMap R L γ₀ = a * algebraMap R L γ₁)
    (h₀ : p * γ₀ = w₀ + z * u₀) (h₁ : p * γ₁ = w₁ + z * u₁) :
    w₁ ≠ 0 := by
  intro hw₁_zero
  have hw₁ : IsIntegral K (algebraMap R L w₁) := by
    rw [hw₁_zero, map_zero]
    exact isIntegral_zero
  have h_aw : a * algebraMap R L w₁ = algebraMap R L w₀ :=
    mul_eq_of_isIntegral_of_mul_eq_add_mul ha hw₀ hw₁ (fun hu ↦ h_not_dvd ⟨hu.dvd, hu.dvd⟩) hγ
      (by simpa using congrArg (algebraMap R L) h₀)
      (by simpa using congrArg (algebraMap R L) h₁)
  have hw₀_R : w₀ = 0 :=
    FaithfulSMul.algebraMap_injective R L (by simpa [hw₁_zero] using h_aw.symm)
  rw [hw₀_R, zero_add] at h₀
  rw [hw₁_zero, zero_add] at h₁
  exact h_not_dvd ⟨hp.dvd_of_dvd_mul_left ⟨u₀, h₀⟩, hp.dvd_of_dvd_mul_left ⟨u₁, h₁⟩⟩

end IntegralRatio

end IsIntegral
