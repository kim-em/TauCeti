/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.MvPowerSeries.Derivative

import TauCeti.Algebra.Algebra.NatCast
import scripts.DocRoles

set_option doc.verso true

/-!
# Termwise primitives of multivariate power series

Over a commutative $`\mathbb{Q}`-algebra $`R`, the termwise primitive of $`f = \sum a_v X^v` with
respect to the variable $`X_i` is

```
∫ f dXᵢ = ∑ aᵥ Xᵛ⁺ᵉⁱ / (νᵢ + 1).
```

It is a right inverse of the formal partial derivative $`\partial/\partial X_i`, and it is the
unique series with derivative $`f` that has no terms free of $`X_i`. Rational scalars are needed to
divide by $`\nu_i + 1`: over a ring of characteristic $`p` the series $`X_i^{p - 1}` is not a
derivative, since the derivative of $`X_i^p` vanishes.

## Main definitions

* {forward}`MvPowerSeries.primitive` $`i`: the termwise primitive with respect to $`X_i`, as an
  $`R`-linear map.

## Main results

* {forward}`MvPowerSeries.coeff_primitive` and {forward}`MvPowerSeries.coeff_add_single_primitive`:
  its coefficients.
* {forward}`MvPowerSeries.pderiv_primitive`:
  $`\partial/\partial X_i \left(\int f \, dX_i\right) = f`.
* {forward}`MvPowerSeries.pderiv_primitive_of_ne`: differentiation in another variable commutes with
  termwise integration.
* {forward}`MvPowerSeries.coeff_primitive_pderiv`: $`\int (\partial f/\partial X_i) \, dX_i` is $`f`
  with its terms free of $`X_i` removed.
* {forward}`MvPowerSeries.eq_primitive_iff`: $`g = \int f \, dX_i` iff
  $`\partial g/\partial X_i = f` and $`g` has no terms free of $`X_i`.
* {forward}`MvPowerSeries.primitive_monomial`: $`\int a X^v \, dX_i = a X^{v+e_i} / (\nu_i + 1)`.
-/

public section

namespace MvPowerSeries

open Finsupp

section Semiring

variable {σ R : Type*} [Semiring R] [Algebra ℚ R]

/-- The *termwise primitive* $`\sum a_v X^v \mapsto \sum a_v X^{v+e_i} / (\nu_i + 1)` with respect
to the variable $`X_i`, over a $`\mathbb{Q}`-algebra. Its coefficient at $`\nu` is
$`a_{v-ei} / \nu_i`, which is zero when $`\nu_i = 0`. -/
noncomputable def primitive (i : σ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f n := (n i : ℚ)⁻¹ • coeff (n - single i 1) f
  map_add' f g := by
    ext n
    exact smul_add _ (coeff (n - single i 1) f) (coeff (n - single i 1) g)
  map_smul' r f := by
    ext n
    exact (smul_algebra_smul_comm ((n i : ℚ)⁻¹) r (coeff (n - single i 1) f)).symm

/-- The coefficient of the termwise primitive at $`\nu` is $`a_{v-ei} / \nu_i`. -/
theorem coeff_primitive (i : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (primitive i f) = (n i : ℚ)⁻¹ • coeff (n - single i 1) f :=
  (rfl)

/-- The termwise primitive with respect to $`X_i` has no terms free of $`X_i`. -/
@[simp]
theorem coeff_primitive_of_eq_zero (i : σ) (f : MvPowerSeries σ R) {n : σ →₀ ℕ} (h : n i = 0) :
    coeff n (primitive i f) = 0 := by
  simp [coeff_primitive, h]

/-- The coefficient of the termwise primitive at $`\nu + e_i` is $`a_v / (\nu_i + 1)`. -/
@[simp]
theorem coeff_add_single_primitive (i : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff (n + single i 1) (primitive i f) = ((n i : ℚ) + 1)⁻¹ • coeff n f := by
  simp [coeff_primitive]

/-- The termwise primitive of a monomial: $`\int a X^v \, dX_i = a X^{v+e_i} / (\nu_i + 1)`. -/
@[simp]
theorem primitive_monomial (i : σ) (n : σ →₀ ℕ) (a : R) :
    primitive i (monomial n a) = monomial (n + single i 1) (((n i : ℚ) + 1)⁻¹ • a) := by
  classical
  ext m
  by_cases hm : m i = 0
  · have hne : m ≠ n + single i 1 := fun h ↦ by simp [h] at hm
    rw [coeff_primitive_of_eq_zero i _ hm]
    simp [coeff_monomial, hne]
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + single i 1 := ⟨_, (sub_add_single_one_cancel hm).symm⟩
    simp only [coeff_add_single_primitive, coeff_monomial, add_left_inj]
    split_ifs with h
    · rw [h]
    · exact smul_zero _

/-- The termwise primitive of a constant: $`\int a \, dX_i = a X_i`. -/
@[simp]
theorem primitive_C (i : σ) (a : R) : primitive i (C a) = monomial (single i 1) a := by
  simpa using primitive_monomial i 0 a

/-- The termwise primitive with respect to $`X_i` is injective. -/
theorem primitive_injective (i : σ) : Function.Injective (primitive (R := R) (σ := σ) i) := by
  intro f g h
  ext n
  have hn := congrArg (coeff (n + single i 1)) h
  rw [coeff_add_single_primitive, coeff_add_single_primitive] at hn
  exact (inv_ne_zero (Nat.cast_add_one_ne_zero (n i))).isUnit.smul_left_cancel.1 hn

end Semiring

section CommSemiring

variable {σ R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- *The primitive is a right inverse of the derivative*:
$`\partial/\partial X_i \left(\int f \, dX_i\right) = f`. -/
@[simp]
theorem pderiv_primitive (i : σ) (f : MvPowerSeries σ R) : pderiv i (primitive i f) = f := by
  ext n
  rw [coeff_pderiv, coeff_add_single_primitive, smul_mul_assoc,
    TauCeti.inv_natCast_add_one_smul_mul_natCast_add_one _ _ (Nat.cast_add_one_ne_zero _)]

/-- Differentiation in another variable commutes with termwise integration. -/
@[simp]
theorem pderiv_primitive_of_ne {i j : σ} (hij : i ≠ j) (f : MvPowerSeries σ R) :
    pderiv j (primitive i f) = primitive i (pderiv j f) := by
  classical
  ext n
  have hindex : n + single j 1 - single i 1 = n - single i 1 + single j 1 := by
    ext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [Finsupp.tsub_apply]
  simp only [coeff_pderiv, coeff_primitive, hindex, add_apply,
    single_eq_of_ne hij.symm, add_zero, Finsupp.tsub_apply, single_eq_of_ne hij, tsub_zero]
  exact smul_mul_assoc _ _ _

/-- *The primitive of a derivative*: $`\int (\partial f/\partial X_i) \, dX_i` is {lean}`f` with its
terms free of $`X_i` removed. -/
theorem coeff_primitive_pderiv (i : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (primitive i (pderiv i f)) = if n i = 0 then 0 else coeff n f := by
  split_ifs with h
  · exact coeff_primitive_of_eq_zero i _ h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + single i 1 := ⟨_, (sub_add_single_one_cancel h).symm⟩
    rw [coeff_add_single_primitive, coeff_pderiv,
      TauCeti.inv_natCast_add_one_smul_mul_natCast_add_one _ _ (Nat.cast_add_one_ne_zero _)]

/-- *Characterisation of the primitive*: $`g = \int f \, dX_i` iff $`\partial g/\partial X_i = f`
and {lean}`g` has no terms free of $`X_i`. -/
theorem eq_primitive_iff {i : σ} {f g : MvPowerSeries σ R} :
    g = primitive i f ↔ pderiv i g = f ∧ ∀ n : σ →₀ ℕ, n i = 0 → coeff n g = 0 := by
  constructor
  · rintro rfl
    exact ⟨pderiv_primitive i f, fun n hn ↦ coeff_primitive_of_eq_zero i f hn⟩
  · rintro ⟨rfl, h⟩
    ext n
    rw [coeff_primitive_pderiv]
    split_ifs with hn
    · exact h n hn
    · rfl

end CommSemiring

end MvPowerSeries
