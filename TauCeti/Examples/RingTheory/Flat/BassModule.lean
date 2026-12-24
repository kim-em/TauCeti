/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.Localization.BassModule

set_option doc.verso true

/-!
# Constant Bass modules over the integers and power series

The relations $`e_i = p e_{i+1}` present $`\mathbb{Z}[1/p]` as an abelian group. Over a power series
ring, the relations $`e_i = X e_{i+1}` present the Laurent series, with $`e_i` corresponding to
$`X^{-i}`.
-/

open scoped PowerSeries LaurentSeries

open TauCeti

/-- The constant sequence of integers with value `p` presents `ℤ[1/p]`. -/
noncomputable example (p : ℤ) : BassModule (fun _ ↦ p) ≃+ Localization.Away p := by
  -- Use the scalar actions of the quotient and the localization in the linear equivalence.
  letI : Module ℤ (Localization.Away p) := Algebra.toModule
  letI : Module ℤ (BassModule fun _ ↦ p) := Submodule.Quotient.module _
  exact (BassModule.localizationAwayEquiv (Localization.Away p) p).toAddEquiv

variable (k : Type*) [CommRing k]

/-- The Bass module over the power series ring is the Laurent series module, with its
`n`-th generator corresponding to the monomial of exponent `-n`. -/
example : ∃ e : BassModule (fun _ ↦ (PowerSeries.X : k⟦X⟧)) ≃ₗ[k⟦X⟧] k⸨X⸩,
    ∀ n, e (BassModule.ι (fun _ ↦ PowerSeries.X) n 1) = HahnSeries.single (-(n : ℤ)) 1 := by
  refine ⟨BassModule.localizationAwayEquiv _ _, fun n ↦ ?_⟩
  rw [BassModule.localizationAwayEquiv_ι, IsLocalization.mk'_eq_iff_eq_mul]
  simp [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single]
