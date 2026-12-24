/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Unitization

set_option doc.verso true

/-!
# Checks for the unitization extension of a positive functional

The faithfulness transfer
{name}`PositiveContinuousLinearMap.eq_zero_of_unitization_map_star_mul_self_eq_zero` assumes that
$`A` has no unit. For the unital algebra $`A = \mathbb{C}` the hypothesis cannot be dropped: the
projection $`e = 1 - 1_A` of
$`\operatorname{Unitization}(\mathbb{C}, \mathbb{C}) \cong \mathbb{C} \oplus \mathbb{C}` is nonzero,
but the extension $`\tau^{+1}` of every positive functional $`\tau` of $`\mathbb{C}` (for instance
the identity, a faithful tracial state) vanishes at $`e^\star e = e`, because
$`\tau^{+1}(1) = \|\tau\| = \tau(1)`.
-/

public section

open scoped ComplexOrder

namespace TauCeti.UnitizationTraceExample

/-- The projection $`e = 1 - 1_A` of {lean}`Unitization ℂ ℂ`. -/
noncomputable abbrev e : Unitization ℂ ℂ := 1 - (1 : ℂ)

/-- The projection $`e = 1 - 1_A` is nonzero: its scalar part is $`1`. -/
theorem e_ne_zero : e ≠ 0 := by
  intro h
  simpa [e] using congrArg (fun x : Unitization ℂ ℂ ↦ x.fst) h

/-- $`e = 1 - 1_A` is a projection: $`e^\star e = e`. -/
theorem star_e_mul_e : star e * e = e := by
  ext <;> simp [e]

/-- The unitization extension of any positive functional {lean}`τ` of the unital algebra
$`\mathbb{C}` vanishes at $`e^\star e` for the nonzero $`e = 1 - 1_A`: it is not faithful, even when
{lean}`τ` is. -/
theorem unitization_map_star_e_mul_e_eq_zero (τ : ℂ →P[ℂ] ℂ) :
    τ.unitization (star e * e) = 0 := by
  rw [star_e_mul_e, PositiveContinuousLinearMap.unitization_apply]
  simp [e, τ.ofReal_opNorm_eq_map_one]

end TauCeti.UnitizationTraceExample
