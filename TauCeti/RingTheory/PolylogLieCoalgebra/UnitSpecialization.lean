/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.LaurentSeries.RatFunc

set_option doc.verso true

/-!
# One-parameter specialization of rationalized units

In the Goncharov–Rudenko presentations of the polylogarithmic Lie coalgebra, weight one is the
rationalized unit group $`U(F) = \mathbb{Q} \otimes F^\times`, and the cobrackets land in tensor
products of symbol groups with $`U(F)`. The one-parameter specialization $`t \to 0` acts on
symbols by the table of
{name (scope := "TauCeti.RingTheory.PolylogLieCoalgebra.Specialization")}`TauCeti.RawPolylogSymbols.specialization`
and on units by sending a unit $`x = t^a u` of $`F(t)`, with $`u` regular and nonzero at
$`t = 0`, to $`u(0)`. This file defines the latter map $`U(F(t)) \to U(F)`, the companion of the
symbol specialization in the unit factor.

The unit specialization depends on the chosen parameter $`t`, not only on the place $`t = 0`: the
parameter itself is sent to $`0` ({forward}`TauCeti.RawPolylogSymbols.unitSpecialization_tmul_X`),
while the unit $`c t` is sent to the vector of $`c`
({forward}`TauCeti.RawPolylogSymbols.unitSpecialization_tmul_of_eq_C_mul_X_zpow`).

## Main definitions

* {forward}`TauCeti.RawPolylogSymbols.unitSpecialization`: the $`\mathbb{Q}`-linear map
  $`\mathbb{Q} \otimes F(t)^\times \to \mathbb{Q} \otimes F^\times`,
  $`1 \otimes x \mapsto 1 \otimes x(0)` for the leading coefficient $`x(0)` of $`x` at $`t = 0`
  ({name}`RatFunc.leadingCoeffAtZero`).

## Main results

* {forward}`TauCeti.RawPolylogSymbols.unitSpecialization_tmul`: the value on a pure tensor.
* {forward}`TauCeti.RawPolylogSymbols.unitSpecialization_comp_baseChange_C`: the unit
  specialization is a retraction of the map induced by the inclusion of constants
  $`F \to F(t)`.
* {forward}`TauCeti.RawPolylogSymbols.unitSpecialization_tmul_of_eq_C_mul_X_zpow`: on a monomial
  $`c t^n` the value is the vector of $`c`, whatever $`n` is.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ\_F(4)*, §1.2, item 1, (26).
-/

public section

noncomputable section

namespace TauCeti.RawPolylogSymbols

open _root_.RatFunc TensorProduct

variable {F : Type*} [Field F]

/-- The *one-parameter specialization of rationalized units* $`U(F(t)) \to U(F)`: the
$`\mathbb{Q}`-linear map $`\mathbb{Q} \otimes F(t)^x \to \mathbb{Q} \otimes F^x` sending
$`q \otimes x` to $`q \otimes x(0)`, where $`x(0)` is the leading coefficient at $`t = 0` of the
unit $`x`, that is, $`u(0)` in $`x = t^a u` with $`u` regular and nonzero at $`0`. It is the base
change to $`\mathbb{Q}` of the leading-coefficient homomorphism $`F(t)^x \to F^x`, and the companion
of the symbol specialization
{name (scope := "TauCeti.RingTheory.PolylogLieCoalgebra.Specialization")}`TauCeti.RawPolylogSymbols.specialization`
in the unit factor. -/
def unitSpecialization : ℚ ⊗[ℤ] Additive (RatFunc F)ˣ →ₗ[ℚ] ℚ ⊗[ℤ] Additive Fˣ :=
  LinearMap.baseChange ℚ
    (MonoidHom.toAdditive (Units.map (leadingCoeffAtZero (K := F)).toMonoidHom)).toIntLinearMap

/-- The definition of the unit specialization, as the base change to $`\mathbb{Q}` of the
leading-coefficient homomorphism on units. -/
theorem unitSpecialization_def :
    unitSpecialization (F := F) = LinearMap.baseChange ℚ
      (MonoidHom.toAdditive (Units.map (leadingCoeffAtZero (K := F)).toMonoidHom)).toIntLinearMap :=
  (rfl)

/-- The unit specialization on a pure tensor $`q \otimes x`: the leading coefficient at $`t = 0` of
{lean}`x`, tensored with {lean}`q`. -/
@[simp]
theorem unitSpecialization_tmul (q : ℚ) (x : (RatFunc F)ˣ) :
    unitSpecialization (q ⊗ₜ[ℤ] Additive.ofMul x) =
      q ⊗ₜ[ℤ] Additive.ofMul (Units.map (leadingCoeffAtZero (K := F)).toMonoidHom x) :=
  (rfl)

/-- The unit specialization fixes the vectors of constant units: it is a retraction of the map
$`U(F) \to U(F(t))` induced by the inclusion of constants. -/
theorem unitSpecialization_comp_baseChange_C :
    unitSpecialization.comp
        (LinearMap.baseChange ℚ (MonoidHom.toAdditive
          (Units.map ((C : F →+* RatFunc F) : F →* RatFunc F))).toIntLinearMap) =
      LinearMap.id := by
  rw [unitSpecialization_def, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_id]
  congr 1
  ext x
  simp

@[simp]
theorem unitSpecialization_baseChange_C (u : ℚ ⊗[ℤ] Additive Fˣ) :
    unitSpecialization (LinearMap.baseChange ℚ (MonoidHom.toAdditive
        (Units.map ((C : F →+* RatFunc F) : F →* RatFunc F))).toIntLinearMap u) = u :=
  LinearMap.congr_fun unitSpecialization_comp_baseChange_C u

/-- On a monomial unit $`c t^n` the unit specialization is the vector of {lean}`c`, for every
exponent {lean}`n`. -/
theorem unitSpecialization_tmul_of_eq_C_mul_X_zpow (q : ℚ) {x : (RatFunc F)ˣ} {c : Fˣ} {n : ℤ}
    (hx : (x : RatFunc F) = C (c : F) * X ^ n) :
    unitSpecialization (q ⊗ₜ[ℤ] Additive.ofMul x) = q ⊗ₜ[ℤ] Additive.ofMul c := by
  rw [unitSpecialization_tmul, units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow hx]

/-- The unit specialization kills the parameter: the vector of $`t` goes to $`0`. -/
theorem unitSpecialization_tmul_X (q : ℚ) :
    unitSpecialization (q ⊗ₜ[ℤ] Additive.ofMul
      (Units.mk0 (X : RatFunc F) RatFunc.X_ne_zero)) = 0 := by
  rw [unitSpecialization_tmul_of_eq_C_mul_X_zpow q (c := 1) (n := 1) (by simp), ofMul_one,
    tmul_zero]

end TauCeti.RawPolylogSymbols
