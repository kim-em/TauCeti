/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Basic
public import TauCeti.Algebra.Lie.Weights.IsSimple
public import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber

import TauCeti.Algebra.Field.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine normalisations and the dual Coxeter number for Segal--Sugawara operators

This file specialises the Segal--Sugawara Virasoro modes
{name}`TauCeti.CurrentAlgebra.sugawaraVirasoro` and central charge
{forward_lean (ns := TauCeti.CurrentAlgebra)}`sugawaraCentralCharge` to invariant bilinear forms
$`\kappa_0` satisfying $`\kappa_L = (2 d) \cdot \kappa_0` with $`d \ne 0` at the affine level
$`\Phi = -(k \cdot \kappa_0)` and central value $`a = 1`, over any field $`K` with $`2 \ne 0`. In
particular, for a simple Lie algebra over a field of characteristic zero equipped with a Cartan
subalgebra $`H` whose adjoint action is triangularizable and a base $`bp` of its root system, taking
$`d = h^\vee` (the dual Coxeter number, {name}`RootPairing.Base.dualCoxeterNumber`, with
$`\kappa_L = 2 h^\vee \kappa_0`) yields the totalised formulas (which equal $`0` at
$`k + h^\vee = 0`):

* $`L_m = (2 (k + h^\vee))^{-1} \sum_i {:}b_i b^i{:}_m` in every $`\kappa_0`-dual basis;
* $`c_{\mathrm{Vir}} = k \cdot \dim L / (k + h^\vee)`, giving the Virasoro central charge away from
  the critical level $`k + h^\vee = 0`.

## Main results

* {forward}`TauCeti.CurrentAlgebra.eq_neg_div_two_mul_smul_killingForm`:
  $`\Phi = -(k \cdot \kappa_0)` equals $`(-k / (2 d)) \cdot \kappa_L` when $`2 \ne 0`, $`d \ne 0`,
  and $`\kappa_L = (2 d) \cdot \kappa_0`.
* {forward}`TauCeti.CurrentAlgebra.sugawaraVirasoro_eq_sum_dualBasis`: $`\kappa_0`-dual-basis
  formula for $`L_m` when $`2 \ne 0` and $`d \ne 0`.
* {forward}`TauCeti.CurrentAlgebra.sugawaraCentralCharge_neg_div_two_mul`: scalar formula
  $`k \cdot \dim L / (k + d)` when $`2 \ne 0` and $`d \ne 0` (the Virasoro central charge when
  $`3 \ne 0`, $`\Phi = (-k / (2 d)) \cdot \kappa_L`, and $`k + d \ne 0`).
* {forward}`TauCeti.CurrentAlgebra.sugawaraVirasoro_eq_sum_dualBasis_of_dualCoxeterNumber`,
  {forward}`TauCeti.CurrentAlgebra.sugawaraCentralCharge_of_dualCoxeterNumber`: the
  $`\kappa_0`-dual-basis formula and scalar formula $`k \cdot \dim L / (k + h^\vee)` in terms of the
  dual Coxeter number.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §§3.1.1--3.1.4.
* V. G. Kac, _Infinite-Dimensional Lie Algebras_, 3rd ed., Chapter 6.
-/

public section

noncomputable section

open LieAlgebra

namespace TauCeti.CurrentAlgebra

section Normalization

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm}

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- *Over a field with $`2 \ne 0`, for a form {lean}`κ₀` with $`\kappa_L = (2 d) \cdot \kappa_0` and
$`d \ne 0`, the affine level $`\Phi = -(k \cdot \kappa_0)` is $`(-k / (2 d)) \cdot \kappa_L`.* -/
theorem eq_neg_div_two_mul_smul_killingForm [NeZero (2 : K)] {κ₀ : LinearMap.BilinForm K L}
    {d : K} (hd : d ≠ 0) (hκ₀ : killingForm K L = (2 * d) • κ₀) (k : K)
    (hΦk : Φ = -(k • κ₀)) :
    Φ = (-k / (2 * d)) • killingForm K L := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext x y
  simp only [hΦk, hκ₀, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- *The {lean}`κ₀`-dual-basis formula for the Segal--Sugawara Virasoro modes* over a field with
$`2 \ne 0`. If $`\kappa_L = (2 d) \cdot \kappa_0`, then at $`a = 1` and $`c = -k / (2 d)`,

$`L_m = (2 (k + d))^{-1} \cdot \sum_i {:}b_i b^i{:}_m`

for every basis {lean}`b` of {lean}`L` and its {lean}`κ₀`-dual basis $`b^i` (totalised to $`0` at
the critical parameter $`k + d = 0`). -/
theorem sugawaraVirasoro_eq_sum_dualBasis [NeZero (2 : K)] {κ₀ : LinearMap.BilinForm K L}
    (hκ₀nd : κ₀.Nondegenerate) {d : K} (hd : d ≠ 0) (hκ₀ : killingForm K L = (2 * d) • κ₀)
    (k : K) {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) (m : ℤ) :
    sugawaraVirasoro Φ hΦ hΦs 1 (-k / (2 * d)) m =
      (2 * (k + d))⁻¹ • ∑ i, normalOrderedMode Φ hΦ hΦs 1 m (b i) (κ₀.dualBasis hκ₀nd b i) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [sugawaraVirasoro_def, mul_one, one_sub_mul_div_mul h2 hd, sub_neg_eq_add, add_comm d k,
    sugawaraMode_eq_inv_smul_sum_dualBasis hκ₀nd (mul_ne_zero h2 hd) hκ₀ b m, smul_smul]
  congr 1
  field_simp

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- *Over a field with $`2 \ne 0`, the Sugawara central charge scalar in the
$`\kappa_0`-normalisation* evaluates to $`k \cdot \dim L / (k + d)` (totalised to $`0` at
$`k + d = 0`). When additionally $`3 \ne 0`, $`\Phi = (-k / (2 d)) \cdot \kappa_L`, and
$`k + d \ne 0`, this is the central charge in the Virasoro commutation relation
{name (scope := "TauCeti.Algebra.Lie.Current.Sugawara.Virasoro")}`TauCeti.CurrentAlgebra.sugawaraVirasoro_mul_sugawaraVirasoro_sub_mul`.
-/
theorem sugawaraCentralCharge_neg_div_two_mul [NeZero (2 : K)] {d : K} (hd : d ≠ 0) (k : K) :
    sugawaraCentralCharge K L 1 (-k / (2 * d)) = k * (Module.finrank K L : K) / (k + d) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hnum : -(2 * (1 : K) * (-k / (2 * d))) = k / d := by
    field_simp
  rw [sugawaraCentralCharge_def, hnum, mul_one, one_sub_mul_div_mul h2 hd, sub_neg_eq_add,
    add_comm d k, div_div_div_cancel_right₀ hd, div_mul_eq_mul_div]

section Simple

variable [CharZero K] [LieAlgebra.IsSimple K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (bp : (LieAlgebra.IsKilling.rootSystem H).Base)

/-- *For a simple Lie algebra in characteristic zero with a Cartan subalgebra {lean}`H` whose
adjoint action is triangularizable and a base {lean}`bp` of its root system, the Segal--Sugawara
Virasoro modes in any {lean}`κ₀`-dual basis are
$`(2 (k + h^\vee))^{-1} \cdot \sum_i {:}b_i b^i{:}_m`*, where $`h^\vee` is the dual Coxeter number
and $`\kappa_L = 2 h^\vee \kappa_0` (totalised to $`0` at $`k + h^\vee = 0`). -/
theorem sugawaraVirasoro_eq_sum_dualBasis_of_dualCoxeterNumber {κ₀ : LinearMap.BilinForm K L}
    (hκ₀nd : κ₀.Nondegenerate)
    (hκ₀ : killingForm K L = (2 * (bp.dualCoxeterNumber : K)) • κ₀) (k : K)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) (m : ℤ) :
    sugawaraVirasoro Φ hΦ hΦs 1 (-k / (2 * (bp.dualCoxeterNumber : K))) m =
      (2 * (k + (bp.dualCoxeterNumber : K)))⁻¹ •
        ∑ i, normalOrderedMode Φ hΦ hΦs 1 m (b i) (κ₀.dualBasis hκ₀nd b i) :=
  sugawaraVirasoro_eq_sum_dualBasis hκ₀nd bp.cast_dualCoxeterNumber_ne_zero hκ₀ k b m

/-- *For a simple Lie algebra in characteristic zero with a Cartan subalgebra {lean}`H` whose
adjoint action is triangularizable and a base {lean}`bp` of its root system, the Sugawara central
charge scalar at level {lean}`k` is $`k \cdot \dim L / (k + h^\vee)`*, where $`h^\vee` is the dual
Coxeter number (totalised to $`0` at $`k + h^\vee = 0`, and equal to the Virasoro central charge
when $`\Phi = (-k / (2 h^\vee)) \cdot \kappa_L` and $`k + h^\vee \ne 0`). -/
theorem sugawaraCentralCharge_of_dualCoxeterNumber (k : K) :
    sugawaraCentralCharge K L 1 (-k / (2 * (bp.dualCoxeterNumber : K))) =
      k * (Module.finrank K L : K) / (k + (bp.dualCoxeterNumber : K)) :=
  sugawaraCentralCharge_neg_div_two_mul bp.cast_dualCoxeterNumber_ne_zero k

end Simple

end Normalization

end TauCeti.CurrentAlgebra
