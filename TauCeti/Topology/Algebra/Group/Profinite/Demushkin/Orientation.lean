/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.GeneratedClosedSubgroups
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.D0.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard orientation of $`D_0`

The standard dyadic one-relator pro-$`2` group $`D_0 = \langle A, S, Y \mid A^2S^4(S,Y)\rangle`
carries a marked continuous character $`D_0 \to \mathbb{Z}_2^x`, its *standard orientation*, with
values $`-1`, $`1` and $`(-3)^{-1}` on $`A`, $`S` and $`Y`. It exists because these values kill the
relator: $`(-1)^2 \cdot 1^4 \cdot 1 = 1`, the commutator dying because $`\mathbb{Z}_2^x` is abelian.
In the normal form $`x_1^2 x_2^{2^f} (x_2, x_3)` of a Demushkin group of odd rank with $`q = 2`,
these are the tabulated character values at $`f = 2`, namely $`\chi(x_1) = -1` and
$`\chi(x_3) = (1 - 2^2)^{-1}`, so the orientation is surjective: $`-1` and $`-3` topologically
generate $`\mathbb{Z}_2^\times = \{\pm 1\} \times (1 + 4\mathbb{Z}_2)`. The marked generators
topologically generate $`D_0`, so the standard orientation is the only continuous character with
these values.

## Main declarations

* {forward}`TauCeti.negThreeUnit`: the $`2`-adic unit $`-3`, whose negative is $`-1 + 2^2`
  ({forward}`TauCeti.negThreeUnit_neg_coe`).
* {forward}`TauCeti.standardD0Orientation`: the standard orientation a continuous homomorphism from
  $`D_0` to $`\mathbb{Z}_2^\times`, with its values {forward}`TauCeti.standardD0Orientation_d0A`,
  {forward}`TauCeti.standardD0Orientation_d0S` and {forward}`TauCeti.standardD0Orientation_d0Y`.

## Main results

* {forward}`TauCeti.standardD0Orientation_relator`: any character of the free pro-$`2` group with
  values $`-1` on $`A` and $`1` on $`S` kills the relator $`A^2S^4(S,Y)`, regardless of its value on
  $`Y`.
* {forward}`TauCeti.standardD0Orientation_surjective`,
  {forward}`TauCeti.range_standardD0Orientation`: the standard orientation is surjective, so its
  image is all of $`\mathbb{Z}_2^x`.
* {forward}`TauCeti.standardD0Orientation_unique`: it is the only continuous character of $`D_0`
  with these values on the marked generators.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132,
  Theorem 4 and its corollary.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter III, §9.
* D. Roe, D. Turturean, _A Presentation of the Absolute Galois Group of ℚ₂_, preprint (2026).
-/

public section

namespace TauCeti

/-- $`-3` is a $`2`-adic unit: $`-3 = 1 + (-4)` with $`2 \mid -4`. -/
theorem isUnit_neg_three : IsUnit (-3 : ℤ_[2]) := by
  have := PadicInt.isUnit_one_add_of_dvd (p := 2) (x := -4) ⟨-2, by norm_num⟩
  -- Normalize `1 + (-4)` to `-3` in the conclusion of the unit criterion.
  rwa [show (1 : ℤ_[2]) + -4 = -3 by norm_num] at this

/-- The $`2`-adic unit with value $`-3`, whose inverse is the value of the standard orientation
of $`D_0` on $`Y`. -/
noncomputable abbrev negThreeUnit : ℤ_[2]ˣ := isUnit_neg_three.unit

/-- The value of {name}`negThreeUnit` is $`-3`. -/
@[simp]
theorem negThreeUnit_coe : (negThreeUnit : ℤ_[2]) = -3 :=
  isUnit_neg_three.unit_spec

/-- The negative of {name}`negThreeUnit` is $`3 = -1 + 2^2`, the generator $`-1 + 2^k` at $`k = 2`
of the twisted closed subgroups $`U^k` of $`\mathbb{Z}_2^x`. -/
theorem negThreeUnit_neg_coe : ((-negThreeUnit : ℤ_[2]ˣ) : ℤ_[2]) = -1 + 2 ^ 2 := by
  rw [Units.val_neg, negThreeUnit_coe]
  norm_num

/-- The inverse of {name}`negThreeUnit` is the value $`(1 - 2^2)^{-1}` of the orientation character
table: $`(-3)^{-1} \cdot (1 - 2^2) = 1`. -/
theorem negThreeUnit_inv_mul_one_sub_two_pow_two :
    ((negThreeUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (1 - (2 : ℤ_[2]) ^ 2) = 1 := by
  -- Identify the second factor with the coerced unit so that `Units.inv_mul` applies.
  rw [show (1 : ℤ_[2]) - 2 ^ 2 = negThreeUnit by rw [negThreeUnit_coe]; norm_num, Units.inv_mul]

/-- Any character of the free pro-$`2` group on $`A, S, Y` with values $`-1` on $`A` and $`1` on
$`S` kills the relator $`A^2S^4(S,Y)`, regardless of its value on $`Y`:
$`(-1)^2 \cdot 1^4 \cdot 1 = 1`. -/
theorem standardD0Orientation_relator (φ : freeProP 2 (Fin 3) →* ℤ_[2]ˣ)
    (hA : φ (freeProP.of 0) = -1) (hS : φ (freeProP.of 1) = 1) : φ d0Relator = 1 := by
  rw [d0Relator_def]
  simp [hA, hS]

/-- *The standard orientation of $`D_0`*: the continuous character a continuous homomorphism from
$`D_0` to $`\mathbb{Z}_2^\times` with values $`-1`, $`1`, $`(-3)^{-1}` on the marked generators
$`A`, $`S`, $`Y`. -/
noncomputable def standardD0Orientation : demushkinD0 →ₜ* ℤ_[2]ˣ :=
  d0Lift isProP_units_padicInt_two (-1) 1 negThreeUnit⁻¹ (by simp)

/-- The standard orientation sends $`A` to $`-1`. -/
@[simp]
theorem standardD0Orientation_d0A : standardD0Orientation d0A = -1 :=
  d0Lift_d0A _ _ _ _ _

/-- The standard orientation sends $`S` to $`1`. -/
@[simp]
theorem standardD0Orientation_d0S : standardD0Orientation d0S = 1 :=
  d0Lift_d0S _ _ _ _ _

/-- The standard orientation sends $`Y` to $`(-3)^{-1}`. -/
@[simp]
theorem standardD0Orientation_d0Y : standardD0Orientation d0Y = negThreeUnit⁻¹ :=
  d0Lift_d0Y _ _ _ _ _

/-- The standard orientation of $`D_0` is *surjective*: its range is closed, being the continuous
image of a compact group, and contains $`-1` and $`(-3)^{-1}`, which topologically generate
$`\mathbb{Z}_2^\times = \{\pm 1\} \times (1 + 4\mathbb{Z}_2)`. -/
theorem standardD0Orientation_surjective : Function.Surjective standardD0Orientation := by
  set R : Subgroup ℤ_[2]ˣ := standardD0Orientation.toMonoidHom.range
  have hR : IsClosed (R : Set ℤ_[2]ˣ) :=
    MonoidHom.isClosed_range_of_continuous standardD0Orientation.continuous
  have hle : unitsPlusMinus 2 ≤ R := by
    rw [← topologicalClosure_zpowers_neg_one_sup_zpowers_eq_unitsPlusMinus le_rfl
      negThreeUnit_inv_mul_one_sub_two_pow_two]
    refine Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.mpr ⟨d0A, ?_⟩)
      (Subgroup.zpowers_le.mpr ⟨d0Y, ?_⟩)) hR
    · exact standardD0Orientation_d0A
    · exact standardD0Orientation_d0Y
  rw [unitsPlusMinus_two] at hle
  exact MonoidHom.range_eq_top.mp (top_le_iff.mp hle)

/-- *The image of the standard orientation is $`\mathbb{Z}_2^x`*:
{name}`TauCeti.standardD0Orientation_surjective` as an equation of subgroups, stated on the
underlying monoid homomorphism. -/
@[simp]
theorem range_standardD0Orientation : (standardD0Orientation : demushkinD0 →* ℤ_[2]ˣ).range = ⊤ :=
  MonoidHom.range_eq_top.mpr standardD0Orientation_surjective

/-- The standard orientation is the *only* continuous character of $`D_0` with values $`-1`, $`1`,
$`(-3)^{-1}` on $`A`, $`S`, $`Y`, because the marked generators topologically generate $`D_0`. -/
theorem standardD0Orientation_unique (ψ : demushkinD0 →ₜ* ℤ_[2]ˣ) (hA : ψ d0A = -1)
    (hS : ψ d0S = 1) (hY : ψ d0Y = negThreeUnit⁻¹) : ψ = standardD0Orientation :=
  d0_hom_ext (by rw [hA, standardD0Orientation_d0A]) (by rw [hS, standardD0Orientation_d0S])
    (by rw [hY, standardD0Orientation_d0Y])

end TauCeti
