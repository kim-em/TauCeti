/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Teichmuller
import scripts.DocRoles

set_option doc.verso true

/-!
# Teichmüller representatives in $`\mathbb{Q}_2` and $`\mathbb{Q}_5`

The Teichmüller section $`\omega`, a monoid homomorphism from $`𝓀[K]^\times` to $`𝒪[K]^\times` of a
nonarchimedean local field identifies the units of the residue field with the $`(q - 1)`-st roots of
unity of $`K`. This file computes it in the two smallest instructive cases.

* Over $`\mathbb{Q}_2` the residue field is $`\mathbb{F}_2`, whose only unit is $`1`, so $`\omega`
  is trivial: the only Teichmüller representatives are $`0` and $`1`.
* Over $`\mathbb{Q}_5` the residue field is $`\mathbb{F}_5`, whose unit group is cyclic of order
  $`4` with generator $`2`. So $`\omega(2)` is a primitive fourth root of unity in $`\mathbb{Q}_5`,
  a square root of $`-1` congruent to $`2` modulo $`5`, and the Teichmüller representatives of
  $`0, 1, 2, 3, 4` are $`0, 1, \omega(2), -\omega(2), -1`.

## Main results

* {forward}`TauCeti.Padic.teichmuller_padic_two`: the Teichmüller section of $`\mathbb{Q}_2` is
  trivial.
* {forward}`TauCeti.Padic.teichmullerLift_padic_two_of_ne_zero`: every nonzero residue class of
  $`\mathbb{Z}_2` has Teichmüller representative $`1`.
* {forward}`TauCeti.Padic.teichmullerLift_padic_five_four`: in $`\mathbb{Q}_5`, $`\omega(4) = -1`.
* {forward}`TauCeti.Padic.teichmullerLift_padic_five_two_sq`: in $`\mathbb{Q}_5`,
  $`\omega(2)^2 = -1`.
* {forward}`TauCeti.Padic.teichmullerLift_padic_five_three`: in $`\mathbb{Q}_5`,
  $`\omega(3) = -\omega(2)`.
* {forward}`TauCeti.Padic.isPrimitiveRoot_teichmullerLift_padic_five_two`: $`\omega(2)` is a
  primitive fourth root of unity in $`\mathbb{Q}_5`.

## References

* J.-P. Serre, _Local Fields_, Chapter II, §4.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §5.
-/

public section

open IsLocalRing ValuativeRel

namespace TauCeti.Padic

/-- The Teichmüller section of $`\mathbb{Q}_2` is trivial, since $`\mathbb{F}_2^x` is trivial. -/
@[simp]
theorem teichmuller_padic_two : TauCeti.teichmuller 𝒪[ℚ_[2]] = 1 := by
  have h : Nat.card 𝓀[ℚ_[2]]ˣ = 1 := by rw [Nat.card_units, Padic.natCard_residueField]
  have := (Nat.card_eq_one_iff_unique.1 h).1
  ext x
  rw [Subsingleton.elim x 1, map_one, MonoidHom.one_apply]

/-- Every nonzero residue class of $`\mathbb{Z}_2` has Teichmüller representative $`1`. -/
@[simp]
theorem teichmullerLift_padic_two_of_ne_zero {a : 𝓀[ℚ_[2]]} (ha : a ≠ 0) :
    teichmullerLift ℚ_[2] a = 1 := by
  rw [← Units.val_mk0 ha, ← coe_teichmuller_apply, teichmuller_padic_two, MonoidHom.one_apply,
    Units.val_one]

/-- The prime $`5`, as a {name}`Fact`, so that $`\mathbb{Q}_5` can be written. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- In the residue field $`\mathbb{F}_5` of $`\mathbb{Q}_5`, $`4 = -1`. -/
private theorem four_eq_neg_one : (4 : 𝓀[ℚ_[5]]) = -1 := by
  let _ := Fintype.ofFinite 𝓀[ℚ_[5]]
  have h5 := Nat.cast_card_eq_zero 𝓀[ℚ_[5]]
  rw [← Nat.card_eq_fintype_card, Padic.natCard_residueField] at h5
  linear_combination h5

/-- In $`\mathbb{Q}_5`, the Teichmüller representative of $`4` is $`-1`. -/
@[simp]
theorem teichmullerLift_padic_five_four : teichmullerLift ℚ_[5] 4 = -1 := by
  rw [four_eq_neg_one, teichmullerLift_neg_one]
  rw [Padic.natCard_residueField]
  decide

/-- In $`\mathbb{Q}_5`, the Teichmüller representative of $`2` is a square root of $`-1`. -/
@[simp]
theorem teichmullerLift_padic_five_two_sq : teichmullerLift ℚ_[5] 2 ^ 2 = -1 := by
  rw [← map_pow, ← teichmullerLift_padic_five_four]
  norm_num

/-- In $`\mathbb{Q}_5`, the Teichmüller representative of $`3` is the negative of that of $`2`. -/
@[simp]
theorem teichmullerLift_padic_five_three :
    teichmullerLift ℚ_[5] 3 = -teichmullerLift ℚ_[5] 2 := by
  rw [neg_eq_neg_one_mul, ← teichmullerLift_padic_five_four, ← map_mul]
  congr 1
  linear_combination -four_eq_neg_one

/-- The Teichmüller representative of $`2` is a primitive fourth root of unity in $`\mathbb{Q}_5`.
-/
theorem isPrimitiveRoot_teichmullerLift_padic_five_two :
    IsPrimitiveRoot (teichmullerLift ℚ_[5] 2 : ℚ_[5]) 4 := by
  have h : (teichmullerLift ℚ_[5] 2 : ℚ_[5]) ^ 2 = -1 := by
    rw [← Subring.coe_pow, teichmullerLift_padic_five_two_sq]
    simp
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · rw [pow_one, h]
    norm_num
  · linear_combination ((teichmullerLift ℚ_[5] 2 : ℚ_[5]) ^ 2 - 1) * h

end TauCeti.Padic
