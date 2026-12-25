/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain
import scripts.DocRoles

set_option doc.verso true

/-!
# Root strings in non-reduced root pairings

This file supplements Mathlib's {module}`Mathlib.LinearAlgebra.RootSystem.Chain` with facts on root
strings of a finite crystallographic root pairing which need no reducedness assumption.

## Main results

* {forward}`RootPairing.linearIndependent_of_chainTopCoeff_ne_zero`: the direction and initial root
  of a string with nonzero ascending coefficient are linearly independent.
* {forward}`RootPairing.chainBotCoeff_add_chainTopCoeff_le_three_of_isCrystallographic`: the
  descending and ascending coefficients sum to at most three. This is Mathlib's
  {name}`RootPairing.chainBotCoeff_add_chainTopCoeff_le_three` without reducedness.
* {forward}`RootPairing.chainBotCoeff_eq_zero_comm`: $`\operatorname{chainBotCoeff}(i, j)` and
  $`\operatorname{chainBotCoeff}(j, i)` vanish together. For linearly independent roots, the two
  strings have no descending root together.
* {forward}`RootPairing.chainTopCoeff_eq_one_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two`: the
  reverse of a root string with bottom coefficient zero and top coefficient two has top coefficient
  one.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- If a root string has nonzero ascending coefficient, its direction and initial root are
linearly independent. -/
theorem linearIndependent_of_chainTopCoeff_ne_zero {i j : ι} (h : P.chainTopCoeff i j ≠ 0) :
    LinearIndependent R ![P.root i, P.root j] :=
  not_imp_comm.mp P.chainTopCoeff_of_not_linearIndependent h

/-- The descending and ascending coefficients sum to at most three, even in a non-reduced root
pairing. If the two roots are linearly independent, this says that their root string has at most
four roots; for dependent roots both coefficients are zero by convention.

This is Mathlib's {name}`RootPairing.chainBotCoeff_add_chainTopCoeff_le_three` without the
{name}`IsReduced` assumption. -/
theorem chainBotCoeff_add_chainTopCoeff_le_three_of_isCrystallographic (i j : ι) :
    P.chainBotCoeff i j + P.chainTopCoeff i j ≤ 3 := by
  -- This follows Mathlib's proof, with the crystallographic table of Cartan integers and the fact
  -- that independent roots do not have Coxeter weight four in place of the reduced table.
  by_cases h : LinearIndependent R ![P.root i, P.root j]
  swap
  · simp [chainTopCoeff_of_not_linearIndependent, chainBotCoeff_of_not_linearIndependent, h]
  have hli : LinearIndependent R ![P.root i, P.root (P.chainTopIdx i j)] := by
    rwa [P.root_chainTopIdx, add_comm (P.root j), ← natCast_zsmul,
      LinearIndependent.pair_add_smul_right_iff]
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hw := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_ofNat,
    P.chainBotCoeff_add_chainTopCoeff_eq_pairingIn_chainTopIdx h]
  -- In the table of Cartan integers, an entry exceeding three has Coxeter weight four.
  refine (?_ : ∀ p : ℤ × ℤ, p ∈ _ → p.1 * p.2 ≠ 4 → p.2 ≤ 3) _
    (P.pairingIn_pairingIn_mem_set_of_isCrystallographic i (P.chainTopIdx i j)) hw
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  decide

/-- The descending coefficients $`\operatorname{chainBotCoeff}(i, j)` and
$`\operatorname{chainBotCoeff}(j, i)` vanish together.

For linearly independent roots this says that the root string through {lean}`j` in direction
{lean}`i` has no descending root exactly when the string through {lean}`i` in direction {lean}`j`
has none. For linearly dependent roots both coefficients are zero by convention. -/
theorem chainBotCoeff_eq_zero_comm {i j : ι} :
    P.chainBotCoeff i j = 0 ↔ P.chainBotCoeff j i = 0 := by
  rw [P.chainBotCoeff_eq_zero_iff, P.chainBotCoeff_eq_zero_iff,
    LinearIndependent.pair_symm_iff, ← P.neg_mem_range_root_iff (x := P.root i - P.root j),
    neg_sub]

/-- If the {lean}`i`-string through {lean}`j` starts at {lean}`j` and has two further roots, the
reverse {lean}`j`-string through {lean}`i` has top coefficient one. -/
theorem chainTopCoeff_eq_one_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two {i j : ι}
    (hbot : P.chainBotCoeff i j = 0) (htop : P.chainTopCoeff i j = 2) :
    P.chainTopCoeff j i = 1 := by
  have hli : LinearIndependent R ![P.root i, P.root j] :=
    linearIndependent_of_chainTopCoeff_ne_zero (by omega)
  have hbot' : P.chainBotCoeff j i = 0 := P.chainBotCoeff_eq_zero_comm.mp hbot
  have hp := P.chainBotCoeff_sub_chainTopCoeff hli
  have hp' := P.chainTopCoeff_sub_chainBotCoeff (LinearIndependent.pair_symm_iff.mp hli)
  have hji : P.pairingIn ℤ j i = -2 := by omega
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hw := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hpair := P.pairingIn_pairingIn_mem_set_of_isCrystallographic i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair
  rw [coxeterWeightIn, hji] at hw
  omega

end RootPairing
