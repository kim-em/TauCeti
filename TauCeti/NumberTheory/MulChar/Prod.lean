/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.Algebra.Group.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicative characters of a product

A multiplicative character of $`M \times N` is the same as a pair of multiplicative characters of
$`M` and $`N`: a character $`\chi` gives its restrictions $`m \mapsto \chi (m, 1)` and
$`n \mapsto \chi (1, n)`, and a pair $`(\chi_1, \chi_2)` gives
$`(m, n) \mapsto \chi_1(m) \cdot \chi_2(n)`. The restrictions are characters because $`(m, 1)` is a
unit if and only if $`m` is a unit, and $`(1, n)` is a unit if and only if $`n` is a unit. For
finite commutative rings $`R_1` and $`R_2`, this describes the characters of $`R_1 \times R_2`.

The equivalence is Tau Ceti's {name}`MonoidHom.coprodEquiv` for the unit groups, transported along
Mathlib's {name}`MulChar.mulEquivToUnitHom` and {name}`MulEquiv.prodUnits`.

## Main definitions

* {forward}`MulChar.coprodEquiv`: the multiplicative equivalence
  {lean}`(M N R : Type) → [CommMonoid M] → [CommMonoid N] → [CommMonoidWithZero R] → (MulChar M R × MulChar N R ≃* MulChar (M × N) R)`.
-/

public section

namespace MulChar

variable {M N R : Type*} [CommMonoid M] [CommMonoid N] [CommMonoidWithZero R]

/-- Multiplicative characters of $`M \times N` are pairs of multiplicative characters of {lean}`M`
and {lean}`N`: the pair $`(\chi_1, \chi_2)` gives the character
$`(m, n) \mapsto \chi_1(m) \cdot \chi_2(n)`. -/
noncomputable def coprodEquiv : MulChar M R × MulChar N R ≃* MulChar (M × N) R :=
  ((mulEquivToUnitHom.prodCongr mulEquivToUnitHom).trans MonoidHom.coprodEquiv).trans
    ((MulEquiv.monoidHomCongrLeft MulEquiv.prodUnits.symm).trans mulEquivToUnitHom.symm)

/-- The character attached to a pair $`(\chi_1, \chi_2)` sends $`(m, n)` to
$`\chi_1(m) \cdot \chi_2(n)`. -/
@[simp]
theorem coprodEquiv_apply (χ : MulChar M R × MulChar N R) (x : M × N) :
    coprodEquiv χ x = χ.1 x.1 * χ.2 x.2 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp [coprodEquiv, MulEquiv.prodUnits]
  · rw [map_nonunit _ hx]
    rcases not_and_or.1 (mt Prod.isUnit_iff.2 hx) with h | h
    · rw [map_nonunit _ h, zero_mul]
    · rw [map_nonunit _ h, mul_zero]

/-- The first character attached to {lean}`χ` is its restriction $`m \mapsto \chi (m, 1)`. -/
@[simp]
theorem coprodEquiv_symm_apply_fst (χ : MulChar (M × N) R) (m : M) :
    (coprodEquiv.symm χ).1 m = χ (m, 1) := by
  have h := coprodEquiv_apply (coprodEquiv.symm χ) (m, 1)
  rw [MulEquiv.apply_symm_apply] at h
  simpa only [MulChar.map_one, mul_one] using h.symm

/-- The second character attached to {lean}`χ` is its restriction $`n \mapsto \chi (1, n)`. -/
@[simp]
theorem coprodEquiv_symm_apply_snd (χ : MulChar (M × N) R) (n : N) :
    (coprodEquiv.symm χ).2 n = χ (1, n) := by
  have h := coprodEquiv_apply (coprodEquiv.symm χ) (1, n)
  rw [MulEquiv.apply_symm_apply] at h
  simpa only [MulChar.map_one, one_mul] using h.symm

end MulChar
