/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonality of the Dirichlet characters modulo eight on the odd residues

Every unit modulo eight squares to one, so every Dirichlet character of level eight is its own
inverse ({name}`DirichletCharacter.inv_eq_self_of_level_eight`). Writing the four odd residues
modulo eight as $`2 \cdot a + 1` for $`a` in {lean}`Fin 4`, the orthogonality relations of the
characters take an especially simple form:

* for each pair of characters, $`\sum_{a} \psi(2 \cdot a + 1) \cdot \rho(2 \cdot a + 1)` is $`4`
  when $`\psi = \rho` and $`0` otherwise (valid with values in any integral domain);
* for each pair of odd residues, $`\sum_{\chi} \chi(2 \cdot a + 1) \cdot \chi(2 \cdot b + 1)` is
  $`4` when $`a = b` and $`0` otherwise (valid with values in an integral domain with enough roots
  of unity, such as $`\mathbb{C}`).

Equivalently, the $`4 \times 4` matrix $`H` with entries $`\chi(2 \cdot a + 1)`, rows indexed by the
characters and columns by {lean}`Fin 4`, satisfies $`H \cdot H^T = 4` and $`H^T \cdot H = 4`. Over a
ring in which $`4` is invertible, such as $`\mathbb{C}`, $`H^T / 4` is therefore the inverse of
$`H`: it converts between functions of the odd residue class modulo eight and their expansions in
the characters of level eight. This is the change of coordinates used to split sums over odd
integers by their residue classes modulo eight, as in the quadratic reciprocity matrix of
{module -checked}`TauCeti.NumberTheory.DirichletCharacter.Dyadic.Reciprocity`.

When the coefficient ring has enough roots of unity there are four characters of level eight;
{name (scope := "TauCeti.NumberTheory.DirichletCharacter.Dyadic.Classification")}`DirichletCharacter.eq_one_or_eq_χ₄_or_eq_χ₈_or_eq_χ₈'_of_isQuadratic`
lists them as the principal character and the lifts of
{name (scope := "Mathlib.NumberTheory.LegendreSymbol.ZModChar")}`ZMod.χ₄`,
{name (scope := "Mathlib.NumberTheory.LegendreSymbol.ZModChar")}`ZMod.χ₈` and
{name (scope := "Mathlib.NumberTheory.LegendreSymbol.ZModChar")}`ZMod.χ₈'`.

## Main results

* {forward}`DirichletCharacter.sum_fin_four_apply_eq_sum`: a character of level eight summed over
  the four odd residues is its sum over all of {lean}`ZMod 8`.
* {forward}`DirichletCharacter.sum_fin_four_apply_mul_apply`: orthogonality of two characters over
  the odd residues.
* {forward}`DirichletCharacter.sum_apply_mul_apply_of_level_eight`,
  {forward}`DirichletCharacter.sum_apply_fin_four_mul_apply_fin_four`: orthogonality of two odd
  residues over the characters.
* {forward}`TauCeti.modEightCharacterMatrix_mul_transpose`,
  {forward}`TauCeti.modEightCharacterMatrix_transpose_mul`: the matrix form
  $`H \cdot H^T = H^T \cdot H = 4`.
-/

public section

open Finset

namespace DirichletCharacter

/-- The odd residues $`2 \cdot a + 1`, for {lean}`a : Fin 4`, are units modulo eight. -/
theorem isUnit_two_mul_add_one_fin_four (a : Fin 4) : IsUnit (2 * (a : ℕ) + 1 : ZMod 8) := by
  fin_cases a <;> decide

/-- The odd residues $`2 \cdot a + 1`, for {lean}`a : Fin 4`, are distinct modulo eight. -/
theorem two_mul_add_one_fin_four_inj {a b : Fin 4} :
    (2 * (a : ℕ) + 1 : ZMod 8) = 2 * (b : ℕ) + 1 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

/-- A Dirichlet character of level eight vanishes at the even residues, so its sum over the four
odd residues $`2 \cdot a + 1` is its sum over all of {lean}`ZMod 8`. -/
theorem sum_fin_four_apply_eq_sum {R : Type*} [CommSemiring R] (χ : DirichletCharacter R 8) :
    ∑ a : Fin 4, χ (2 * (a : ℕ) + 1) = ∑ x : ZMod 8, χ x := by
  have h0 (x : ZMod 8) (hx : ¬IsUnit x) : χ x = 0 := MulChar.map_nonunit χ hx
  have huniv : (univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [Fin.sum_univ_four, huniv]
  simp +decide [h0 0 (by decide), h0 2 (by decide), h0 4 (by decide), h0 6 (by decide)]
  norm_num [add_assoc]

/-- *Orthogonality of the characters of level eight on the odd residues.* For characters {lean}`ψ`
and {lean}`ρ` of level eight with values in an integral domain,
{lean}`∑ a, ψ (2 * a + 1) * ρ (2 * a + 1)` is $`4` if $`\psi = \rho` and $`0` otherwise. -/
theorem sum_fin_four_apply_mul_apply {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq (DirichletCharacter R 8)] (ψ ρ : DirichletCharacter R 8) :
    ∑ a : Fin 4, ψ (2 * (a : ℕ) + 1) * ρ (2 * (a : ℕ) + 1) = if ψ = ρ then 4 else 0 := by
  simp_rw [← MulChar.mul_apply]
  split_ifs with h
  · subst h
    rw [← sq, sq_eq_one_of_level_eight, Fin.sum_univ_four]
    simp_rw [MulChar.one_apply (isUnit_two_mul_add_one_fin_four _)]
    norm_num
  · rw [sum_fin_four_apply_eq_sum]
    exact MulChar.sum_eq_zero_of_ne_one (mul_eq_one_iff_eq_of_level_eight.not.mpr h)

variable (R : Type*) [CommRing R] [IsDomain R]
  [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod 8)ˣ)]

/-- *Orthogonality of the units modulo eight over the characters.* For a unit {lean}`a` modulo eight
and any {lean}`b`, with values in an integral domain with enough roots of unity,
{lean}`∑ χ : DirichletCharacter R 8, χ a * χ b` is $`4` if $`a = b` and $`0` otherwise. -/
theorem sum_apply_mul_apply_of_level_eight {a : ZMod 8} (ha : IsUnit a) (b : ZMod 8) :
    ∑ χ : DirichletCharacter R 8, χ a * χ b = if a = b then 4 else 0 := by
  obtain ⟨u, rfl⟩ := ha
  have hinv : (u : ZMod 8)⁻¹ = u := by
    rw [ZMod.inv_coe_unit, (by decide : ∀ u : (ZMod 8)ˣ, u⁻¹ = u) u]
  have h := sum_char_inv_mul_char_eq R u.isUnit b
  have htot : Nat.totient 8 = 4 := by decide
  rw [hinv, htot, Nat.cast_ofNat] at h
  exact h

/-- *Orthogonality of the odd residues modulo eight over the characters.* With values in an integral
domain with enough roots of unity, $`\sum_{\chi} \chi(2 \cdot a + 1) \cdot \chi(2 \cdot b + 1)` is
$`4` if $`a = b` and $`0` otherwise. -/
theorem sum_apply_fin_four_mul_apply_fin_four (a b : Fin 4) :
    ∑ χ : DirichletCharacter R 8, χ (2 * (a : ℕ) + 1) * χ (2 * (b : ℕ) + 1) =
      if a = b then 4 else 0 := by
  rw [sum_apply_mul_apply_of_level_eight R (isUnit_two_mul_add_one_fin_four a)]
  exact if_congr two_mul_add_one_fin_four_inj rfl rfl

end DirichletCharacter

namespace TauCeti

open DirichletCharacter

variable (R : Type*) [CommRing R]

/-- The character table of level eight on the odd residues: the matrix whose row $`\chi` and column
$`a` in {lean}`Fin 4` is the value $`\chi(2 \cdot a + 1)` at the odd residue $`2 \cdot a + 1` modulo
eight. -/
noncomputable def modEightCharacterMatrix : Matrix (DirichletCharacter R 8) (Fin 4) R :=
  Matrix.of fun χ a ↦ χ (2 * (a : ℕ) + 1)

/-- The entries of the character table of level eight. -/
@[simp]
theorem modEightCharacterMatrix_apply (χ : DirichletCharacter R 8) (a : Fin 4) :
    modEightCharacterMatrix R χ a = χ (2 * (a : ℕ) + 1) :=
  (rfl)

/-- The rows of the character table of level eight are orthogonal of squared length four:
$`H \cdot H^T = 4`. -/
theorem modEightCharacterMatrix_mul_transpose [IsDomain R]
    [DecidableEq (DirichletCharacter R 8)] :
    modEightCharacterMatrix R * (modEightCharacterMatrix R).transpose = 4 := by
  ext ψ ρ
  rw [Matrix.mul_apply]
  simp only [modEightCharacterMatrix_apply, Matrix.transpose_apply]
  rw [sum_fin_four_apply_mul_apply, Matrix.ofNat_apply]
  split_ifs <;> simp_all

/-- The columns of the character table of level eight are orthogonal of squared length four:
$`H^T \cdot H = 4`. -/
theorem modEightCharacterMatrix_transpose_mul [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod 8)ˣ)] :
    (modEightCharacterMatrix R).transpose * modEightCharacterMatrix R = 4 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [modEightCharacterMatrix_apply, Matrix.transpose_apply]
  rw [sum_apply_fin_four_mul_apply_fin_four, Matrix.ofNat_apply]
  split_ifs <;> simp_all

end TauCeti
