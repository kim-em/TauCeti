/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Finsupp
public import TauCeti.Algebra.Group.FreeCommMonoidCharacter
import Mathlib.Algebra.Group.Nat.Hom
import TauCeti.Data.Finsupp.Multiset
import scripts.DocRoles

set_option doc.verso true

/-!
# Bicharacters on the natural numbers

A value at the pair $`(1, 1)` determines a multiplicative bicharacter on two copies of
the additive monoid of natural numbers.

On multidegrees {forward_lean}`I →₀ ℕ`, any matrix $`\chi` is the matrix of values on simple degrees
of the bicharacter {forward_lean}`AddChar.finsuppBichar χ`. Two bicharacters whose values on
simple degrees are mutually inverse after transposition are mutually inverse after transposition on
all multidegrees
({forward}`AddChar.apply_swap_mul_apply_eq_one_of_single`); in particular this holds for
bicharacters with values a symmetric matrix and its pointwise inverse
({forward}`AddChar.apply_swap_mul_apply_eq_one_of_mul_eq_one`).
-/

public section

namespace AddChar

variable {M : Type*} [CommMonoid M]

/-- The bicharacter on the natural numbers obtained by specifying its value at $`(1, 1)`. -/
def natBichar (q : M) : AddChar ℕ (AddChar ℕ M) :=
  toMonoidHomEquiv.symm (powersHom _ (toMonoidHomEquiv.symm (powersHom _ q)))

/-- Evaluation of the natural-number bicharacter raises its parameter to the product of degrees. -/
@[simp]
theorem natBichar_apply (q : M) (j i : ℕ) : natBichar q j i = q ^ (j * i) := by
  simp only [natBichar, toMonoidHomEquiv_symm_apply, powersHom_apply,
    toAdd_ofAdd, pow_eq_nsmul, AddChar.nsmul_apply]
  rw [← pow_mul, Nat.mul_comm]

/-- The parameter one gives the trivial bicharacter. -/
@[simp]
theorem natBichar_one : natBichar (1 : M) = 1 := by
  ext j i
  simp

/-- The bicharacter on multidegrees with values $`\chi i j` on simple degrees, obtained by extending
each row of {lean}`χ` and then the family of rows through the universal property
{name}`TauCeti.freeCommMonoidCharEquiv` of {lean}`I →₀ ℕ`. -/
noncomputable def finsuppBichar {I : Type*} (χ : I → I → M) :
    AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) M) :=
  toMonoidHomEquiv.symm <| TauCeti.freeCommMonoidCharEquiv.symm fun i =>
    toMonoidHomEquiv.symm (TauCeti.freeCommMonoidCharEquiv.symm (χ i))

/-- The bicharacter of a matrix takes the value {lean}`χ i j` on the simple degrees {lean}`i` and
{lean}`j`. -/
@[simp]
theorem finsuppBichar_single_single {I : Type*} (χ : I → I → M) (i j : I) :
    finsuppBichar χ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j := by
  simp only [finsuppBichar, toMonoidHomEquiv_symm_apply,
    ← TauCeti.freeCommMonoidCharEquiv_apply, MulEquiv.apply_symm_apply]

/-- Two bicharacters on multidegrees whose values on simple degrees are mutually inverse, after
transposition, are mutually inverse on all multidegrees: {lean}`ψ' n m * ψ m n = 1`. -/
theorem apply_swap_mul_apply_eq_one_of_single {I R : Type*} [CommMonoid R]
    {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (h : ∀ i j, ψ' (Finsupp.single j 1) (Finsupp.single i 1) *
      ψ (Finsupp.single i 1) (Finsupp.single j 1) = 1) (m n : I →₀ ℕ) :
    ψ' n m * ψ m n = 1 := by
  have hs (i : I) (n : I →₀ ℕ) : ψ' n (Finsupp.single i 1) * ψ (Finsupp.single i 1) n = 1 := by
    induction n using Finsupp.induction_add_single_one with
    | zero => simp [map_zero_eq_one]
    | add_single_one j n hn =>
      simp only [map_add_eq_mul, _root_.mul_apply]
      rw [mul_mul_mul_comm, hn, h i j, one_mul]
  induction m using Finsupp.induction_add_single_one with
  | zero => simp [map_zero_eq_one]
  | add_single_one i m hm =>
    simp only [map_add_eq_mul, _root_.mul_apply]
    rw [mul_mul_mul_comm, hm, hs, one_mul]

/-- Bicharacters on multidegrees with values a symmetric matrix {lean}`χ` and its pointwise inverse
{lean}`χ'` on simple degrees are mutually inverse after transposition. -/
theorem apply_swap_mul_apply_eq_one_of_mul_eq_one {I R : Type*} [CommMonoid R]
    {χ χ' : I → I → R} (hχ : ∀ i j, χ i j = χ j i) (hinv : ∀ i j, χ' i j * χ i j = 1)
    {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
    (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = χ' i j) (m n : I →₀ ℕ) :
    ψ n m * ψ' m n = 1 :=
  apply_swap_mul_apply_eq_one_of_single (fun i j => by rw [hψ, hψ', hχ j i, mul_comm, hinv]) m n

end AddChar
