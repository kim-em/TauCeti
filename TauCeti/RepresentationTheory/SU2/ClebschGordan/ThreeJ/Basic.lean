/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import TauCeti.RepresentationTheory.SU2.ClebschGordan.SpecialValues
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Symmetry

set_option doc.verso true

/-!
# The 3-j symbol

The 3-j symbol of Wigner is the Clebsch–Gordan coefficient with the third magnetic quantum number
reversed, a sign and the dimension factor divided out \[Edmonds, (3.7.3)\]:

$`(j_1\ j_2\ j_3;\ m_1\ m_2\ m_3) = (-1)^{j_1 - j_2 - m_3} (2j_3 + 1)^{-1/2} (j_1 m_1 j_2 m_2 \mid j_1 j_2 j_3, -m_3)`.

It has a larger symmetry than the Clebsch–Gordan coefficient: it is invariant under the even
permutations of its three columns and changes by the sign $`(-1)^{j_1 + j_2 + j_3}` under the odd
permutations and under the reversal of all magnetic quantum numbers.

## Conventions

As in {name}`TauCeti.SU2.clebschGordan`, the spin $`j_r = d_r / 2` is given by its double
$`d_r \in \mathbb{N}` and the magnetic quantum number $`m_r = i_r - d_r / 2` by its index
$`i_r \le d_r`. The condition $`m_1 + m_2 + m_3 = 0` reads $`2 (i_1 + i_2 + i_3) = d_1 + d_2 + d_3`
in indices.

## Main definitions

* {forward}`TauCeti.SU2.threeJ`: the 3-j symbol $`(j_1\ j_2\ j_3;\ m_1\ m_2\ m_3)` of
  $`d_1, d_2, d_3, i_1, i_2, i_3` \[Edmonds, (3.7.3)\].

## Main results

* {forward}`TauCeti.SU2.threeJ_eq_zero_of_notMem_support`,
  {forward}`TauCeti.SU2.mem_support_of_threeJ_ne_zero`: the 3-j symbol vanishes unless
  $`(j_1, j_2, j_3)` is an admissible triple, every index is in range and $`m_1 + m_2 + m_3 = 0`.
* {forward}`TauCeti.SU2.clebschGordan_eq_threeJ`: the Clebsch–Gordan coefficient through the 3-j
  symbol (DLMF 34.1.1).
* {forward}`TauCeti.SU2.threeJ_eq_racahSum`: Racah's single-sum form (DLMF 34.2.4).
* {forward}`TauCeti.SU2.threeJ_cycle`, {forward}`TauCeti.SU2.threeJ_swap`,
  {forward}`TauCeti.SU2.threeJ_reflect`: the symmetries under even and odd permutations of the
  columns and under reversal of the magnetic quantum numbers \[Edmonds, (3.7.4)–(3.7.6)\].
* {forward}`TauCeti.SU2.sum_threeJ_mul_threeJ`, {forward}`TauCeti.SU2.sum_threeJ_mul_threeJ_right`:
  the two orthogonality relations \[Edmonds, (3.7.7)–(3.7.8)\].
* {forward}`TauCeti.SU2.sqrt_mul_threeJ_succ_succ`, {forward}`TauCeti.SU2.threeJ_casimir`: the
  recursions DLMF 34.3.13 in the spins $`j_2`, $`j_3` and DLMF 34.3.14 in the magnetic quantum
  numbers $`m_2`, $`m_3`.
* {forward}`TauCeti.SU2.threeJ_spin_zero`, {forward}`TauCeti.SU2.threeJ_zero_zero_zero_of_odd`: the
  special values $`(j\ j\ 0;\ m\ {-m}\ 0) = (-1)^{j - m} / \sqrt{2j + 1}` (DLMF 34.3.1) and
  $`(l_1\ l_2\ l_3;\ 0\ 0\ 0) = 0` for odd $`l_1 + l_2 + l_3` \[Edmonds, (3.7.14)\].

## References

* \[Edmonds\] A. R. Edmonds, _Angular Momentum in Quantum Mechanics_, Princeton University Press,
  1957, §3.7. Equation numbers and pages refer to the 1957 printing.
* NIST Digital Library of Mathematical Functions, §§34.1–34.3, {url}`https://dlmf.nist.gov/34`.

The definition, in this encoding by doubled spins and indices, follows the prior formalization
lean-SFVK of B. J. Braams ({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0), file
[SFVK/ClebschGordan/Basic/Coefficients.lean](https://github.com/bjbraams/lean-SFVK/blob/HEAD/SFVK/ClebschGordan/Basic/Coefficients.lean);
the statements follow
[SFVK/ClebschGordan/ThreeJ.lean](https://github.com/bjbraams/lean-SFVK/blob/HEAD/SFVK/ClebschGordan/ThreeJ.lean).
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset

/-- *The 3-j symbol* \[Edmonds, (3.7.3)\]:
$`(j_1\ j_2\ j_3;\ m_1\ m_2\ m_3) = (-1)^{j_1 - j_2 - m_3} (2j_3 + 1)^{-1/2} (j_1 m_1 j_2 m_2 \mid j_1 j_2 j_3, -m_3)`,
with $`j_r = d_r / 2` and $`m_r = i_r - d_r / 2`; the index of $`-m_3` is {lean}`d₃ - i₃`, and
{lean}`2 * d₃` is added to the exponent to keep it a natural number. It is $`0` for
{lean}`i₃ > d₃`. -/
def threeJ (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) : ℝ :=
  if i₃ ≤ d₃ then
    (-1) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) / Real.sqrt (d₃ + 1) *
      clebschGordan d₁ d₂ d₃ i₁ i₂ (d₃ - i₃)
  else 0

/-- The 3-j symbol, unfolded. -/
theorem threeJ_def (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      if i₃ ≤ d₃ then
        (-1) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) / Real.sqrt (d₃ + 1) *
          clebschGordan d₁ d₂ d₃ i₁ i₂ (d₃ - i₃)
      else 0 :=
  (rfl)

/-- *Selection rules* \[Edmonds, p. 46\]: the 3-j symbol vanishes unless $`(j_1, j_2, j_3)` is an
admissible triple, every index is in range and $`m_1 + m_2 + m_3 = 0`. -/
theorem threeJ_eq_zero_of_notMem_support {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ}
    (h : ¬(IsTriad d₁ d₂ d₃ ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃ ∧
      2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃)) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ = 0 := by
  rw [threeJ_def]
  split_ifs with h₃
  · rw [clebschGordan_eq_zero_of_notMem_support, mul_zero]
    exact fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1, h₃, by omega⟩
  · rfl

/-- *Selection rules*, contrapositive: a nonzero 3-j symbol has an admissible triple
$`(j_1, j_2, j_3)`, every index in range and $`m_1 + m_2 + m_3 = 0`. -/
theorem mem_support_of_threeJ_ne_zero {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ}
    (h : threeJ d₁ d₂ d₃ i₁ i₂ i₃ ≠ 0) :
    IsTriad d₁ d₂ d₃ ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃ ∧ 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃ := by
  by_contra hs
  exact h (threeJ_eq_zero_of_notMem_support hs)

/-- The Clebsch–Gordan coefficient through the 3-j symbol (DLMF 34.1.1): for $`|m| \le j`,
$`(j_1 \; m_1 \; j_2 \; m_2 \mid j_1 \; j_2 \; j \; m) = (-1)^{(d_1 + d_2 - d)/2 + i + d_2} \sqrt{2j + 1} \, (j_1 \; j_2 \; j; m_1 \; m_2 \; {-m})`.
On the support the exponent has the parity of DLMF's $`j_1 - j_2 + m`. -/
theorem clebschGordan_eq_threeJ (d₁ d₂ d i₁ i₂ : ℕ) {i : ℕ} (hi : i ≤ d) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      (-1) ^ ((d₁ + d₂ - d) / 2 + i + d₂) * Real.sqrt (d + 1) * threeJ d₁ d₂ d i₁ i₂ (d - i) := by
  rw [threeJ_def, ite_eq_left (Nat.sub_le d i), Nat.sub_sub_self hi]
  by_cases ht : IsTriad d₁ d₂ d
  · obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 ht
    have hs : (-1 : ℝ) ^ ((d₁ + d₂ - d) / 2 + i + d₂) * (-1) ^ ((d₁ + d - d₂) / 2 + 2 * d - (d - i))
        = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
    have hd : Real.sqrt (d + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
    linear_combination (-clebschGordan d₁ d₂ d i₁ i₂ i) * hs
  · simp [clebschGordan_eq_zero_of_not_isTriad ht]

/-- *Racah's single-sum form of the 3-j symbol* (DLMF 34.2.4): for an admissible triple, indices
$`i_1 \le d_1`, $`i_2 \le d_2` and $`m_1 + m_2 + m_3 = 0`,
$`(j_1 \; j_2 \; j_3; m_1 \; m_2 \; m_3) = (-1)^{j_1 - j_2 - m_3} \Delta(j_1 \; j_2 \; j_3) \sqrt{\prod_r (j_r + m_r)! \, (j_r - m_r)!} \sum_s \dots`,
with the summand {name}`clebschGordanTerm` of Racah's formula. For $`i_3 > d_3` both sides are $`0`.
-/
theorem threeJ_eq_racahSum {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ} (h : IsTriad d₁ d₂ d₃) (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      (-1) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) * triangleCoefficient d₁ d₂ d₃ *
        Real.sqrt ((i₁.factorial * (d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial *
          i₃.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) *
        ∑ s ∈ Finset.range ((d₁ + d₂ - d₃) / 2 + 1), clebschGordanTerm d₁ d₂ d₃ i₁ i₂ s := by
  obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
  by_cases h₃ : i₃ ≤ d₃
  · rw [threeJ_def, ite_eq_left h₃, clebschGordan_of_isTriad h h₁ h₂ (Nat.sub_le _ _) (by omega),
      clebschGordanPrefactor_eq_mul_sq_triangleCoefficient, Nat.sub_sub_self h₃,
      mul_right_comm _ (d₃ - i₃).factorial i₃.factorial,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (triangleCoefficient_pos _ _ _).le]
    have hd : Real.sqrt (d₃ + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  · -- For `i₃ > d₃` every summand vanishes: it would need `j₁ + j₂ - j₃ ≤ i₁ + i₂`.
    rw [threeJ_def, ite_eq_right h₃, sum_eq_zero fun s _ ↦ clebschGordanTerm_eq_zero (by omega),
      mul_zero]

/-- *Even permutations* (Edmonds (3.7.4); DLMF 34.3.8): the 3-j symbol is invariant under the
cyclic permutation of its columns. -/
theorem threeJ_cycle (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ = threeJ d₂ d₃ d₁ i₂ i₃ i₁ := by
  by_cases hs : IsTriad d₁ d₂ d₃ ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃ ∧
      2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃
  · obtain ⟨ht, h₁, h₂, h₃, hm⟩ := hs
    obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 ht
    rw [threeJ_def, threeJ_def, ite_eq_left h₃, ite_eq_left h₁,
      clebschGordan_swap d₁ d₂ d₃ i₁ i₂ (d₃ - i₃),
      clebschGordan_rotate (d₁ := d₂) (d₂ := d₁) h₁ (Nat.sub_le d₃ i₃), Nat.sub_sub_self h₃,
      Real.sqrt_div (by positivity)]
    have hs : (-1 : ℝ) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) * (-1) ^ ((d₁ + d₂ - d₃) / 2) *
        (-1) ^ (d₂ - i₂) = (-1) ^ ((d₂ + d₁ - d₃) / 2 + 2 * d₁ - i₁) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
    have hd : Real.sqrt (d₃ + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [← hs]
    field_simp
  · rw [threeJ_eq_zero_of_notMem_support hs, threeJ_eq_zero_of_notMem_support]
    exact fun h' ↦ hs ⟨(isTriad_rotate _ _ _).2 h'.1, h'.2.2.2.1, h'.2.1, h'.2.2.1, by omega⟩

/-- *Odd permutations* (Edmonds (3.7.5); DLMF 34.3.9): exchanging the first two columns multiplies
the 3-j symbol by $`(-1)^{j_1 + j_2 + j_3}`; the other column exchanges follow by combining with
{name}`TauCeti.SU2.threeJ_cycle`. For an odd sum of the doubled spins both sides are $`0`. -/
theorem threeJ_swap (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ = (-1) ^ ((d₁ + d₂ + d₃) / 2) * threeJ d₂ d₁ d₃ i₂ i₁ i₃ := by
  by_cases hs : IsTriad d₁ d₂ d₃ ∧ i₃ ≤ d₃
  · obtain ⟨ht, h₃⟩ := hs
    obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 ht
    rw [threeJ_def, threeJ_def, ite_eq_left h₃, ite_eq_left h₃,
      clebschGordan_swap d₁ d₂ d₃ i₁ i₂ (d₃ - i₃)]
    have hs : (-1 : ℝ) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) * (-1) ^ ((d₁ + d₂ - d₃) / 2) =
        (-1) ^ ((d₁ + d₂ + d₃) / 2) * (-1) ^ ((d₂ + d₃ - d₁) / 2 + 2 * d₃ - i₃) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
    linear_combination (clebschGordan d₂ d₁ d₃ i₂ i₁ (d₃ - i₃) / Real.sqrt (d₃ + 1)) * hs
  · rw [not_and_or] at hs
    rcases hs with ht | h₃
    · rw [threeJ_eq_zero_of_notMem_support fun h' ↦ ht h'.1,
        threeJ_eq_zero_of_notMem_support fun h' ↦ ht ((isTriad_comm _ _ _).1 h'.1), mul_zero]
    · rw [threeJ_eq_zero_of_notMem_support fun h' ↦ h₃ h'.2.2.2.1,
        threeJ_eq_zero_of_notMem_support fun h' ↦ h₃ h'.2.2.2.1, mul_zero]

/-- *Reversal of the magnetic quantum numbers* (Edmonds (3.7.6); DLMF 34.3.10):
$`(j_1 \; j_2 \; j_3; m_1 \; m_2 \; m_3) = (-1)^{j_1 + j_2 + j_3} (j_1 \; j_2 \; j_3; {-m_1} \; {-m_2} \; {-m_3})`.
For an odd sum of the doubled spins both sides are $`0`. -/
theorem threeJ_reflect {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ} (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (h₃ : i₃ ≤ d₃) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      (-1) ^ ((d₁ + d₂ + d₃) / 2) * threeJ d₁ d₂ d₃ (d₁ - i₁) (d₂ - i₂) (d₃ - i₃) := by
  by_cases hs : IsTriad d₁ d₂ d₃ ∧ 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃
  · obtain ⟨ht, hm⟩ := hs
    obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 ht
    rw [threeJ_def, threeJ_def, ite_eq_left h₃, ite_eq_left (Nat.sub_le d₃ i₃),
      clebschGordan_reflect h₁ h₂ (Nat.sub_le d₃ i₃), Nat.sub_sub_self h₃]
    have hs : (-1 : ℝ) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) * (-1) ^ ((d₁ + d₂ - d₃) / 2) =
        (-1) ^ ((d₁ + d₂ + d₃) / 2) * (-1) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - (d₃ - i₃)) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
    linear_combination
      (clebschGordan d₁ d₂ d₃ (d₁ - i₁) (d₂ - i₂) i₃ / Real.sqrt (d₃ + 1)) * hs
  · rw [threeJ_eq_zero_of_notMem_support fun h' ↦ hs ⟨h'.1, h'.2.2.2.2⟩,
      threeJ_eq_zero_of_notMem_support fun h' ↦ hs ⟨h'.1, by omega⟩, mul_zero]

/-- *Orthogonality in $`(j_3, m_3)`* (Edmonds (3.7.8); DLMF 34.3.16): for $`|m_3| \le j_3`,
$`(2j_3 + 1) \sum_{m_1 m_2} (j_1 \; j_2 \; j_3; m_1 \; m_2 \; m_3) (j_1 \; j_2 \; j_3'; m_1 \; m_2 \; m_3') = \delta_{j_3 j_3'} \delta_{m_3 m_3'}`
when $`(j_1, j_2, j_3)` is an admissible triple, and $`0` otherwise. -/
theorem sum_threeJ_mul_threeJ {d₁ d₂ d₃ d₃' i₃ i₃' : ℕ} (h₃ : i₃ ≤ d₃) :
    ((d₃ + 1 : ℕ) : ℝ) * ∑ i₁ ∈ Finset.range (d₁ + 1), ∑ i₂ ∈ Finset.range (d₂ + 1),
        threeJ d₁ d₂ d₃ i₁ i₂ i₃ * threeJ d₁ d₂ d₃' i₁ i₂ i₃' =
      if d₃ = d₃' ∧ i₃ = i₃' ∧ IsTriad d₁ d₂ d₃ then 1 else 0 := by
  by_cases hs : IsTriad d₁ d₂ d₃ ∧ i₃' ≤ d₃'
  · obtain ⟨ht, h₃'⟩ := hs
    simp only [threeJ_def, ite_eq_left h₃, ite_eq_left h₃']
    have hsum := sum_clebschGordan_mul_clebschGordan (d' := d₃') (i' := d₃' - i₃') ht
      (Nat.sub_le d₃ i₃)
    simp only [mul_mul_mul_comm (_ / _), ← mul_sum] at hsum ⊢
    rw [hsum]
    by_cases he : d₃ = d₃' ∧ i₃ = i₃'
    · obtain ⟨rfl, rfl⟩ := he
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl, ht⟩, mul_one, div_mul_div_comm, ← sq, ← sq,
        ← pow_mul, pow_mul', neg_one_sq, one_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
    · rw [ite_eq_right fun h ↦ he ⟨h.1, by omega⟩, ite_eq_right fun h ↦ he ⟨h.1, h.2.1⟩, mul_zero,
        mul_zero]
  · -- Off the support, every summand and the right side vanish.
    rw [ite_eq_right fun (h : d₃ = d₃' ∧ i₃ = i₃' ∧ IsTriad d₁ d₂ d₃) ↦ hs ⟨h.2.2, by omega⟩,
      sum_eq_zero fun i₁ _ ↦ sum_eq_zero fun i₂ _ ↦ ?_, mul_zero]
    rcases not_and_or.1 hs with ht | h₃'
    · rw [threeJ_eq_zero_of_notMem_support fun h ↦ ht h.1, zero_mul]
    · rw [threeJ_eq_zero_of_notMem_support (d₃ := d₃') fun h ↦ h₃' h.2.2.2.1, mul_zero]

/-- *Orthogonality in $`(m_1, m_2)`* (Edmonds (3.7.7); DLMF 34.3.17): for $`|m_1| \le j_1` and
$`|m_2| \le j_2`,
$`\sum_{j_3 m_3} (2j_3 + 1) (j_1 \; j_2 \; j_3; m_1 \; m_2 \; m_3) (j_1 \; j_2 \; j_3; m_1' \; m_2' \; m_3) = \delta_{m_1 m_1'} \delta_{m_2 m_2'}`,
the sum over all $`j_3 \le j_1 + j_2` and $`|m_3| \le j_3`. -/
theorem sum_threeJ_mul_threeJ_right {d₁ d₂ i₁ i₂ i₁' i₂' : ℕ} (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) :
    ∑ d₃ ∈ Finset.range (d₁ + d₂ + 1), ∑ i₃ ∈ Finset.range (d₃ + 1),
        ((d₃ + 1 : ℕ) : ℝ) * threeJ d₁ d₂ d₃ i₁ i₂ i₃ * threeJ d₁ d₂ d₃ i₁' i₂' i₃ =
      if i₁ = i₁' ∧ i₂ = i₂' then 1 else 0 := by
  rw [← sum_clebschGordan_mul_clebschGordan_right h₁ h₂]
  refine sum_congr rfl fun d₃ _ ↦ ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i₃ hi₃ ↦ ?_
  have hi : i₃ ≤ d₃ := Nat.lt_succ_iff.1 (mem_range.1 hi₃)
  have hd : Real.sqrt (d₃ + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Nat.add_sub_cancel, threeJ_def, threeJ_def, ite_eq_left (Nat.sub_le d₃ i₃),
    ite_eq_left (Nat.sub_le d₃ i₃), Nat.sub_sub_self hi]
  field_simp
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- *The Casimir recursion* (DLMF 34.3.14):
$`(j_1(j_1 + 1) - j_2(j_2 + 1) - j_3(j_3 + 1) - 2 m_2 m_3) (j_1 \; j_2 \; j_3; m_1 \; m_2 \; m_3)`
equals
$`\sqrt{(j_2 - m_2)(j_2 + m_2 + 1)(j_3 - m_3 + 1)(j_3 + m_3)} \, (j_1 \; j_2 \; j_3; m_1 \;\; m_2 + 1 \;\; m_3 - 1) + \sqrt{(j_2 - m_2 + 1)(j_2 + m_2)(j_3 - m_3)(j_3 + m_3 + 1)} \, (j_1 \; j_2 \; j_3; m_1 \;\; m_2 - 1 \;\; m_3 + 1)`,
for all indices; a symbol with an index out of range is $`0`, and so is the factor in front of it
whenever the truncated subtraction $`i_2 - 1` or $`i_3 - 1` would leave the range. -/
theorem threeJ_casimir (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) :
    ((d₁ : ℝ) / 2 * ((d₁ : ℝ) / 2 + 1) - (d₂ : ℝ) / 2 * ((d₂ : ℝ) / 2 + 1) -
        (d₃ : ℝ) / 2 * ((d₃ : ℝ) / 2 + 1) - 2 * ((i₂ : ℝ) - d₂ / 2) * ((i₃ : ℝ) - d₃ / 2)) *
        threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      Real.sqrt (((d₂ - i₂) * (i₂ + 1) * (d₃ + 1 - i₃) * i₃ : ℕ) : ℝ) *
          threeJ d₁ d₂ d₃ i₁ (i₂ + 1) (i₃ - 1) +
        Real.sqrt (((d₂ + 1 - i₂) * i₂ * (d₃ - i₃) * (i₃ + 1) : ℕ) : ℝ) *
          threeJ d₁ d₂ d₃ i₁ (i₂ - 1) (i₃ + 1) := by
  -- After a cyclic permutation the magnetic number `m₁` is the one fixed by the definition, so
  -- all three symbols are the same multiple of Clebsch–Gordan coefficients coupling to spin `j₁`.
  rw [threeJ_cycle d₁ d₂ d₃ i₁ i₂ i₃, threeJ_cycle d₁ d₂ d₃ i₁ (i₂ + 1) (i₃ - 1),
    threeJ_cycle d₁ d₂ d₃ i₁ (i₂ - 1) (i₃ + 1)]
  simp only [threeJ_def]
  split_ifs
  · linear_combination ((-1) ^ ((d₂ + d₁ - d₃) / 2 + 2 * d₁ - i₁) / Real.sqrt (d₁ + 1)) *
      clebschGordan_casimir d₂ d₃ d₁ i₂ i₃ (d₁ - i₁)
  · simp

/-- *The recursion in the spins* (DLMF 34.3.13): for spins $`j_2 + \frac{1}{2}` and
$`j_3 + \frac{1}{2}`, with $`J = j_1 + j_2 + j_3 + 1` their sum with $`j_1`,
$`\sqrt{(J + 1)(J - 2j_1)} \, (j_1 \;\; j_2 + \tfrac{1}{2} \;\; j_3 + \tfrac{1}{2}; m_1 \; m_2 \; m_3)`
equals
$`\sqrt{(j_2 + m_2 + \tfrac{1}{2})(j_3 - m_3 + \tfrac{1}{2})} \, (j_1 \; j_2 \; j_3; m_1 \;\; m_2 - \tfrac{1}{2} \;\; m_3 + \tfrac{1}{2}) - \sqrt{(j_2 - m_2 + \tfrac{1}{2})(j_3 + m_3 + \tfrac{1}{2})} \, (j_1 \; j_2 \; j_3; m_1 \;\; m_2 + \tfrac{1}{2} \;\; m_3 - \tfrac{1}{2})`,
for all indices; a symbol with an index out of range is $`0`, and so is the factor in front of it
whenever the truncated subtraction $`i_2 - 1` or $`i_3 - 1` would leave the range. -/
theorem sqrt_mul_threeJ_succ_succ (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) :
    Real.sqrt ((((d₁ + d₂ + d₃) / 2 + 2) * ((d₂ + d₃ + 2 - d₁) / 2) : ℕ) : ℝ) *
        threeJ d₁ (d₂ + 1) (d₃ + 1) i₁ i₂ i₃ =
      Real.sqrt ((i₂ * (d₃ + 1 - i₃) : ℕ) : ℝ) * threeJ d₁ d₂ d₃ i₁ (i₂ - 1) i₃ -
        Real.sqrt (((d₂ + 1 - i₂) * i₃ : ℕ) : ℝ) * threeJ d₁ d₂ d₃ i₁ i₂ (i₃ - 1) := by
  -- As for `threeJ_casimir`, a cyclic permutation reduces to Clebsch–Gordan coefficients coupling
  -- to spin `j₁`, all with the same sign.
  rw [threeJ_cycle d₁ (d₂ + 1) (d₃ + 1) i₁ i₂ i₃, threeJ_cycle d₁ d₂ d₃ i₁ (i₂ - 1) i₃,
    threeJ_cycle d₁ d₂ d₃ i₁ i₂ (i₃ - 1)]
  simp only [threeJ_def]
  split_ifs
  · have h := sqrt_mul_clebschGordan_succ_succ d₂ d₃ d₁ i₂ i₃ (d₁ - i₁)
    rw [show d₂ + d₃ + d₁ = d₁ + d₂ + d₃ by ring] at h
    rw [show d₂ + 1 + d₁ - (d₃ + 1) = d₂ + d₁ - d₃ by omega]
    linear_combination ((-1) ^ ((d₂ + d₁ - d₃) / 2 + 2 * d₁ - i₁) / Real.sqrt (d₁ + 1)) * h
  · simp

/-- *Spin zero* (DLMF 34.3.1): $`(j \; j \; 0; m \; {-m} \; 0) = (-1)^{j - m} / \sqrt{2j + 1}` for
$`|m| \le j`. -/
theorem threeJ_spin_zero {d i : ℕ} (h : i ≤ d) :
    threeJ d d 0 i (d - i) 0 = (-1) ^ (d - i) / Real.sqrt (d + 1) := by
  rw [threeJ_def, ite_eq_left le_rfl, Nat.sub_self, clebschGordan_spin_zero h]
  simp

/-- *Vanishing magnetic numbers, odd sum* (Edmonds (3.7.14); DLMF 34.3.5):
$`(l_1 \; l_2 \; l_3; 0 \; 0 \; 0) = 0` for integer spins with $`l_1 + l_2 + l_3` odd. -/
theorem threeJ_zero_zero_zero_of_odd {l₁ l₂ l₃ : ℕ} (h : Odd (l₁ + l₂ + l₃)) :
    threeJ (2 * l₁) (2 * l₂) (2 * l₃) l₁ l₂ l₃ = 0 := by
  have hr := threeJ_reflect (d₁ := 2 * l₁) (d₂ := 2 * l₂) (d₃ := 2 * l₃) (i₁ := l₁) (i₂ := l₂)
    (i₃ := l₃) (by omega) (by omega) (by omega)
  -- the reflection fixes the zero magnetic numbers and contributes the sign `(-1)^{l₁+l₂+l₃}`
  have hl (l : ℕ) : 2 * l - l = l := by omega
  have hsum : (2 * l₁ + 2 * l₂ + 2 * l₃) / 2 = l₁ + l₂ + l₃ := by omega
  rw [hl, hl, hl, hsum, h.neg_one_pow] at hr
  linarith

end TauCeti.SU2
