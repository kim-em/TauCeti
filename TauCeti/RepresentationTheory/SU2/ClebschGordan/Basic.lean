/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Triad
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clebsch–Gordan coefficients of $`\operatorname{SU}(2)` by Racah's formula

The tensor product of the irreducible representations of $`\operatorname{SU}(2)` of spins $`j_1` and
$`j_2` decomposes, without multiplicity, into the irreducible representations of the spins
$`j = |j_1 - j_2|, |j_1 - j_2| + 1, \ldots, j_1 + j_2`. The Clebsch–Gordan coefficient
$`(j_1 m_1 j_2 m_2 | j_1 j_2 j m)` is the component of the coupled vector of spin $`j` and weight
$`m` along the product vector $`e_{m_1} \otimes e_{m_2}`. This file defines these real numbers by
Racah's closed formula and records the elementary facts about their support. Its support is
described by the admissible triples {name}`TauCeti.SU2.IsTriad` of spins $`(j_1, j_2, j)`.

## Conventions

The conventions are those of Edmonds \[Edmonds\], which agree with DLMF Chapter 34. Spins and
magnetic quantum numbers are encoded by natural numbers: the spin $`j = d / 2` is given by its
double $`d : \mathbb{N}`, and the magnetic quantum number $`m = i - d / 2` by its index
$`i : \mathbb{N}`, which is meaningful for $`i \le d`. So Edmonds's order $`m = j, \ldots, -j` is
$`i = d, \ldots, 0`. The condition $`m = m_1 + m_2` reads $`2 i + d_1 + d_2 = 2 i_1 + 2 i_2 + d` in
indices.

## Main definitions

* {forward_lean}`TauCeti.SU2.clebschGordan d₁ d₂ d i₁ i₂ i`: the Clebsch–Gordan coefficient
  $`(j_1 m_1 j_2 m_2 | j_1 j_2 j m)`, by Racah's formula \[Edmonds, (3.6.11)\], built from its
  summand {forward}`TauCeti.SU2.clebschGordanTerm` and the factor
  {forward}`TauCeti.SU2.clebschGordanPrefactor` under its square root. It is $`0` outside its
  support.
* {forward_lean}`TauCeti.SU2.triangleCoefficient d₁ d₂ d₃`: the triangle coefficient
  $`\Delta(j_1 j_2 j_3)` of DLMF 34.2.5.

## Main results

* {forward}`TauCeti.SU2.clebschGordan_eq_zero_of_not_isTriad`,
  {forward}`TauCeti.SU2.clebschGordan_eq_zero_of_ne`: the selection rules: the coefficient vanishes
  for an inadmissible triple and unless $`m = m_1 + m_2`;
  {forward}`TauCeti.SU2.clebschGordan_eq_zero_of_notMem_support` combines them with the ranges of
  the indices, and {forward}`TauCeti.SU2.weight_eq_of_clebschGordan_ne_zero` is the second in
  contrapositive form.
* {forward}`TauCeti.SU2.clebschGordanPrefactor_eq_mul_sq_triangleCoefficient`: the factor under the
  square root is $`(2j + 1) \Delta(j_1 j_2 j)^2 \Pi_r (j_r + m_r)! (j_r - m_r)!`.
* {forward}`TauCeti.SU2.triangleCoefficient_comm`,
  {forward}`TauCeti.SU2.triangleCoefficient_rotate`: $`\Delta(j_1 j_2 j_3)` is invariant under
  permutations of the three spins.
* {forward}`TauCeti.SU2.clebschGordan_eq_sqrt_mul_clebschGordanTerm`: the coefficient when a single
  index contributes to Racah's sum.

## References

* \[Edmonds\] A. R. Edmonds, _Angular Momentum in Quantum Mechanics_, Princeton University Press,
  1957, §§3.1, 3.5–3.6. Equation numbers and pages refer to the 1957 printing.
* NIST Digital Library of Mathematical Functions, §34.2, {url}`https://dlmf.nist.gov/34.2`.

The definitions, in this encoding by doubled spins and indices, follow the prior formalization
lean-SFVK of B. J. Braams ({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0), file
[SFVK/ClebschGordan/Basic/Coefficients.lean](https://github.com/bjbraams/lean-SFVK/blob/HEAD/SFVK/ClebschGordan/Basic/Coefficients.lean).
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset

/-! ### Racah's formula -/

/-- The summand of Racah's formula \[Edmonds, (3.6.11)\] at the summation index {lean}`z`: with
$`L = j_1 + j_2 - j`, it is
$`(-1)^z / (z! (L - z)! (j_1 - m_1 - z)! (j_2 + m_2 - z)! (j - j_2 + m_1 + z)! (j - j_1 - m_2 + z)!)`,
and $`0` unless the arguments of the last four factorials are nonnegative. The term is meaningful
only for the indices $`z \le L` summed in {forward}`clebschGordan`: the condition $`z \le L` is not
checked, and for $`z > L` truncated subtraction turns $`(L - z)!` into $`0! = 1`. In indices
$`j_1 - m_1 = d_1 - i_1`, $`j_2 + m_2 = i_2`, $`j - j_2 + m_1 = i_1 - L` and
$`j - j_1 - m_2 = (d_2 - i_2) - L`. -/
def clebschGordanTerm (d₁ d₂ d i₁ i₂ z : ℕ) : ℝ :=
  if (d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
      z ≤ i₂ then
    (-1) ^ z / ((z.factorial * ((d₁ + d₂ - d) / 2 - z).factorial *
      (d₁ - i₁ - z).factorial * (i₂ - z).factorial *
      (z + i₁ - (d₁ + d₂ - d) / 2).factorial *
      (z + (d₂ - i₂) - (d₁ + d₂ - d) / 2).factorial : ℕ) : ℝ)
  else 0

/-- The factor under the square root in Racah's formula \[Edmonds, (3.6.11)\]:
$`(2j + 1) (j_1 + j_2 - j)! (j_1 - j_2 + j)! (-j_1 + j_2 + j)! / (j_1 + j_2 + j + 1)!`
times $`\prod_r (j_r + m_r)! (j_r - m_r)!`, the product over the three spins. -/
def clebschGordanPrefactor (d₁ d₂ d i₁ i₂ i : ℕ) : ℝ :=
  (((d + 1) * ((d₁ + d₂ - d) / 2).factorial * ((d₁ + d - d₂) / 2).factorial *
      ((d₂ + d - d₁) / 2).factorial * i₁.factorial * (d₁ - i₁).factorial * i₂.factorial *
      (d₂ - i₂).factorial * i.factorial * (d - i).factorial : ℕ) : ℝ) /
    (((d₁ + d₂ + d) / 2 + 1).factorial : ℕ)

/-- *The Clebsch–Gordan coefficient* $`(j_1 m_1 j_2 m_2 | j_1 j_2 j m)` \[Edmonds, (3.5.1)\],
with $`j_r = d_r / 2`, $`m_1 = i_1 - d_1 / 2`, $`m_2 = i_2 - d_2 / 2` and $`m = i - d / 2`, by
Racah's formula \[Edmonds, (3.6.11)\]: the square root of {name}`clebschGordanPrefactor` times
the sum of {name}`clebschGordanTerm` over $`0 \le z \le j_1 + j_2 - j`. It is $`0` unless
$`(j_1, j_2, j)` is an admissible triple, every index is in range and $`m = m_1 + m_2`. -/
def clebschGordan (d₁ d₂ d i₁ i₂ i : ℕ) : ℝ :=
  if IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i ≤ d ∧ 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d then
    Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
      ∑ z ∈ range ((d₁ + d₂ - d) / 2 + 1), clebschGordanTerm d₁ d₂ d i₁ i₂ z
  else 0

/-- The *triangle coefficient* of DLMF 34.2.5, for doubled spins:
$`\Delta(j_1\, j_2\, j_3) = \sqrt{\frac{(j_1 + j_2 - j_3)!\,(j_1 - j_2 + j_3)!\,(-j_1 + j_2 + j_3)!}{(j_1 + j_2 + j_3 + 1)!}}`.
-/
def triangleCoefficient (d₁ d₂ d₃ : ℕ) : ℝ :=
  Real.sqrt ((((d₁ + d₂ - d₃) / 2).factorial * ((d₁ + d₃ - d₂) / 2).factorial *
    ((d₂ + d₃ - d₁) / 2).factorial : ℕ) / (((d₁ + d₂ + d₃) / 2 + 1).factorial : ℕ))

/-- The summand of Racah's formula, unfolded. -/
theorem clebschGordanTerm_def (d₁ d₂ d i₁ i₂ z : ℕ) :
    clebschGordanTerm d₁ d₂ d i₁ i₂ z =
      if (d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
          z ≤ i₂ then
        (-1) ^ z / ((z.factorial * ((d₁ + d₂ - d) / 2 - z).factorial *
          (d₁ - i₁ - z).factorial * (i₂ - z).factorial *
          (z + i₁ - (d₁ + d₂ - d) / 2).factorial *
          (z + (d₂ - i₂) - (d₁ + d₂ - d) / 2).factorial : ℕ) : ℝ)
      else 0 :=
  (rfl)

/-- The factor under the square root in Racah's formula, unfolded. -/
theorem clebschGordanPrefactor_def (d₁ d₂ d i₁ i₂ i : ℕ) :
    clebschGordanPrefactor d₁ d₂ d i₁ i₂ i =
      (((d + 1) * ((d₁ + d₂ - d) / 2).factorial * ((d₁ + d - d₂) / 2).factorial *
          ((d₂ + d - d₁) / 2).factorial * i₁.factorial * (d₁ - i₁).factorial * i₂.factorial *
          (d₂ - i₂).factorial * i.factorial * (d - i).factorial : ℕ) : ℝ) /
        (((d₁ + d₂ + d) / 2 + 1).factorial : ℕ) :=
  (rfl)

/-- The summand of Racah's formula at an index {lean}`z` where it is nonzero, with the arguments
$`a = L - z`, $`b = d_1 - i_1 - z`, $`c = i_2 - z`, $`e = z + i_1 - L` and
$`f = z + (d_2 - i_2) - L` of its factorials evaluated, $`L = (d_1 + d_2 - d) / 2`. -/
theorem clebschGordanTerm_eq {d₁ d₂ d i₁ i₂ z a b c e f : ℕ}
    (ha : (d₁ + d₂ - d) / 2 - z = a) (hb : d₁ - i₁ - z = b) (hc : i₂ - z = c)
    (he : z + i₁ - (d₁ + d₂ - d) / 2 = e) (hf : z + (d₂ - i₂) - (d₁ + d₂ - d) / 2 = f)
    (h : (d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
      z ≤ i₂) :
    clebschGordanTerm d₁ d₂ d i₁ i₂ z =
      (-1) ^ z / ((z.factorial * a.factorial * b.factorial * c.factorial * e.factorial *
        f.factorial : ℕ) : ℝ) := by
  subst ha hb hc he hf
  exact ite_eq_left h

/-- The summand of Racah's formula vanishes at an index {lean}`z` where one of the arguments
$`z + i_1 - L`, $`z + (d_2 - i_2) - L`, $`d_1 - i_1 - z` or $`i_2 - z` of its factorials would be
negative, $`L = (d_1 + d_2 - d) / 2`. -/
theorem clebschGordanTerm_eq_zero {d₁ d₂ d i₁ i₂ z : ℕ}
    (h : ¬((d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
      z ≤ i₂)) :
    clebschGordanTerm d₁ d₂ d i₁ i₂ z = 0 :=
  ite_eq_right h

/-- The summand of Racah's formula is nonzero exactly at the indices {lean}`z` where all arguments
$`z + i_1 - L`, $`z + (d_2 - i_2) - L`, $`d_1 - i_1 - z` and $`i_2 - z` of its factorials are
nonnegative, $`L = (d_1 + d_2 - d) / 2`. -/
theorem clebschGordanTerm_ne_zero_iff {d₁ d₂ d i₁ i₂ z : ℕ} :
    clebschGordanTerm d₁ d₂ d i₁ i₂ z ≠ 0 ↔
      (d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
        z ≤ i₂ := by
  refine ⟨fun hz ↦ not_not.1 (mt clebschGordanTerm_eq_zero hz), fun h ↦ ?_⟩
  rw [clebschGordanTerm_eq rfl rfl rfl rfl rfl h]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

/-- The factor under the square root in Racah's formula, with the arguments
$`a = (d_1 + d_2 - d) / 2`, $`b = (d_1 + d - d_2) / 2`, $`c = (d_2 + d - d_1) / 2` and
$`s = (d_1 + d_2 + d) / 2` of its factorials evaluated. -/
theorem clebschGordanPrefactor_eq {d₁ d₂ d i₁ i₂ i a b c s : ℕ} (ha : (d₁ + d₂ - d) / 2 = a)
    (hb : (d₁ + d - d₂) / 2 = b) (hc : (d₂ + d - d₁) / 2 = c) (hs : (d₁ + d₂ + d) / 2 = s) :
    clebschGordanPrefactor d₁ d₂ d i₁ i₂ i =
      (((d + 1) * a.factorial * b.factorial * c.factorial * i₁.factorial * (d₁ - i₁).factorial *
          i₂.factorial * (d₂ - i₂).factorial * i.factorial * (d - i).factorial : ℕ) : ℝ) /
        ((s + 1).factorial : ℕ) := by
  subst ha hb hc hs
  rfl

/-- The triangle coefficient, unfolded. -/
theorem triangleCoefficient_def (d₁ d₂ d₃ : ℕ) :
    triangleCoefficient d₁ d₂ d₃ =
      Real.sqrt ((((d₁ + d₂ - d₃) / 2).factorial * ((d₁ + d₃ - d₂) / 2).factorial *
        ((d₂ + d₃ - d₁) / 2).factorial : ℕ) / (((d₁ + d₂ + d₃) / 2 + 1).factorial : ℕ)) :=
  (rfl)

/-- The square of the triangle coefficient is the ratio of factorials under its square root. -/
theorem sq_triangleCoefficient (d₁ d₂ d₃ : ℕ) :
    triangleCoefficient d₁ d₂ d₃ ^ 2 =
      (((d₁ + d₂ - d₃) / 2).factorial * ((d₁ + d₃ - d₂) / 2).factorial *
        ((d₂ + d₃ - d₁) / 2).factorial : ℕ) / (((d₁ + d₂ + d₃) / 2 + 1).factorial : ℕ) :=
  Real.sq_sqrt (by positivity)

/-- {name}`sq_triangleCoefficient` with the four halved sums given as equations, in the manner of
{name}`clebschGordanPrefactor_eq`. -/
theorem sq_triangleCoefficient_of_eq {d₁ d₂ d₃ x y z s : ℕ} (hx : (d₁ + d₂ - d₃) / 2 = x)
    (hy : (d₁ + d₃ - d₂) / 2 = y) (hz : (d₂ + d₃ - d₁) / 2 = z) (hs : (d₁ + d₂ + d₃) / 2 = s) :
    triangleCoefficient d₁ d₂ d₃ ^ 2 =
      ((x.factorial * y.factorial * z.factorial : ℕ) : ℝ) / ((s + 1).factorial : ℕ) := by
  subst hx hy hz hs
  exact sq_triangleCoefficient d₁ d₂ d₃

/-- The triangle coefficient is positive. -/
theorem triangleCoefficient_pos (d₁ d₂ d₃ : ℕ) : 0 < triangleCoefficient d₁ d₂ d₃ :=
  Real.sqrt_pos.2 (by positivity)

/-- The triangle coefficient is symmetric in its first two spins. -/
theorem triangleCoefficient_comm (d₁ d₂ d₃ : ℕ) :
    triangleCoefficient d₁ d₂ d₃ = triangleCoefficient d₂ d₁ d₃ := by
  rw [triangleCoefficient_def, triangleCoefficient_def, Nat.add_comm d₂ d₁, Nat.mul_right_comm]

/-- The triangle coefficient is invariant under the cyclic permutation of its spins. -/
theorem triangleCoefficient_rotate (d₁ d₂ d₃ : ℕ) :
    triangleCoefficient d₁ d₂ d₃ = triangleCoefficient d₂ d₃ d₁ := by
  rw [triangleCoefficient_def, triangleCoefficient_def, Nat.add_comm d₂ d₁, Nat.add_comm d₃ d₁,
    Nat.add_comm (d₂ + d₃) d₁, ← Nat.add_assoc]
  ac_rfl

/-- The triangle coefficient is symmetric in its last two spins. -/
theorem triangleCoefficient_swap_right (d₁ d₂ d₃ : ℕ) :
    triangleCoefficient d₁ d₂ d₃ = triangleCoefficient d₁ d₃ d₂ := by
  rw [triangleCoefficient_rotate, triangleCoefficient_comm, ← triangleCoefficient_rotate]

/-- The triangle coefficient $`\Delta(0 j j) = 1 / \sqrt{2j + 1}`. -/
theorem triangleCoefficient_zero_left (d : ℕ) :
    triangleCoefficient 0 d d = (Real.sqrt (d + 1))⁻¹ := by
  rw [triangleCoefficient_def, ← Real.sqrt_inv]
  congr 1
  rw [show (0 + d - d) / 2 = 0 by omega, show (0 + d + d) / 2 = d by omega,
    show (d + d - 0) / 2 = d by omega, Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  field_simp

/-- The factor under the square root in Racah's formula is positive. -/
theorem clebschGordanPrefactor_pos (d₁ d₂ d i₁ i₂ i : ℕ) :
    0 < clebschGordanPrefactor d₁ d₂ d i₁ i₂ i := by
  rw [clebschGordanPrefactor_def]
  positivity

/-- The factor under the square root in Racah's formula is
$`(2j + 1) \Delta(j_1 j_2 j)^2 \Pi_r (j_r + m_r)! (j_r - m_r)!`. -/
theorem clebschGordanPrefactor_eq_mul_sq_triangleCoefficient (d₁ d₂ d i₁ i₂ i : ℕ) :
    clebschGordanPrefactor d₁ d₂ d i₁ i₂ i =
      (d + 1) * triangleCoefficient d₁ d₂ d ^ 2 *
        ((i₁.factorial * (d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial *
          i.factorial * (d - i).factorial : ℕ) : ℝ) := by
  rw [clebschGordanPrefactor_def, sq_triangleCoefficient]
  push_cast
  ring

/-! ### The support of the coefficients -/

/-- On its support, the Clebsch–Gordan coefficient is given by Racah's formula
\[Edmonds, (3.6.11)\]. -/
theorem clebschGordan_of_isTriad {d₁ d₂ d i₁ i₂ i : ℕ} (h : IsTriad d₁ d₂ d) (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) (hi : i ≤ d) (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
        ∑ z ∈ range ((d₁ + d₂ - d) / 2 + 1), clebschGordanTerm d₁ d₂ d i₁ i₂ z :=
  ite_eq_left ⟨h, h₁, h₂, hi, hm⟩

/-- When a single index {lean}`z₀` contributes to Racah's sum, the Clebsch–Gordan coefficient is the
square root of {name}`clebschGordanPrefactor` times the summand {name}`clebschGordanTerm` at
{lean}`z₀`. -/
theorem clebschGordan_eq_sqrt_mul_clebschGordanTerm {d₁ d₂ d i₁ i₂ i : ℕ} (h : IsTriad d₁ d₂ d)
    (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (hi : i ≤ d) (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d)
    {z₀ : ℕ} (hz₀ : z₀ ≤ (d₁ + d₂ - d) / 2)
    (hz : ∀ z ≤ (d₁ + d₂ - d) / 2, z ≠ z₀ → clebschGordanTerm d₁ d₂ d i₁ i₂ z = 0) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) * clebschGordanTerm d₁ d₂ d i₁ i₂ z₀ := by
  rw [clebschGordan_of_isTriad h h₁ h₂ hi hm, sum_eq_single_of_mem z₀ (mem_range.2 (by omega))
    fun z hz' ↦ hz z (Nat.lt_succ_iff.1 (mem_range.1 hz'))]

/-- *Selection rule* \[Edmonds, p. 38\]: the coefficient vanishes for an inadmissible
triple. -/
theorem clebschGordan_eq_zero_of_not_isTriad {d₁ d₂ d : ℕ} (h : ¬IsTriad d₁ d₂ d)
    (i₁ i₂ i : ℕ) : clebschGordan d₁ d₂ d i₁ i₂ i = 0 :=
  ite_eq_right fun h' ↦ h h'.1

/-- *Selection rule* \[Edmonds, p. 38\]: the coefficient vanishes unless $`m = m_1 + m_2`. -/
theorem clebschGordan_eq_zero_of_ne {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : 2 * i + d₁ + d₂ ≠ 2 * i₁ + 2 * i₂ + d) : clebschGordan d₁ d₂ d i₁ i₂ i = 0 :=
  ite_eq_right fun h' ↦ h h'.2.2.2.2

/-- *Selection rule*, contrapositive form: a nonzero coefficient has $`m = m_1 + m_2`. -/
theorem weight_eq_of_clebschGordan_ne_zero {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : clebschGordan d₁ d₂ d i₁ i₂ i ≠ 0) : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d := by
  by_contra hne
  exact h (clebschGordan_eq_zero_of_ne hne)

/-- The coefficient vanishes when the first magnetic index is out of range. -/
theorem clebschGordan_eq_zero_of_lt_left {d₁ d₂ d i₁ : ℕ} (h : d₁ < i₁) (i₂ i : ℕ) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 :=
  ite_eq_right fun h' ↦ (h.not_ge h'.2.1).elim

/-- The coefficient vanishes when the second magnetic index is out of range. -/
theorem clebschGordan_eq_zero_of_lt_right {d₁ d₂ d i₂ : ℕ} (h : d₂ < i₂) (i₁ i : ℕ) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 :=
  ite_eq_right fun h' ↦ (h.not_ge h'.2.2.1).elim

/-- The coefficient vanishes when the coupled magnetic index is out of range. -/
theorem clebschGordan_eq_zero_of_lt {d₁ d₂ d i : ℕ} (h : d < i) (i₁ i₂ : ℕ) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 :=
  ite_eq_right fun h' ↦ (h.not_ge h'.2.2.2.1).elim

/-- The coefficient vanishes off its support: unless $`(j_1, j_2, j)` is an admissible triple, every
index is in range and $`m = m_1 + m_2`. -/
theorem clebschGordan_eq_zero_of_notMem_support {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : ¬(IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i ≤ d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d)) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 :=
  ite_eq_right h

end TauCeti.SU2
