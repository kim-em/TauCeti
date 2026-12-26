/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SymmetricPower
import TauCeti.Algebra.Field.Basic
import TauCeti.Topology.Circle.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl character formula for $`\operatorname{SU}(2)`

{module}`TauCeti.RepresentationTheory.SU2.SymmetricPower` computes the character of the symmetric
power $`\operatorname{Sym}^d(\mathbb{C}^2)` of the standard representation of
$`\operatorname{SU}(2)` on the maximal torus as the weight string

$`\chi_d(\operatorname{diag}(z, z^{-1})) = z^{-d} + z^{2-d} + \cdots + z^d`.

This file sums that string.  Multiplying it by the *Weyl denominator* $`z - z^{-1}` telescopes, so

$`(z - z^{-1}) \cdot \chi_d(\operatorname{diag}(z, z^{-1})) = z^{d+1} - z^{-(d+1)}`

with no hypothesis on $`z`, and away from the two points $`z = \pm1` where the denominator vanishes
this is the *Weyl character formula*

$`\chi_d(\operatorname{diag}(z, z^{-1})) = (z^{d+1} - z^{-(d+1)}) / (z - z^{-1})`.

At the two excluded points the character is $`(d + 1) \cdot z^d`, so the value there is the
dimension up to sign, and the description of the character on the torus is complete.

In the angle parametrisation $`z = e^{i\theta}` of the torus the numerator and the denominator are
$`2i\cdot\sin ((d+1)\theta)` and $`2i\cdot\sin \theta`, so the telescoping identity reads
$`\sin \theta \cdot \chi_d = \sin ((d+1)\theta)` -- again with no hypothesis, both sides vanishing
at the multiples of $`\pi` -- and the character formula becomes the classical

$`\chi_d (\operatorname{diag} (e^{i\theta}, e^{-i\theta})) = \sin ((d+1)\theta) / \sin \theta`.

At a multiple of $`\pi` the character is $`(d + 1) \cos^d \theta`, the two excluded points
$`z = \pm1` read in the angle coordinate, so the description in that coordinate is complete as well.

These formulas compute the character of $`\operatorname{Sym}^d(\mathbb{C}^2)` everywhere, no
declaration here being needed for that: a character is conjugation invariant
({name}`Representation.char_conj`), and
{name (scope := "TauCeti.RepresentationTheory.SU2.ConjugacyClasses")}`TauCeti.SU2.exists_mem_Icc_eq_torusExp_of_conjInvariant`
({module -checked}`TauCeti.RepresentationTheory.SU2.ConjugacyClasses`, not imported here) carries a
conjugation-invariant function to the angle in the Weyl chamber $`[0, \pi]` of the torus element
that the given element is conjugate to, where the closed forms below apply.

## Main results

* {forward}`TauCeti.SU2.sub_inv_mul_character_symPower_torusHom`: the telescoped identity
  $`(z - z^{-1}) \cdot \chi_d = z^{d+1} - z^{-(d+1)}`, valid for every $`z`.
* {forward}`TauCeti.SU2.character_symPower_torusHom_eq_div`: the *Weyl character formula* on the
  torus, away from $`z = \pm1`.
* {forward}`TauCeti.SU2.character_symPower_torusHom_of_sq_eq_one`: the character at the two points
  $`z = \pm1`, where the Weyl denominator vanishes.
* {forward}`TauCeti.SU2.sin_mul_character_symPower_torusExp`,
  {forward}`TauCeti.SU2.character_symPower_torusExp_eq_sin_div_sin` and
  {forward}`TauCeti.SU2.character_symPower_torusExp_of_sin_eq_zero`: the same three statements in
  the angle parametrisation, $`\sin \theta \cdot \chi_d = \sin ((d+1)\theta)`,
  $`\chi_d = \sin ((d+1)\theta) / \sin \theta` and, at the multiples of $`\pi`,
  $`\chi_d = (d + 1) \cos^d \theta`.
* {forward}`TauCeti.SU2.conj_character_symPower_torusExp`: the character is *real* on the torus,
  both closed forms exhibiting it as the coercion of a real number.
* {forward}`TauCeti.SU2.character_symPower_torusExp_eq_div`: the alternating-sum form
  $`\chi_d = (e^{i(d+1)\theta} - e^{-i(d+1)\theta}) / (e^{i\theta} - e^{-i\theta})`.

## References

* D. Bump, _Lie Groups_, 2nd ed., Springer GTM 225 (2013), Chapter 18.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter II, §5.
-/

public section

open Finset

namespace TauCeti

namespace SU2

variable (d : ℕ)

/-- *The Weyl numerator identity.* Multiplying the weight string of
$`\operatorname{Sym}^d(\mathbb{C}^2)` by the Weyl denominator $`z - z^{-1}` telescopes to
$`z^{d+1} - z^{-(d+1)}`.

No hypothesis is needed on {lean}`z`: at the two points $`z = \pm1` where the denominator vanishes
both sides are $`0`. -/
theorem sub_inv_mul_character_symPower_torusHom (z : Circle) :
    ((z : ℂ) - (z : ℂ)⁻¹) * (symPower d).character (torusHom z)
      = (z : ℂ) ^ (d + 1) - ((z : ℂ)⁻¹) ^ (d + 1) := by
  have hz : (z : ℂ) ≠ 0 := z.coe_ne_zero
  rw [character_symPower_torusHom_zpow, mul_sum]
  have key : ∀ i ∈ range (d + 1),
      ((z : ℂ) - (z : ℂ)⁻¹) * (z : ℂ) ^ (2 * (i : ℤ) - d)
        = (z : ℂ) ^ (2 * ((i + 1 : ℕ) : ℤ) - d - 1) - (z : ℂ) ^ (2 * (i : ℤ) - d - 1) := by
    intro i _
    have hsplit : (z : ℂ) - (z : ℂ)⁻¹ = (z : ℂ) ^ (1 : ℤ) - (z : ℂ) ^ (-1 : ℤ) := by
      simp
    rw [hsplit, sub_mul, ← zpow_add₀ hz, ← zpow_add₀ hz]
    congr 2 <;> push_cast <;> ring
  rw [sum_congr rfl key, sum_range_sub (fun j : ℕ => (z : ℂ) ^ (2 * (j : ℤ) - d - 1)) (d + 1),
    inv_pow, ← zpow_natCast (z : ℂ) (d + 1)]
  have hbot : (0 : ℤ) - (d : ℤ) - 1 = -((d : ℤ) + 1) := by ring
  have htop : 2 * ((d : ℤ) + 1) - (d : ℤ) - 1 = (d : ℤ) + 1 := by ring
  push_cast
  rw [hbot, zpow_neg, htop]

/-- *The Weyl character formula for $`\operatorname{SU}(2)`.* Away from the two points $`z = \pm1`
of the maximal torus, where the Weyl denominator vanishes, the character of
$`\operatorname{Sym}^d(\mathbb{C}^2)` at $`\operatorname{diag}(z, z^{-1})` is the quotient of the
Weyl numerator by the Weyl denominator. -/
theorem character_symPower_torusHom_eq_div {z : Circle} (hz : (z : ℂ) ^ 2 ≠ 1) :
    (symPower d).character (torusHom z)
      = ((z : ℂ) ^ (d + 1) - ((z : ℂ)⁻¹) ^ (d + 1)) / ((z : ℂ) - (z : ℂ)⁻¹) :=
  eq_div_of_mul_eq ((sub_inv_eq_zero_iff z.coe_ne_zero).not.mpr hz)
    (by rw [mul_comm]; exact sub_inv_mul_character_symPower_torusHom d z)

/-- *The character at the two points where the Weyl denominator vanishes.* At $`z = \pm1` every one
of the $`d + 1` weights contributes $`z^d`, so the character is $`(d + 1) \cdot z^d`; in particular
it is $`d + 1` at the identity and $`(-1)^d \cdot (d + 1)` at the central element $`-1`. -/
theorem character_symPower_torusHom_of_sq_eq_one {z : Circle} (hz : (z : ℂ) ^ 2 = 1) :
    (symPower d).character (torusHom z) = ((d : ℂ) + 1) * (z : ℂ) ^ d := by
  have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
  have hpow : ((z : ℂ) ^ d) * ((z : ℂ) ^ d) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, hz, one_pow]
  rw [character_symPower_torusHom_zpow]
  have hterm : ∀ i ∈ range (d + 1), (z : ℂ) ^ (2 * (i : ℤ) - d) = (z : ℂ) ^ d := by
    intro i _
    have hsq : (z : ℂ) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, ← pow_two]
      exact hz
    have h2 : (z : ℂ) ^ (2 * (i : ℤ)) = 1 := by
      rw [zpow_mul, hsq, one_zpow]
    rw [zpow_sub₀ hz0, h2, zpow_natCast, one_div, eq_comm]
    exact eq_inv_of_mul_eq_one_left hpow
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The Weyl numerator and denominator in the angle parametrisation: for a real {lean}`t`,
$`e^{it} - e^{-it} = 2i\cdot\sin t`. This is the antipodal case $`\beta = -\alpha` of the polar
chord identity {name}`TauCeti.exp_mul_I_sub_exp_mul_I`, in the shape the rewrites below need. -/
private theorem exp_sub_exp_neg_mul_I (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-((t : ℂ) * Complex.I))
      = 2 * Complex.I * (Real.sin t : ℂ) := by
  have h := exp_mul_I_sub_exp_mul_I t (-t)
  simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, add_self_div_two, add_neg_cancel,
    zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h]
  ring

/-- *The Weyl numerator identity in the angle parametrisation:* writing the torus element as
$`\operatorname{diag} (e^{i\theta}, e^{-i\theta})`, the identity of
{name}`TauCeti.SU2.sub_inv_mul_character_symPower_torusHom` reads
$`\sin \theta \cdot \chi_d (\theta) = \sin ((d+1)\theta)`.

As there, no hypothesis is needed on {lean}`θ`: at a multiple of $`\pi` both sides vanish. -/
theorem sin_mul_character_symPower_torusExp (θ : ℝ) :
    (Real.sin θ : ℂ) * (symPower d).character (torusExp θ)
      = (Real.sin (((d : ℝ) + 1) * θ) : ℂ) := by
  have hI : (2 : ℂ) * Complex.I ≠ 0 := by
    simp [Complex.I_ne_zero]
  refine mul_left_cancel₀ hI ?_
  have hz : ((Circle.exp θ : Circle) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) :=
    Circle.coe_exp θ
  have hden : ((Circle.exp θ : Circle) : ℂ) - ((Circle.exp θ : Circle) : ℂ)⁻¹
      = 2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [hz, ← Complex.exp_neg, exp_sub_exp_neg_mul_I]
  have h₁ : ((d : ℂ) + 1) * ((θ : ℂ) * Complex.I)
      = ((((d : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h₂ : ((d : ℂ) + 1) * -((θ : ℂ) * Complex.I)
      = -(((((d : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hnum : ((Circle.exp θ : Circle) : ℂ) ^ (d + 1)
      - (((Circle.exp θ : Circle) : ℂ)⁻¹) ^ (d + 1)
      = 2 * Complex.I * (Real.sin (((d : ℝ) + 1) * θ) : ℂ) := by
    rw [hz, ← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, Nat.cast_add,
      Nat.cast_one, h₁, h₂, exp_sub_exp_neg_mul_I]
  rw [torusExp_def, ← mul_assoc, ← hden, sub_inv_mul_character_symPower_torusHom d (Circle.exp θ)]
  exact hnum

/-- *The Weyl character formula in the angle parametrisation.* Off the multiples of $`\pi`, where
the Weyl denominator $`2i\cdot\sin \theta` vanishes, the character of
$`\operatorname{Sym}^d(\mathbb{C}^2)` at $`\operatorname{diag} (e^{i\theta}, e^{-i\theta})` is
$`\sin ((d+1)\theta) / \sin \theta`. In particular it is real. -/
theorem character_symPower_torusExp_eq_sin_div_sin {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (symPower d).character (torusExp θ)
      = ((Real.sin (((d : ℝ) + 1) * θ) / Real.sin θ : ℝ) : ℂ) := by
  have hθ' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  rw [Complex.ofReal_div, eq_div_iff hθ', mul_comm]
  exact sin_mul_character_symPower_torusExp d θ

/-- *The character at the multiples of $`\pi`, where the Weyl denominator vanishes*, in the angle
parametrisation: there $`e^{i\theta} = \cos \theta = \pm 1`, and the character of
$`\operatorname{Sym}^d(\mathbb{C}^2)` is $`(d + 1) \cos^d \theta`. This is
{name}`TauCeti.SU2.character_symPower_torusHom_of_sq_eq_one` read in the angle coordinate, and with
{name}`TauCeti.SU2.character_symPower_torusExp_eq_sin_div_sin` it evaluates the character at every
angle. -/
theorem character_symPower_torusExp_of_sin_eq_zero {θ : ℝ} (hθ : Real.sin θ = 0) :
    (symPower d).character (torusExp θ) = ((d : ℂ) + 1) * (Real.cos θ : ℂ) ^ d := by
  have hz : ((Circle.exp θ : Circle) : ℂ) = (Real.cos θ : ℂ) := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hθ]
    simp
  have hcos : Real.cos θ ^ 2 = 1 := by
    have hpyth := Real.sin_sq_add_cos_sq θ
    rw [hθ] at hpyth
    simpa using hpyth
  have hsq : ((Circle.exp θ : Circle) : ℂ) ^ 2 = 1 := by
    rw [hz, ← Complex.ofReal_pow, hcos, Complex.ofReal_one]
  rw [torusExp_def, character_symPower_torusHom_of_sq_eq_one d hsq, hz]

/-- *The character of $`\operatorname{Sym}^d(\mathbb{C}^2)` is real on the maximal torus*: it is a
sum of a weight string $`z^{-d} + \cdots + z^d` closed under inversion, and both closed forms above
exhibit it as the coercion of a real number, so complex conjugation leaves it fixed. -/
@[simp]
theorem conj_character_symPower_torusExp (θ : ℝ) :
    (starRingEnd ℂ) ((symPower d).character (torusExp θ))
      = (symPower d).character (torusExp θ) := by
  rcases eq_or_ne (Real.sin θ) 0 with hθ | hθ
  · rw [character_symPower_torusExp_of_sin_eq_zero d hθ]
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, Complex.conj_ofReal]
  · rw [character_symPower_torusExp_eq_sin_div_sin d hθ, Complex.conj_ofReal]

/-- *The alternating-sum form of the Weyl character formula.* Off the multiples of $`\pi` the
character of $`\operatorname{Sym}^d(\mathbb{C}^2)` on the torus is the quotient of the alternating
sums $`e^{i(d+1)\theta} - e^{-i(d+1)\theta}` and $`e^{i\theta} - e^{-i\theta}`. -/
theorem character_symPower_torusExp_eq_div {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (symPower d).character (torusExp θ)
      = (Complex.exp ((((d : ℝ) + 1) * θ : ℝ) * Complex.I)
            - Complex.exp (-((((d : ℝ) + 1) * θ : ℝ) * Complex.I)))
          / (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
  have hθ' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hI : (2 : ℂ) * Complex.I ≠ 0 := by
    simp [Complex.I_ne_zero]
  rw [exp_sub_exp_neg_mul_I, exp_sub_exp_neg_mul_I,
    character_symPower_torusExp_eq_sin_div_sin d hθ, Complex.ofReal_div,
    div_eq_div_iff hθ' (mul_ne_zero hI hθ')]
  ring

end SU2

end TauCeti
