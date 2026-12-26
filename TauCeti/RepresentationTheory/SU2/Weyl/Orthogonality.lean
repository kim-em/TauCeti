/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
public import TauCeti.RepresentationTheory.SU2.Weyl.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormality of the $`\operatorname{SU}(2)` characters over the Weyl chamber

{module}`TauCeti.RepresentationTheory.SU2.Weyl.Character` computes the character of the symmetric
power $`\operatorname{Sym}^d(\mathbb{C}^2)` on the maximal torus in the angle parametrisation:
$`\sin\theta \cdot \chi_d(\operatorname{diag}(e^{i\theta}, e^{-i\theta})) = \sin((d+1)\theta)`, with
no hypothesis on $`\theta`.

This file integrates the resulting products against the $`\operatorname{SU}(2)` *Weyl density*.
Writing a class function on $`\operatorname{SU}(2)` as a function of the angle $`\theta` on the Weyl
chamber $`[0, \pi]`, the Weyl integration formula transports the Haar probability measure to the
density $`(2\pi)^{-1} \cdot 4 \sin^2\theta \, d\theta`, whose Weyl factor
$`4 \sin^2\theta = |e^{i\theta} - e^{-i\theta}|^2` is the squared modulus of the Weyl denominator.
Against that density the characters of the symmetric powers are *orthonormal*:

$`(2\pi)^{-1} \int_0^\pi \chi_m \cdot \operatorname{conj}(\chi_n) \cdot 4 \sin^2\theta \, d\theta = \delta_{mn}`.

The computation is short once the Weyl numerator identity is in hand: the two factors of
$`\sin \theta` in the density are absorbed by the two characters, turning the integrand into
$`4 \sin ((m+1) \theta) \sin ((n+1) \theta)`, and the identity becomes the orthogonality of the sine
system on $`[0, \pi]` ({name}`TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ`). No case
distinction at the zeros of $`\sin` is needed, because the numerator identity holds there too.

Two things are deliberately _not_ proved here. First, the Weyl integration formula itself -- that
integrating a class function over $`\operatorname{SU}(2)` against Haar equals the right-hand side
above -- is a measure-theoretic statement about $`\operatorname{SU}(2)`; it is
{name (scope := "TauCeti.RepresentationTheory.SU2.Weyl.Integration")}`TauCeti.SU2.weyl_integration_formula`
in {module -checked}`TauCeti.RepresentationTheory.SU2.Weyl.Integration`, which combines it with the
results below into the orthonormality of the characters against Haar measure. Second, that the
$`\operatorname{Sym}^d(\mathbb{C}^2)` exhaust the irreducible representations of
$`\operatorname{SU}(2)`: that is the separate highest-weight classification, and character
orthonormality is validation for it, not a substitute.

## Main results

* {forward}`TauCeti.SU2.character_symPower_mul_conj_mul_four_mul_sin_sq`: the pointwise absorption
  $`\chi_m \cdot \operatorname{conj}(\chi_n) \cdot 4 \sin^2\theta = 4 \cdot (\sin((m+1)(\theta)) \cdot \sin((n+1)(\theta)))`,
  valid at every angle.
* {forward}`TauCeti.SU2.character_symPower_orthonormal_torusExp`: *the orthonormality relation*
  $`(2\pi)^{-1} \int_0^\pi \chi_m \cdot \operatorname{conj}(\chi_n) \cdot 4 \sin^2\theta \, d\theta = \delta_{mn}`.
* {forward}`TauCeti.SU2.weyl_integration_formula_normalized`: the total mass of the Weyl density is
  $`1`, the normalization test $`(2\pi)^{-1} \int_0^\pi 4 \sin^2\theta \, d\theta = 1`. This is the
  degree $`m = n = 0` case of the orthonormality relation, and is derived from it.

The realness of the character on the torus, which makes the conjugation in the integrand
harmless, is {name}`TauCeti.SU2.conj_character_symPower_torusExp`, proved with the closed forms in
{module}`TauCeti.RepresentationTheory.SU2.Weyl.Character`.

## References

Character orthonormality through the Weyl integration formula reduces to
$`(2/\pi) \int_0^\pi \sin((m+1)\theta) \sin((n+1)\theta) \, d\theta = \delta_{mn}`.

* D. Bump, _Lie Groups_, 2nd ed., Springer GTM 225 (2013), Chapters 17-18.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter II, §5 and Chapter IV, §1.
-/

public section

namespace TauCeti

namespace SU2

/-- *The Weyl factor absorbs the two characters.* The factor
$`4 \sin^2\theta = |e^{i\theta} - e^{-i\theta}|^2` of the Weyl density supplies one $`\sin \theta`
to each character, and each is turned into a Weyl numerator by
{name}`TauCeti.SU2.sin_mul_character_symPower_torusExp`:

$`\chi_m(\operatorname{diag}(e^{i\theta}, e^{-i\theta})) \cdot \operatorname{conj}(\chi_n(\operatorname{diag}(e^{i\theta}, e^{-i\theta}))) \cdot 4 \sin^2\theta = 4 \cdot (\sin((m+1)\theta) \cdot \sin((n+1)\theta))`.

No hypothesis on {lean}`θ` is needed, in particular none at the zeros of $`\sin`, because the
numerator identity itself needs none. -/
theorem character_symPower_mul_conj_mul_four_mul_sin_sq (m n : ℕ) (θ : ℝ) :
    (symPower m).character (torusExp θ)
        * (starRingEnd ℂ) ((symPower n).character (torusExp θ))
        * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)
      = ((4 * (Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)) : ℝ) : ℂ) := by
  rw [conj_character_symPower_torusExp]
  have habsorb : (symPower m).character (torusExp θ) * (symPower n).character (torusExp θ)
      * (4 * (Real.sin θ : ℂ) ^ 2)
      = 4 * ((Real.sin θ : ℂ) * (symPower m).character (torusExp θ))
          * ((Real.sin θ : ℂ) * (symPower n).character (torusExp θ)) := by
    ring
  rw [show ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 4 * (Real.sin θ : ℂ) ^ 2 by push_cast; ring, habsorb,
    sin_mul_character_symPower_torusExp, sin_mul_character_symPower_torusExp]
  push_cast
  ring

/-- *Orthonormality of the $`\operatorname{SU}(2)` characters over the Weyl chamber.* Against the
Weyl density $`(2\pi)^{-1} \cdot 4 \sin^2\theta \, d\theta` on $`[0, \pi]`, the characters of the
symmetric powers $`\operatorname{Sym}^d(\mathbb{C}^2)` of the standard representation are
orthonormal:

$`(2\pi)^{-1} \int_0^\pi \chi_m \cdot \operatorname{conj}(\chi_n) \cdot 4 \sin^2\theta \, d\theta = \delta_{mn}`.

The name records that this is orthonormality of the characters _restricted to the torus_, against
the transported density, not against Haar measure on $`\operatorname{SU}(2)`. Composing it with the
Weyl integration formula
{name (scope := "TauCeti.RepresentationTheory.SU2.Weyl.Integration")}`TauCeti.SU2.weyl_integration_formula`
-- which reduces the Haar integral of a class function on $`\operatorname{SU}(2)` to exactly this
right-hand side -- gives the character orthonormality
$`\int \chi_m \cdot \operatorname{conj}(\chi_n) \, d\mu = \delta_{mn}`
({name (scope := "TauCeti.RepresentationTheory.SU2.Weyl.Integration")}`TauCeti.SU2.integral_character_symPower_mul_conj`),
in the shape of the abstract
{name (scope := "TauCeti.RepresentationTheory.Compact.Character.Basic")}`ContRepresentation.character_orthonormal_self`
and
{name (scope := "TauCeti.RepresentationTheory.Compact.Character.Basic")}`ContRepresentation.character_orthonormal_distinct`
({module -checked}`TauCeti.RepresentationTheory.Compact.Character.Basic`), whose name shape this
deliberately does _not_ reuse. -/
theorem character_symPower_orthonormal_torusExp (m n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
        (symPower m).character (torusExp θ)
          * (starRingEnd ℂ) ((symPower n).character (torusExp θ))
          * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)
      = if m = n then 1 else 0 := by
  -- The Weyl factor absorbs the characters, leaving a product of two Weyl numerators.
  simp only [character_symPower_mul_conj_mul_four_mul_sin_sq]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  -- The Weyl normalization `(2π)⁻¹` and the factor `4` combine into the `2/π` of the sine system.
  have hnorm : ∀ I : ℝ, 1 / (2 * Real.pi) * (4 * I) = 2 / Real.pi * I := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    intro I
    field_simp
    ring
  have hreal : 1 / (2 * Real.pi) * (4 * ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
      = if m = n then (1 : ℝ) else 0 := by
    rw [hnorm, two_div_pi_mul_integral_sin_succ_mul_sin_succ]
  rw [show (if m = n then (1 : ℂ) else 0) = ((if m = n then (1 : ℝ) else 0 : ℝ) : ℂ) by
    split <;> simp, ← hreal]
  push_cast
  ring

/-- *The Weyl density has total mass $`1`.* This is the $`f = 1` normalization test for the Weyl
integration formula of $`\operatorname{SU}(2)`: the transported torus density
$`(2\pi)^{-1} \cdot 4 \sin^2\theta` on the Weyl chamber $`[0, \pi]` integrates to $`1`, as it must
if it is to represent the Haar _probability_ measure.

It is the degree $`m = n = 0` case of {name}`TauCeti.SU2.character_symPower_orthonormal_torusExp`,
since $`\operatorname{Sym}^0(\mathbb{C}^2)` is the trivial representation and its character is $`1`,
and is proved that way. -/
theorem weyl_integration_formula_normalized :
    (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
  have h := character_symPower_orthonormal_torusExp 0 0
  rw [ite_eq_left rfl] at h
  -- `Sym⁰(ℂ²)` has character `1`, so its integrand is the Weyl factor itself.
  have hint : ∫ θ in (0 : ℝ)..Real.pi, ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)
      = ∫ θ in (0 : ℝ)..Real.pi, (symPower 0).character (torusExp θ)
          * (starRingEnd ℂ) ((symPower 0).character (torusExp θ))
          * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [character_symPower_mul_conj_mul_four_mul_sin_sq]
      norm_num [pow_two]
  rw [hint, h]

end SU2

end TauCeti
