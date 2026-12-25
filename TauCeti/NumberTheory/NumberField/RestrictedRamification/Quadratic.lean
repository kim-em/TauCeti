/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Square roots of squarefree integers outside $`\mathbb{Q}_S`

Let $`S` be a set of finite places of $`\mathbb{Q}` and $`\Omega` any field extension of
$`\mathbb{Q}`. If $`x^2 = a` with $`a` a squarefree integer and a prime $`p \mid a` lies below no
place of $`S`, then $`x` does not lie in the maximal extension $`\mathbb{Q}_S` unramified outside
$`S`: the field $`\mathbb{Q}(x)` has discriminant $`\operatorname{fundamentalDiscriminant}(a)`
({name}`TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant`), a multiple of
$`a`, so $`p` ramifies in it ({name}`NumberField.not_dvd_discr_iff_isUnramifiedIn`).

## Main results

* {forward}`TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_sq_eq_of_dvd`: a prime
  dividing a squarefree radicand, below no place of $`S`, keeps the square root out of
  $`\mathbb{Q}_S`.
-/

public section

open IntermediateField IsDedekindDomain

open scoped NumberField

namespace TauCeti.RestrictedRamification

open TauCeti.Multiquadratic

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- *A prime dividing a squarefree radicand keeps the root out of $`\mathbb{Q}_S`.* If $`x^2 = a`
with {lean}`a` a squarefree integer, and a prime $`p \mid a` lies below no place of {lean}`S`, then
$`x \notin \mathbb{Q}_S`: {lean}`p` divides the discriminant {lean}`fundamentalDiscriminant a` of
$`\mathbb{Q}(x)`, so it ramifies there. -/
theorem notMem_maxUnramifiedOutside_of_sq_eq_of_dvd {S : Set (HeightOneSpectrum (𝓞 ℚ))} {a : ℤ}
    (hsf : Squarefree a) (hx : x ^ 2 = a) {p : ℕ} (hp : p.Prime) (hpa : (p : ℤ) ∣ a)
    (hS : ∀ v ∈ S, (p : 𝓞 ℚ) ∉ v.asIdeal) :
    x ∉ maxUnramifiedOutside ℚ Ω S := by
  -- The `ℚ`-algebra structure on `Ω` is unique; use the canonical one of a characteristic-zero
  -- field, in which the discriminant of `ℚ(x)` is computed below.
  have := algebraRat.charZero Ω
  obtain rfl : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hp' := Nat.prime_iff_prime_int.1 hp
  refine notMem_maxUnramifiedOutside_of_not_isUnramifiedIn hp hS ?_
  have hx' : x ^ 2 = algebraMap ℤ Ω a := by rw [hx, eq_intCast]
  -- `a ≠ 1` as `p ∣ a`, so `a` is not a rational square and `ℚ(x)` has discriminant
  -- `fundamentalDiscriminant a`.
  have hd := discr_adjoin_singleton_eq_fundamentalDiscriminant hsf hx'
    (hsf.isSquare_intCast_rat_iff_eq_one.not.mpr (by rintro rfl; exact hp'.not_dvd_one hpa))
  extract_lets hint at hd
  have hfin := adjoin.finiteDimensional hint
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := hfin }
  -- `p ∣ a ∣ fundamentalDiscriminant a`, so `p` ramifies over `ℤ`.
  obtain ⟨c, -, hc⟩ := exists_sq_mul_eq_fundamentalDiscriminant a
  rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn ℚ⟮x⟯ (𝓞 ℚ⟮x⟯) hp', not_not, hd, ← hc]
  exact hpa.mul_left _

end TauCeti.RestrictedRamification
