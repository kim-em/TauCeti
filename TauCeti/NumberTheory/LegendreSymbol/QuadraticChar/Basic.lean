/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.JacobiSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over a finite field weighted by the quadratic character

Let $`F` be a finite field of odd characteristic with quadratic character $`\chi`. For $`a \ne 0`,
the value $`u = a t^2` has $`1 + \chi(a u)` preimages $`t`, by Mathlib's
{name}`quadraticChar_card_sqrts`. Hence a sum over $`t` of a function of $`a t^2` is a sum over $`u`
weighted by $`1 + \chi(a u)`. The quadratic character also sums to zero against any dilation or
translation, since it is nontrivial (Mathlib's {name}`quadraticChar_ne_one`): see
{name}`MulChar.sum_apply_mul_eq_zero_of_ne_one` and {name}`MulChar.sum_apply_add_eq_zero_of_ne_one`.
With $`q = \#F`, the quadratic Jacobi sum $`\sum_u \chi(u (c - u))` is $`\chi(-1) (q - 1)` at
$`c = 0` (through {name}`MulChar.sum_mul_apply_neg_eq_ite`) and $`-\chi(-1)` otherwise (through
{name}`MulChar.sum_mul_apply_sub_eq_mul_jacobiSum` and Mathlib's {name}`jacobiSum_nontrivial_inv`).

## Main results

* {forward}`TauCeti.sum_comp_mul_sq`: $`\sum_t g(a t^2) = \sum_u (1 + \chi(a u)) \cdot g(u)` for
  $`a \ne 0`.
* {forward}`TauCeti.sum_quadraticChar_sq`: $`\sum_u \chi(u)^2 = q - 1`.
* {forward}`TauCeti.sum_quadraticChar_mul_sub`: the quadratic Jacobi sum $`\sum_u \chi(u (c - u))`
  is $`\chi(-1) (q - 1)` at $`c = 0` and $`-\chi(-1)` otherwise.
* {forward}`TauCeti.sum_quadraticChar_add_mul_add`: the autocorrelation
  $`\sum_u \chi(u + b) \chi(u + c)` is $`q - 1` for $`b = c` and $`-1` otherwise.
* {forward}`TauCeti.sum_sq_quadraticChar_mul_quadraticChar_add`:
  $`\sum_u (\chi(u) \chi(u + c))^2 = q - 2` for $`c \ne 0`.
* {forward}`TauCeti.sum_quadraticChar_sub_sq`: $`\sum_t \chi(c - t^2) = -\chi(-1)` for $`c \ne 0`.
* {forward}`TauCeti.quadraticChar_sub_comm`: when $`-1` is a square, $`\chi(a - b) = \chi(b - a)`.
* {forward}`TauCeti.two_mul_ite_quadraticChar_eq_one`: the indicator of $`\chi(a) = 1` is
  $`(1 + \chi(a) - [a = 0]) / 2`.
* {forward}`TauCeti.FiniteField.isSquare_neg_one_iff_natCard`: $`-1` is a square in a finite field
  with $`q` elements exactly when $`q \not\equiv 3 \pmod 4`.
* {forward}`TauCeti.quadraticChar_ringHomComp_ne_one`: $`\chi` read in a nontrivial ring of
  characteristic other than $`2` is not the trivial character.
* {forward}`MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar`: the quadratic characters of a
  finite field with values in any commutative ring are the trivial character and $`\chi` read in
  that ring.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- *Grouping a sum by squares*: for $`a \ne 0` in a finite field of odd characteristic, the value
$`u = a t^2` has $`1 + \chi(a u)` preimages $`t`, so
$`\sum_t g(a t^2) = \sum_u (1 + \chi(a u)) \cdot g(u)`. -/
theorem sum_comp_mul_sq {M : Type*} [AddCommGroup M] (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (g : F → M) : ∑ t : F, g (a * t ^ 2) = ∑ u : F, (1 + quadraticChar F (a * u)) • g u := by
  -- Group by `s = t²`, which has `χ s + 1` square roots, then substitute `u = a s`.
  have hfib : ∑ t : F, g (a * t ^ 2) = ∑ s : F, (quadraticChar F s + 1) • g (a * s) := by
    rw [← sum_fiberwise univ (fun t : F ↦ t ^ 2) (fun t ↦ g (a * t ^ 2))]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2], sum_const,
      ← natCast_zsmul, ← quadraticChar_card_sqrts hF s, Set.toFinset_ofPred]
  rw [hfib]
  refine Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) _ _ fun s ↦ ?_
  rw [← mul_assoc, ← sq, map_mul, quadraticChar_sq_one' ha, one_mul, add_comm (1 : ℤ)]

/-- The square of the quadratic character sums to $`q - 1`. -/
theorem sum_quadraticChar_sq : ∑ x : F, quadraticChar F x ^ 2 = Fintype.card F - 1 := by
  -- `χ(x) ^ 2` is the trivial character, `1` away from `0`.
  have h := MulChar.sum_one_eq_card_units (R := F) (R' := ℤ)
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h
  rw [← h]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [MulChar.map_nonunit (1 : MulChar F ℤ) not_isUnit_zero]
  · rw [quadraticChar_sq_one hx, MulChar.one_apply (IsUnit.mk0 x hx)]

/-- *The quadratic Jacobi sum*: in a finite field of odd characteristic, $`\sum_u \chi(u (c - u))`
is $`\chi(-1) (q - 1)` for $`c = 0` and $`-\chi(-1)` otherwise. -/
theorem sum_quadraticChar_mul_sub (hF : ringChar F ≠ 2) (c : F) :
    ∑ u : F, quadraticChar F (u * (c - u)) =
      quadraticChar F (-1) * if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  have hη := quadraticChar_isQuadratic F
  simp_rw [map_mul]
  split_ifs with hc
  · subst hc
    simp_rw [zero_sub]
    rw [MulChar.sum_mul_apply_neg_eq_ite, ite_eq_left (by rw [← sq, hη.sq_eq_one]),
      Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · -- With `c` a unit, the sum is `(χ χ)(c) J(χ, χ) = J(χ, χ⁻¹)`.
    have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [hη.inv] at hJ
    have := MulChar.sum_mul_apply_sub_eq_mul_jacobiSum (quadraticChar F) (quadraticChar F)
      (Units.mk0 c hc)
    rw [Units.val_mk0] at this
    rw [this, ← sq, hη.sq_eq_one, MulChar.one_apply (IsUnit.mk0 c hc), one_mul, hJ, mul_neg_one]

/-- *The autocorrelation of the quadratic character*: in a finite field of odd characteristic,
$`\sum_u \chi(u + b) \chi(u + c)` is $`q - 1` for $`b = c` and $`-1` otherwise. -/
theorem sum_quadraticChar_add_mul_add (hF : ringChar F ≠ 2) (b c : F) :
    ∑ u : F, quadraticChar F (u + b) * quadraticChar F (u + c) =
      if b = c then (Fintype.card F : ℤ) - 1 else -1 := by
  -- Shift `t = u + b`: then `(u + b) (u + c) = -(t ((b - c) - t))`.
  have h := sum_quadraticChar_mul_sub hF (b - c)
  have hη : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    rw [← sq, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
  calc ∑ u : F, quadraticChar F (u + b) * quadraticChar F (u + c)
      = ∑ t : F, quadraticChar F (-1) * quadraticChar F (t * (b - c - t)) := by
        refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun u ↦ ?_
        simp only [Equiv.coe_addRight, ← map_mul]
        congr 1
        ring
    _ = _ := by
        rw [← mul_sum, h, ← mul_assoc, hη, one_mul]
        simp only [sub_eq_zero]

/-- *Counting the $`s \notin \{0, -c\}`*: $`\sum_s (\chi(s) \chi(s + c))^2 = q - 2` for $`c \ne 0`,
in every characteristic, since $`(\chi(s) \chi(s + c))^2` is $`0` at $`s = 0` and $`s = -c` and $`1`
elsewhere. -/
theorem sum_sq_quadraticChar_mul_quadraticChar_add {c : F} (hc : c ≠ 0) :
    ∑ s : F, (quadraticChar F s * quadraticChar F (s + c)) ^ 2 = Fintype.card F - 2 := by
  have h (s : F) : (quadraticChar F s * quadraticChar F (s + c)) ^ 2 =
      1 - (if s = 0 then 1 else 0) - (if s = -c then 1 else 0) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hc]
    rcases eq_or_ne s (-c) with rfl | hs'
    · simp [hc]
    rw [mul_pow, quadraticChar_sq_one hs,
      quadraticChar_sq_one (by rwa [ne_eq, add_eq_zero_iff_eq_neg])]
    simp [hs, hs']
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  simp only [ite_true]
  ring

/-- $`\sum_t \chi(c - t^2) = -\chi(-1)` for $`c \ne 0` in a finite field of odd characteristic. -/
theorem sum_quadraticChar_sub_sq (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ t : F, quadraticChar F (c - t ^ 2) = -quadraticChar F (-1) := by
  -- Group `t` by `u = t²`: the sum is `∑ᵤ (1 + χ(u)) χ(c - u)`, and `∑ᵤ χ(c - u) = 0`.
  have h := sum_comp_mul_sq hF one_ne_zero fun u ↦ quadraticChar F (c - u)
  have h0 : ∑ u : F, quadraticChar F (c - u) = 0 :=
    (Equiv.sum_comp (Equiv.subLeft c) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  simp only [one_mul, smul_eq_mul, add_mul, sum_add_distrib, h0, zero_add, ← map_mul] at h
  rw [h, sum_quadraticChar_mul_sub hF c]
  simp [hc]

/-- When $`-1` is a square, the quadratic character takes the same value at $`a - b` and $`b - a`.
-/
theorem quadraticChar_sub_comm (h : IsSquare (-1 : F)) (a b : F) :
    quadraticChar F (a - b) = quadraticChar F (b - a) := by
  rw [MulChar.apply_sub_eq_apply_neg_one_mul_apply_sub,
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr h, one_mul]

/-- The indicator of $`\chi(a) = 1` is $`(1 + \chi(a) - [a = 0]) / 2`, since $`\chi` takes the
values $`\pm1` away from $`0`. -/
theorem two_mul_ite_quadraticChar_eq_one (a : F) :
    2 * (if quadraticChar F a = 1 then 1 else 0 : ℤ) =
      1 + quadraticChar F a - if a = 0 then 1 else 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h, ha]

/-- In odd characteristic, the quadratic character read in a nontrivial ring {lean}`R` of
characteristic other than $`2` is not the trivial character. -/
theorem quadraticChar_ringHomComp_ne_one {R : Type*} [CommRing R] [Nontrivial R]
    (hF : ringChar F ≠ 2) (hR : ringChar R ≠ 2) :
    (quadraticChar F).ringHomComp (Int.castRingHom R) ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
  refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
  rw [MulChar.ringHomComp_apply, ha, map_neg, map_one]
  exact mt neg_one_eq_one_iff.mp hR

/-- In a finite field with $`q` elements, $`-1` is a square exactly when $`q \not\equiv 3 \pmod 4`.
This is Mathlib's {name}`FiniteField.isSquare_neg_one_iff` stated with {name}`Nat.card`. -/
theorem FiniteField.isSquare_neg_one_iff_natCard {K : Type*} [Field K] [Finite K] :
    IsSquare (-1 : K) ↔ Nat.card K % 4 ≠ 3 := by
  have := Fintype.ofFinite K
  rw [FiniteField.isSquare_neg_one_iff, Nat.card_eq_fintype_card]

/-- *The quadratic characters of a finite field*: a multiplicative character of a finite field
{lean}`F` with values in a commutative ring {lean}`R` takes values in {lean}`({0, 1, -1} : Set R)`
exactly when it is the trivial character or the quadratic character of {lean}`F` read in {lean}`R`.
When {lean}`F` has characteristic two, these two characters coincide. For {forward_lean}`F = ZMod p`
this classifies the quadratic Dirichlet characters of prime level $`p`. -/
theorem _root_.MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar {R : Type*} [CommRing R]
    (χ : MulChar F R) :
    χ.IsQuadratic ↔ χ = 1 ∨ χ = (quadraticChar F).ringHomComp (Int.castRingHom R) := by
  refine ⟨fun hχ ↦ ?_, ?_⟩
  · rcases eq_or_ne (ringChar F) 2 with hF | hF
    · -- In characteristic two every unit is a square, so `χ` is trivial.
      refine Or.inl (MulChar.ext fun u ↦ ?_)
      obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two hF (u : F)
      have hs' : IsUnit s := isUnit_of_mul_isUnit_left (by rw [← hs]; exact u.isUnit)
      rw [MulChar.one_apply_coe, hs, ← sq]
      exact MulChar.apply_sq_eq_one_of_sq_eq_one hχ.sq_eq_one hs'
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    -- `χ` is determined by its value `±1` at the generator `g`, and `η(g) = -1`.
    have hη : quadraticChar F g = -1 := by
      refine ((quadraticChar_isQuadratic F).apply_eq_one_or_eq_neg_one g.isUnit).resolve_left
        fun h ↦ quadraticChar_ne_one hF ?_
      rw [MulChar.eq_iff hg, h, MulChar.one_apply_coe]
    rcases hχ.apply_eq_one_or_eq_neg_one g.isUnit with h | h
    · exact Or.inl ((MulChar.eq_iff hg _ _).mpr (by rw [h, MulChar.one_apply_coe]))
    · refine Or.inr ((MulChar.eq_iff hg _ _).mpr ?_)
      rw [h, MulChar.ringHomComp_intCast_apply_of_apply_eq (R' := R) (quadraticChar F) hη,
        Int.cast_neg, Int.cast_one]
  · rintro (rfl | rfl)
    · exact MulChar.isQuadratic_one
    · exact (quadraticChar_isQuadratic F).comp _

end TauCeti
