/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Divisibility.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility and non-divisibility along iterates of endomorphisms

General divisibility and non-divisibility laws for iterates $`\varphi^n` of a multiplicative
endomorphism or automorphism $`\varphi : R \to R`. These abstract the orbit-separation arguments
used for Frobenius translates $`\varphi^a E` in Witt rings and period rings.

## Main results

* {forward}`TauCeti.dvd_iterate_of_dvd_apply`: if $`x \mid \varphi x`, then $`x \mid \varphi^a x`
  for all $`a`.
* {forward}`TauCeti.iterate_dvd_iterate_of_lt`: if $`E \mid \varphi^{c+1} \tau` for all $`c`, then
  $`\varphi^a E \mid \varphi^b \tau` whenever $`a < b`.
* {forward}`TauCeti.iterate_dvd_iterate_iff`: iterates of a multiplicative automorphism preserve and
  reflect divisibility.
* {forward}`TauCeti.prime_iterate_iff`: iterates of a multiplicative automorphism preserve and
  reflect primality.
* {forward}`TauCeti.not_iterate_dvd_of_dvd_iterate`: if $`E \nmid x` and $`x \mid \varphi^a x`, then
  $`\varphi^a E \nmid x`.
* {forward}`TauCeti.not_iterate_dvd_iterate_of_ne`: if $`E` is prime, $`E \nmid \tau`, and
  $`E \mid \varphi^{c+1} \tau` for all $`c`, then $`\varphi^a E \nmid \varphi^b E` whenever
  $`a \ne b`.

## References

* Generalized from the source's lemma that the Frobenius twist of $`E` divides the iterates of
  $`\tau` (frobE_dvd_phi_pow_tau in New.Lift.KummerChart) and the source's lemma that distinct
  Frobenius twists of $`E` do not divide each other in
  [src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean)
  of grh-lean (https://github.com/lsernau/grh-lean at commit
  cf8d57980d503952316f62ee86a46790e7d60e8c, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

/-- If {lean}`x ∣ φ x` for a multiplicative endomorphism {lean}`φ`, then $`x \mid \varphi^a x` for
every $`a : \mathbb{N}`. -/
theorem dvd_iterate_of_dvd_apply {R F : Type*} [Monoid R] [FunLike F R R] [MulHomClass F R R]
    (φ : F) {x : R} (hx : x ∣ φ x) (a : ℕ) : x ∣ (φ^[a]) x := by
  induction a with
  | zero => exact dvd_rfl
  | succ a ih => rw [Function.iterate_succ_apply']; exact hx.trans (map_dvd φ ih)

/-- If {lean}`E` divides {forward_lean}`φ^[c + 1] τ` for all $`c : \mathbb{N}`, then
$`\varphi^a E \mid \varphi^b \tau` whenever $`a < b`. -/
theorem iterate_dvd_iterate_of_lt {R F : Type*} [Semigroup R] [FunLike F R R]
    [MulHomClass F R R] (φ : F) {E τ : R} (h : ∀ c : ℕ, E ∣ (φ^[c + 1]) τ)
    {a b : ℕ} (hab : a < b) : (φ^[a]) E ∣ (φ^[b]) τ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  rw [Nat.add_assoc, Function.iterate_add_apply]
  induction a with
  | zero => exact h c
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact map_dvd φ ih

/-- Iterates of a multiplicative automorphism preserve and reflect divisibility. -/
@[simp]
theorem iterate_dvd_iterate_iff {R F : Type*} [Semigroup R] [EquivLike F R R]
    [MulEquivClass F R R] (φ : F) (n : ℕ) {x y : R} : (φ^[n]) x ∣ (φ^[n]) y ↔ x ∣ y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_dvd_iff φ, ih]

/-- Iterates of a multiplicative automorphism preserve and reflect primality. -/
theorem prime_iterate_iff {R F : Type*} [CommMonoidWithZero R] [EquivLike F R R]
    [MulEquivClass F R R] (φ : F) (n : ℕ) {x : R} : Prime ((φ^[n]) x) ↔ Prime x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', MulEquiv.prime_iff φ, ih]

/-- If {lean}`φ` is a multiplicative automorphism, $`E \nmid x`, and $`x \mid \varphi^a x`, then
$`\varphi^a E \nmid x`. -/
theorem not_iterate_dvd_of_dvd_iterate {R F : Type*} [Semigroup R] [EquivLike F R R]
    [MulEquivClass F R R] (φ : F) {E x : R} (hEx : ¬E ∣ x) {a : ℕ} (hx : x ∣ (φ^[a]) x) :
    ¬(φ^[a]) E ∣ x :=
  fun hdvd ↦ hEx ((iterate_dvd_iterate_iff φ a).mp (hdvd.trans hx))

/-- If {lean}`φ` is a multiplicative automorphism, {lean}`E` is prime, $`E \nmid \tau`, and
$`E \mid \varphi^{c+1} \tau` for all $`c : \mathbb{N}`, then $`\varphi^a E \nmid \varphi^b E`
whenever $`a \ne b`. -/
theorem not_iterate_dvd_iterate_of_ne {R F : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    [EquivLike F R R] [MulEquivClass F R R] (φ : F) {E τ : R} (hE : Prime E) (hτ : ¬E ∣ τ)
    (h : ∀ c : ℕ, E ∣ (φ^[c + 1]) τ) {a b : ℕ} (hab : a ≠ b) : ¬(φ^[a]) E ∣ (φ^[b]) E := by
  intro hdvd
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact hτ ((iterate_dvd_iterate_iff φ b).mp
      ((((prime_iterate_iff φ a).mpr hE).associated_of_dvd
        ((prime_iterate_iff φ b).mpr hE) hdvd).dvd'.trans
      (iterate_dvd_iterate_of_lt φ h hlt)))
  · exact hτ ((iterate_dvd_iterate_iff φ a).mp (hdvd.trans (iterate_dvd_iterate_of_lt φ h hgt)))

end TauCeti
