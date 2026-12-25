/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Discriminant
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The prime-splitting law for a quadratic field

For a quadratic number field $`K = \mathbb{Q}(\sqrt{d})` — given as $`K` generated over
$`\mathbb{Q}` by an algebraic integer $`\theta` whose minimal polynomial over $`\mathbb{Z}` is
$`X^2 - d` — and an odd prime $`p` not dividing $`d`, the prime $`p` splits completely in $`K`
(there are $`[K:\mathbb{Q}] = 2` primes of $`\mathcal{O} K` above it) if and only if $`d` is a
quadratic residue mod $`p`, i.e. $`\operatorname{legendreSym}(p, d) = 1`.

The proof routes through Mathlib's number-field Kummer–Dedekind theorem
({name}`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod`): the primes above $`p` biject with
the monic irreducible factors of $`X^2 - d` mod $`p`, of which there are two exactly when $`d` is a
square mod $`p`. The required conductor hypothesis $`p \nmid \operatorname{exponent}(\theta)`
follows because a prime dividing the conductor exponent divides the discriminant $`4d` of $`X^2 - d`
({name}`TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_exponent_of_not_dvd_discr_minpoly`),
and $`4d` is coprime to the odd prime $`p \nmid d`.

This is the base case $`n = 1` of the multiquadratic prime-splitting law.

The splitting law is then read off at the level of ideals: a completely split rational prime is
the absolute norm of a prime of $`\mathcal{O} K`
({name}`Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank`). That is the shape in which the
splitting law enters genus theory, where an ideal of norm $`p` is what carries the prescribed
values of the genus characters.

The prime $`2` is handled separately, through the count of primes above $`2` for a generator with
minimal polynomial $`X^2 - X + c` and odd conductor exponent
({name}`NumberField.ncard_primesOver_two_of_minpoly_eq_X_sq_sub_X_add`, in
{module}`TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind`). Such a generator always has odd
conductor exponent, since $`X^2 - X + c` is separable modulo $`2`
({name (full := NumberField.not_two_dvd_exponent_of_minpoly_eq_X_sq_sub_X_add)}`not_two_dvd_exponent_of_minpoly_eq_X_sq_sub_X_add`,
in the same file). For $`c = (1 - d)/4` with $`d \equiv 1 (\operatorname{mod}(4))`, the presentation
of $`\mathbb{Q}(\sqrt{d})` by $`(1 + \sqrt{d})/2`, $`2` splits exactly when
$`d \equiv 1 (\operatorname{mod}(8))` and is inert exactly when
$`d \equiv 5 (\operatorname{mod}(8))`. For $`K = \mathbb{Q}(\sqrt{d})` presented by $`\theta` with
$`\theta^2 = d` and $`d \equiv 1 (\operatorname{mod}(4))`, the half-integer generator
$`(1 + \theta)/2` ({name (full := NumberField.halfGen)}`halfGen`) has minimal polynomial
$`X^2 - X + (1 - d)/4` ({name (full := NumberField.minpoly_halfGen)}`minpoly_halfGen`) and generates
$`K` over $`\mathbb{Q}`
({name (full := NumberField.adjoin_rat_halfGen_eq_top)}`adjoin_rat_halfGen_eq_top`), and
$`(1 - d)/4` is even exactly when $`d \equiv 1 (\operatorname{mod}(8))`; the generator $`\theta`
itself is useless here, since $`2` divides its conductor exponent. No squarefreeness of $`d` is
needed.

## Main results

* {forward}`NumberField.ncard_primesOver_eq_one_or_eq_two`: one or two primes lie above each
  rational prime.
* {forward}`NumberField.ncard_primesOver_quadratic_iff`: the quadratic splitting law at an odd
  prime.
* {forward}`NumberField.exists_isPrime_and_absNorm_eq_of_legendreSym_eq_one`: an odd prime $`p` with
  $`\operatorname{legendreSym}(p, d) = 1` is the absolute norm of a prime ideal of $`\mathcal{O} K`.
* {forward}`NumberField.ncard_primesOver_two_eq_finrank_iff_of_minpoly_eq_X_sq_sub_X_add` and
  {forward}`NumberField.ncard_primesOver_two_eq_one_iff_of_minpoly_eq_X_sq_sub_X_add`: for a
  generator with minimal polynomial $`X^2 - X + (1 - d)/4` and
  $`d \equiv 1 (\operatorname{mod}(4))`, $`2` splits iff $`d \equiv 1 (\operatorname{mod}(8))` and
  is inert iff $`d \equiv 5 (\operatorname{mod}(8))`.
* {forward}`NumberField.ncard_primesOver_two_of_mod_four_eq_one`: the number of primes above $`2` is
  {forward_lean}`if d % 8 = 1 then 2 else 1` for $`\mathbb{Q}(\sqrt{d})` with
  $`d \equiv 1 (\operatorname{mod}(4))`, presented by $`\sqrt{d}`, with the corollaries
  {forward}`NumberField.ncard_primesOver_two_eq_finrank_iff_of_mod_four_eq_one` ($`2` splits iff
  $`d \equiv 1 (\operatorname{mod}(8))`) and
  {forward}`NumberField.ncard_primesOver_two_eq_one_iff_of_mod_four_eq_one` ($`2` is inert iff
  $`d \equiv 5 (\operatorname{mod}(8))`).

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §8, Proposition (8.3).
-/

public section

open Polynomial NumberField Ideal Module NumberField.RingOfIntegers UniqueFactorizationMonoid

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- *Conductor bound.* If {lean}`θ` generates {lean}`K` and has minimal polynomial $`X^2 - d`, then
an odd prime not dividing {lean}`d` does not divide the conductor exponent of {lean}`θ`. -/
private theorem not_dvd_exponent_of_minpoly_quadratic {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hcop : ¬ (p : ℤ) ∣ d) : ¬ p ∣ exponent θ := by
  -- `p` odd and `p ∤ d` ⟹ `p ∤ 4d = discr (X² - d)` ⟹ `p ∤ exponent`.
  refine TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_exponent_of_not_dvd_discr_minpoly
    (⟨θ, hgen⟩ : TauCeti.NumberField.IntegralPrimitiveElement K) fun hp4d ↦ ?_
  -- `IntegralPrimitiveElement.val` of `⟨θ, hgen⟩` unfolds to `θ`
  change (p : ℤ) ∣ (minpoly ℤ θ).discr at hp4d
  rw [hmin, discr_X_pow_sub_C] at hp4d
  norm_num at hp4d
  rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_mul.mp hp4d with h4 | hd
  · have hp4 : p ∣ 4 := by exact_mod_cast h4
    have hp2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)
    exact hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hp2)
  · exact hcop hd

omit [NumberField K] in
/-- *Factor count mod p.* $`X^2 - d` has two monic irreducible factors mod {lean}`p` (for {lean}`p`
odd, $`p \nmid d`) iff {lean}`d` is a square mod {lean}`p`. -/
private theorem card_monicFactorsMod_quadratic_iff {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hcop : ¬ (p : ℤ) ∣ d) : (monicFactorsMod θ p).card = 2 ↔ legendreSym p d = 1 := by
  classical
  have hc0 : (d : ZMod p) ≠ 0 := by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hcop
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hnd : ¬ (p ∣ 2) := fun h => hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    intro h0
    exact hnd ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by exact_mod_cast h0))
  have hmap : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = X ^ 2 - C (d : ZMod p) := by
    rw [hmin]; simp [Polynomial.map_sub, Polynomial.map_pow]
  rw [legendreSym.eq_one_iff p hc0]
  simp only [monicFactorsMod, hmap]
  constructor
  · intro hcard
    by_contra hns
    have hirr : Irreducible (X ^ 2 - C (d : ZMod p)) :=
      (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
        (fun b hb => hns ⟨b, by rw [← hb]; ring⟩)
    rw [normalizedFactors_irreducible hirr] at hcard
    simp at hcard
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h => hc0 (by rw [ha, h]; ring)
    have hane : a ≠ -a := by
      intro h
      have h2a : (2 : ZMod p) * a = 0 := by linear_combination h
      exact ha0 ((mul_eq_zero.mp h2a).resolve_left h2)
    have hfac : X ^ 2 - C (d : ZMod p) = (X - C a) * (X - C (-a)) := by
      rw [ha]; simp only [map_mul, map_neg]; ring
    rw [hfac, normalizedFactors_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero (-a)),
      normalizedFactors_irreducible (irreducible_X_sub_C a),
      normalizedFactors_irreducible (irreducible_X_sub_C (-a)),
      (monic_X_sub_C a).normalize_eq_self, (monic_X_sub_C (-a)).normalize_eq_self,
      Multiset.toFinset_add, Multiset.toFinset_singleton, Multiset.toFinset_singleton,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr (by
        rw [Ne, sub_right_inj, C_inj]; exact hane))]
    simp

/-- *One or two primes lie above a rational prime in a quadratic field.* Their number divides
$`[K : \mathbb{Q}] = 2`, by the fundamental identity for the Galois extension $`K / \mathbb{Q}`. -/
theorem ncard_primesOver_eq_one_or_eq_two (hK : finrank ℚ K = 2) (p : ℕ) [Fact p.Prime] :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 1 ∨
      (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 2 := by
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p : ℤ)}) (𝓞 K)
    (K ≃ₐ[ℚ] K)
  rw [IsGalois.card_aut_eq_finrank, hK] at h
  exact (Nat.dvd_prime Nat.prime_two).mp (Dvd.intro _ h)

/-- *The quadratic splitting law.* For $`K = \mathbb{Q}(\sqrt{d})` ({lean}`θ` a square root of the
integer {lean}`d` generating {lean}`K`) and an odd prime $`p \nmid d`, {lean}`p` splits completely
in {lean}`K` iff {lean}`d` is a quadratic residue mod {lean}`p`. This is the $`n = 1` case of the
multiquadratic prime-splitting law. -/
theorem ncard_primesOver_quadratic_iff {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hcop : ¬ (p : ℤ) ∣ d) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K ↔ legendreSym p d = 1 := by
  have hp := not_dvd_exponent_of_minpoly_quadratic hmin hgen hodd hcop
  rw [_root_.RingOfIntegers.ncard_primesOver_eq_card_monicFactorsMod θ hp,
    finrank_rat_eq_two hmin hgen]
  exact card_monicFactorsMod_quadratic_iff hmin hodd hcop

/-- *A split prime is an ideal norm.* For $`K = \mathbb{Q}(\sqrt{d})` and an odd prime {lean}`p` for
which {lean}`d` is a quadratic residue mod {lean}`p` — that is, one which splits in {lean}`K` by
{name}`ncard_primesOver_quadratic_iff` — there is a prime ideal of {lean}`𝓞 K` of absolute norm
{lean}`p`. This is the form in which the splitting law feeds genus theory: the genus characters are
computed on ideals through their absolute norms. -/
theorem exists_isPrime_and_absNorm_eq_of_legendreSym_eq_one {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hleg : legendreSym p d = 1) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭.LiesOver (span {(p : ℤ)}) ∧ Ideal.absNorm 𝔭 = p := by
  -- A nonzero value of the Legendre symbol already records that `p ∤ d`.
  have hcop : ¬ (p : ℤ) ∣ d := by
    intro hdvd
    rw [(legendreSym.eq_zero_iff p d).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hdvd)]
      at hleg
    exact zero_ne_one hleg
  have hsplit : ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = finrank ℚ K :=
    (ncard_primesOver_quadratic_iff hmin hgen hodd hcop).mpr hleg
  exact TauCeti.exists_isPrime_and_absNorm_eq_of_ncard_primesOver_eq_finrank hsplit

/-! ### The prime $`2` for $`d \equiv 1 (\operatorname{mod}(4))` -/

/-- *The splitting law at $`2` for a generator with minimal polynomial $`X^2 - X + (1 - d)/4`.* Let
{lean}`K` be generated over $`\mathbb{Q}` by an algebraic integer {lean}`ω` with minimal polynomial
$`X^2 - X + (1 - d)/4` over $`\mathbb{Z}`, where $`d \equiv 1 (\operatorname{mod}(4))` — the
presentation of $`\mathbb{Q}(\sqrt{d})` by $`\omega = (1 + \sqrt{d})/2`. Then $`2` splits completely
in {lean}`K` if and only if $`d \equiv 1 (\operatorname{mod}(8))`. -/
theorem ncard_primesOver_two_eq_finrank_iff_of_minpoly_eq_X_sq_sub_X_add {ω : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ ω = X ^ 2 - X + C ((1 - d) / 4)) (hgen : Algebra.adjoin ℚ {(ω : K)} = ⊤)
    (hd4 : d % 4 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = finrank ℚ K ↔ d % 8 = 1 := by
  rw [ncard_primesOver_two_of_minpoly_eq_X_sq_sub_X_add hmin
    (not_two_dvd_exponent_of_minpoly_eq_X_sq_sub_X_add hmin hgen),
    finrank_rat_eq_two_of_minpoly_eq_X_sq_sub_X_add hmin hgen]
  -- `(1 - d)/4` is even exactly when `d ≡ 1 (mod 8)`, given `d ≡ 1 (mod 4)`.
  by_cases hc : 2 ∣ (1 - d) / 4
  · rw [ite_eq_left hc]
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => by omega, fun h => by omega⟩

/-- *The inert case at $`2` for a generator with minimal polynomial $`X^2 - X + (1 - d)/4`.* Let
{lean}`K` be generated over $`\mathbb{Q}` by an algebraic integer {lean}`ω` with minimal polynomial
$`X^2 - X + (1 - d)/4` over $`\mathbb{Z}`, where $`d \equiv 1 (\operatorname{mod}(4))`. Then $`2` is
inert in {lean}`K` (there is a single prime above it) if and only if
$`d \equiv 5 (\operatorname{mod}(8))`. -/
theorem ncard_primesOver_two_eq_one_iff_of_minpoly_eq_X_sq_sub_X_add {ω : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ ω = X ^ 2 - X + C ((1 - d) / 4)) (hgen : Algebra.adjoin ℚ {(ω : K)} = ⊤)
    (hd4 : d % 4 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = 1 ↔ d % 8 = 5 := by
  rw [ncard_primesOver_two_of_minpoly_eq_X_sq_sub_X_add hmin
    (not_two_dvd_exponent_of_minpoly_eq_X_sq_sub_X_add hmin hgen)]
  by_cases hc : 2 ∣ (1 - d) / 4
  · rw [ite_eq_left hc]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · rw [ite_eq_right hc]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- *The number of primes above $`2` for $`d \equiv 1 (\operatorname{mod}(4))`.* For
$`K = \mathbb{Q}(\sqrt{d})` with $`d \equiv 1 (\operatorname{mod}(4))`, there are two primes of
{lean}`𝓞 K` above $`2` when $`d \equiv 1 (\operatorname{mod}(8))` and one when
$`d \equiv 5 (\operatorname{mod}(8))`: the half-integer generator $`(1 + \sqrt{d})/2` has minimal
polynomial $`X^2 - X + (1 - d)/4` and odd conductor exponent, and $`(1 - d)/4` is even exactly when
$`d \equiv 1 (\operatorname{mod}(8))`. -/
theorem ncard_primesOver_two_of_mod_four_eq_one {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = if d % 8 = 1 then 2 else 1 := by
  rw [ncard_primesOver_two_of_minpoly_eq_X_sq_sub_X_add (minpoly_halfGen hmin hd4)
    (not_two_dvd_exponent_of_minpoly_eq_X_sq_sub_X_add (minpoly_halfGen hmin hd4)
      (adjoin_rat_halfGen_eq_top hmin hgen hd4))]
  -- `(1 - d)/4` is even exactly when `d ≡ 1 (mod 8)`, given `d ≡ 1 (mod 4)`.
  by_cases hd8 : d % 8 = 1
  · have hc : 2 ∣ (1 - d) / 4 := by omega
    rw [ite_eq_left hd8, ite_eq_left hc]
  · have hc : ¬ 2 ∣ (1 - d) / 4 := by omega
    rw [ite_eq_right hd8, ite_eq_right hc]

/-- *The splitting law at $`2` for $`d \equiv 1 (\operatorname{mod}(4))`.* For
$`K = \mathbb{Q}(\sqrt{d})` with $`d \equiv 1 (\operatorname{mod}(4))`, the prime $`2` splits
completely in {lean}`K` if and only if $`d \equiv 1 (\operatorname{mod}(8))`. -/
theorem ncard_primesOver_two_eq_finrank_iff_of_mod_four_eq_one {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = finrank ℚ K ↔ d % 8 = 1 := by
  rw [ncard_primesOver_two_of_mod_four_eq_one hmin hgen hd4, finrank_rat_eq_two hmin hgen]
  split_ifs with h <;> simp [h]

/-- *The inert case at $`2` for $`d \equiv 1 (\operatorname{mod}(4))`.* For
$`K = \mathbb{Q}(\sqrt{d})` with $`d \equiv 1 (\operatorname{mod}(4))`, the prime $`2` is inert in
{lean}`K` (there is a single prime above it) if and only if $`d \equiv 5 (\operatorname{mod}(8))`.
-/
theorem ncard_primesOver_two_eq_one_iff_of_mod_four_eq_one {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = 1 ↔ d % 8 = 5 := by
  rw [ncard_primesOver_two_of_mod_four_eq_one hmin hgen hd4]
  split_ifs with h
  · simp only [OfNat.ofNat_ne_one, false_iff]; omega
  · simp only [true_iff]; omega

end NumberField
