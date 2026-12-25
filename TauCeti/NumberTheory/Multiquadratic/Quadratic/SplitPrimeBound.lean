/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Small split primes in imaginary quadratic fields

Let $`K` be an imaginary quadratic field, given as a number field of degree two over $`\mathbb{Q}`
with $`\operatorname{disc}(K) < 0`; write $`d = |\operatorname{disc}(K)|`, $`h` for its class number
and $`\chi` for its quadratic character $`\chi_D`. A small class group forces small unramified
primes to be inert:

$`d \le 4 p^h` for every prime $`p` that splits in $`K`.

Indeed, if $`\mathfrak{p}` is a prime of norm $`p` above a split prime, then $`\mathfrak{p}^h = (z)`
is principal, and $`z` is not rational: otherwise $`p` would divide the integer $`z`, and the
conjugate prime $`\mathfrak{q} \ne \mathfrak{p}` above $`p` would contain $`\mathfrak{p}^h`. A
non-rational algebraic integer $`z` of $`K` has norm at least $`d / 4`, because the order
$`\mathbb{Z}[z]` has discriminant $`tr(z)^2 - 4 N(z) < 0`, a square multiple of
$`\operatorname{disc}(K)` ({name}`TauCeti.NumberField.abs_discr_le_four_mul_norm`). Hence
$`4 p^h = 4 N(z) \ge d`.

Consequently, below $`(d / 4)^{1 / h}` the character $`\chi` agrees with Liouville's function
$`\lambda` at integers prime to $`d`: every prime factor of such an integer is unramified and too
small to split, so it is inert, and $`\chi` and $`\lambda` are completely multiplicative.

These two facts are where the class number enters Goldfeld's effective lower bound for $`h`, as
made quantitative by Oesterlé: on an initial segment of length $`(d / 4)^{1 / h}` the
$`L`-function of $`\chi` looks like the Dirichlet series of $`\lambda`.

## Main results

All in the namespace TauCeti.Multiquadratic:

* {forward (full := TauCeti.Multiquadratic.natAbs_discr_le_four_mul_pow_classNumber_of_absNorm_eq)}`natAbs_discr_le_four_mul_pow_classNumber_of_absNorm_eq`:
  if a prime $`p \nmid \operatorname{disc}(K)` is the norm of an ideal of $`\mathcal{O} K`, then
  $`d \le 4 p^h`.
* {forward (full := TauCeti.Multiquadratic.natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one)}`natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one`:
  the same bound for every prime $`p` with $`\chi(p) = 1`.
* {forward (full := TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_liouville)}`fundamentalDiscriminantChar_discr_eq_liouville`:
  if $`4 n^h < d` and $`n` is prime to $`d`, then $`\chi(n) = \lambda(n)`.

## References

* J. Oesterlé, _Nombres de classes des corps quadratiques imaginaires_, Séminaire Bourbaki,
  exposé 631 (1984/85), Astérisque 121–122, §1.4, p. 312, and §3.5, p. 318.
-/

public section

open Ideal Module NumberField
open scoped NumberField
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- The conjugate prime $`\mathfrak{q} \ne \mathfrak{p}` above a split prime {lean}`p` does not
contain $`\mathfrak{p}^h`, so a generator of $`\mathfrak{p}^h` is not rational, and
$`|\operatorname{disc}(K)| \le 4 N(\mathfrak{p})^h`. -/
private theorem natAbs_discr_le_four_mul_absNorm_pow_classNumber (hK : finrank ℚ K = 2)
    (hD : discr K < 0) {p : ℕ} (hp : p.Prime) {𝔭 𝔮 : Ideal (𝓞 K)} [h𝔭 : 𝔭.IsPrime]
    [h𝔮 : 𝔮.IsPrime] (hne : 𝔭 ≠ 𝔮) (hp𝔭𝔮 : span {(p : 𝓞 K)} = 𝔭 * 𝔮) :
    (discr K).natAbs ≤ 4 * absNorm 𝔭 ^ classNumber K := by
  have hprinc : (𝔭 ^ classNumber K).IsPrincipal := by
    simpa [classNumber, Nat.card_eq_fintype_card] using ClassGroup.isPrincipal_pow_card 𝔭
  set z := Submodule.IsPrincipal.generator (𝔭 ^ classNumber K)
  have hspan : span {z} = 𝔭 ^ classNumber K := span_singleton_generator _
  have hz : (z : K) ∉ (algebraMap ℚ K).range := by
    intro hmem
    obtain ⟨n, hn⟩ := RingOfIntegers.exists_intCast_eq_of_coe_mem_range hmem
    have hn𝔭 : (n : 𝓞 K) ∈ 𝔭 := by
      refine Ideal.pow_le_self (classNumber_ne_zero K) ?_
      rw [hn, ← hspan]
      exact mem_span_singleton_self z
    have hp𝔭 : (p : 𝓞 K) ∈ 𝔭 := by
      refine mul_le_left (I := 𝔭) (J := 𝔮) ?_
      rw [← hp𝔭𝔮]
      exact mem_span_singleton_self _
    -- `p` divides `n`, since otherwise `1 ∈ 𝔭`.
    have hpn : (p : ℤ) ∣ n := by
      by_contra hpn
      obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpn).map
        (Int.castRingHom (𝓞 K))
      refine h𝔭.ne_top ((eq_top_iff_one _).mpr ?_)
      rw [← hab]
      simp only [eq_intCast, Int.cast_natCast]
      exact add_mem (mul_mem_left _ _ hp𝔭) (mul_mem_left _ _ hn𝔭)
    -- Hence `𝔭 ^ h = (n) ⊆ (p) ⊆ 𝔮`, so `𝔭 ⊆ 𝔮`, and the nonzero prime `𝔭` is maximal.
    have hle : 𝔭 ^ classNumber K ≤ 𝔮 := by
      rw [← hspan, ← hn, span_singleton_le_iff_mem]
      refine mul_le_right (I := 𝔭) (J := 𝔮) ?_
      rw [← hp𝔭𝔮, mem_span_singleton]
      exact_mod_cast (Int.cast_dvd_cast (α := 𝓞 K) _ _ hpn)
    have h𝔭0 : 𝔭 ≠ ⊥ := by
      rintro rfl
      rw [bot_mul, span_singleton_eq_bot] at hp𝔭𝔮
      exact hp.ne_zero (by exact_mod_cast hp𝔭𝔮)
    exact hne ((h𝔭.isMaximal h𝔭0).eq_of_le h𝔮.ne_top (h𝔮.le_of_pow_le hle))
  have hnorm := TauCeti.NumberField.abs_discr_le_four_mul_norm hK hD hz
  have hN : Algebra.norm ℤ z = ((absNorm 𝔭 ^ classNumber K : ℕ) : ℤ) := by
    rw [← map_pow, ← hspan, absNorm_span_singleton, Int.natCast_natAbs,
      abs_of_nonneg (by linarith [abs_nonneg (discr K)])]
  rw [hN, ← Int.natCast_natAbs] at hnorm
  exact_mod_cast hnorm

/-- *Split primes are at least $`(|\operatorname{disc}(K)| / 4)^{1 / h}`.* If {lean}`K` has degree
two over $`\mathbb{Q}` and negative discriminant, and {lean}`p` is a prime with $`\chi_D(p) = 1`,
that is {lean}`p` splits in {lean}`K`, then $`|\operatorname{disc}(K)| \le 4 p^h` with {lean}`h` the
class number of {lean}`K`. -/
theorem natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one
    (hK : finrank ℚ K = 2) (hD : discr K < 0) (p : ℕ) [hp : Fact p.Prime]
    (h : fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) p = 1) :
    (discr K).natAbs ≤ 4 * p ^ classNumber K := by
  obtain ⟨𝔭, 𝔮, h𝔭, h𝔮, hne, hp𝔭𝔮⟩ :=
    exists_span_natCast_eq_mul_of_fundamentalDiscriminantChar_discr_eq_one hK p h
  -- The two primes above `p` have norms multiplying to `p ^ 2`, and neither norm is `1`.
  have hprod : absNorm 𝔭 * absNorm 𝔮 = p ^ 2 := by
    rw [← map_mul, ← hp𝔭𝔮, absNorm_span_natCast, RingOfIntegers.rank, hK]
  have h𝔭1 : absNorm 𝔭 ≠ 1 := absNorm_eq_one_iff.not.mpr h𝔭.ne_top
  have h𝔮1 : absNorm 𝔮 ≠ 1 := absNorm_eq_one_iff.not.mpr h𝔮.ne_top
  have h𝔭p : absNorm 𝔭 = p := by
    obtain ⟨k, hk, hk𝔭⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro _ hprod)
    interval_cases k
    · exact absurd hk𝔭 (by simpa using h𝔭1)
    · simpa using hk𝔭
    · rw [hk𝔭] at hprod
      exact absurd (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (hprod.trans (mul_one _).symm))
        h𝔮1
  simpa [h𝔭p] using natAbs_discr_le_four_mul_absNorm_pow_classNumber hK hD hp.out hne hp𝔭𝔮

/-- *The split-prime size bound.* If {lean}`K` has degree two over $`\mathbb{Q}` and negative
discriminant, and some ideal of {lean}`𝓞 K` has norm a prime {lean}`p` not dividing
$`\operatorname{disc}(K)`, so that {lean}`p` splits in {lean}`K`, then
$`|\operatorname{disc}(K)| \le 4 p^h` with $`h` the class number of {lean}`K`.

Both hypotheses on {lean}`K` are needed: the real field $`\mathbb{Q}(\sqrt{13})` has class number
one and the split prime $`3`, with $`13 > 4 \cdot 3`; the field $`\mathbb{Q}(\sqrt[3]{2})` of degree
three has discriminant $`-108`, class number one and a prime ideal of norm $`5`. -/
theorem natAbs_discr_le_four_mul_pow_classNumber_of_absNorm_eq (hK : finrank ℚ K = 2)
    (hD : discr K < 0) {P : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hP : absNorm P = p)
    (hpD : ¬ (p : ℤ) ∣ discr K) :
    (discr K).natAbs ≤ 4 * p ^ classNumber K := by
  have : Fact p.Prime := ⟨hp⟩
  refine
    natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one hK hD p ?_
  rcases fundamentalDiscriminantChar_isQuadratic (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) p with
    h0 | h1 | hm1
  · exact absurd ((fundamentalDiscriminantChar_discr_eq_zero_iff_dvd hK p).mp h0) hpD
  · exact h1
  · -- An inert `p` generates a prime of norm `p ^ 2`, which would have to be `P`.
    have hprime := isPrime_span_natCast_of_fundamentalDiscriminantChar_discr_eq_neg_one hK p hm1
    have hle : span {(p : 𝓞 K)} ≤ P := by
      rw [span_singleton_le_iff_mem, ← hP]
      exact absNorm_mem P
    have hne : span {(p : 𝓞 K)} ≠ ⊥ := by
      rw [Ne, span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    have hP1 : P ≠ ⊤ := fun h ↦ hp.ne_one (hP.symm.trans (absNorm_eq_one_iff.mpr h))
    have hnorm := congrArg absNorm ((hprime.isMaximal hne).eq_of_le hP1 hle)
    rw [absNorm_span_natCast, RingOfIntegers.rank, hK, hP] at hnorm
    exact absurd hnorm (by nlinarith [hp.two_le])

/-- *The quadratic character agrees with Liouville's function on small integers.* If {lean}`K` has
degree two over $`\mathbb{Q}` and negative discriminant, {lean}`n` is prime to
$`d = |\operatorname{disc}(K)|` and $`4 n^h < d`, that is $`n < (d / 4)^{1 / h}` with $`h` the class
number of {lean}`K`, then $`\chi_D(n) = \lambda(n)`. Every prime factor of {lean}`n` is unramified,
and too small to split by
{name}`natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one`, so
$`\chi_D` is $`-1` there.

Coprimality is needed: $`\chi_D` vanishes at the primes dividing $`d`, where $`\lambda` is $`-1`. -/
theorem fundamentalDiscriminantChar_discr_eq_liouville (hK : finrank ℚ K = 2) (hD : discr K < 0)
    {n : ℕ} (hn : 4 * n ^ classNumber K < (discr K).natAbs)
    (hcop : n.Coprime (discr K).natAbs) :
    fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) n =
      ArithmeticFunction.liouville n := by
  set χ := fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := abs_discr_gt_two (K := K) (by omega)
    rw [Nat.coprime_zero_left] at hcop
    rw [← Int.natCast_natAbs, hcop] at this
    norm_num at this
  rw [χ.apply_eq_toArithmeticFunction_apply hn0]
  refine (χ.isCompletelyMultiplicative_toArithmeticFunction.apply_eq_liouville
    fun q hq hqn ↦ ?_).trans Int.cast_id
  have : Fact q.Prime := ⟨hq⟩
  rw [← χ.apply_eq_toArithmeticFunction_apply hq.ne_zero]
  rcases fundamentalDiscriminantChar_isQuadratic (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) q with
    h0 | h1 | hm1
  · -- `q` divides both `n` and `d`.
    have hqD := (fundamentalDiscriminantChar_discr_eq_zero_iff_dvd hK q).mp h0
    exact absurd (Nat.Coprime.coprime_dvd_left hqn hcop)
      (Nat.not_coprime_of_dvd_of_dvd hq.one_lt dvd_rfl (Int.natCast_dvd.mp hqD))
  · -- `q ≤ n` is too small to split.
    have hsplit :=
      natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one hK hD q
        h1
    have hqn' := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn) (classNumber K)
    omega
  · exact hm1

end TauCeti.Multiquadratic
