/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# The ramified primes of a cyclotomic extension of a number field

Let $`M / K` be an $`m`-th cyclotomic extension with $`K` a number field. The level $`m` lies in the
different ideal of $`\mathcal{O} M` over $`\mathcal{O} K` — equivalently, that different divides
$`(m)` — so ramification in $`M / K` is confined to the primes above $`m`. Read through absolute
discriminants, along the factorisation
$`|\operatorname{discr}(M)| = \mathfrak{N}(\mathfrak{d}(\mathcal{O} M / \mathcal{O} K)) \cdot |\operatorname{discr}(K)|^{[M : K]}`,
the same bound says that a rational prime dividing
{forward_lean (ns := IsCyclotomicExtension.Rat)}`discr M` divides
{forward_lean (ns := IsCyclotomicExtension.Rat)}`discr K` or divides $`m`: the extension ramifies
only below or at the level.

Neither statement constrains $`m` against $`K`. In that they differ from the degree identity
$`[M : K] = \varphi m` of {module -checked}`TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank`,
which needs $`m` coprime to {forward_lean (ns := IsCyclotomicExtension.Rat)}`discr K` and fails
outright when $`K` already contains a primitive $`m`-th root of unity.

By transitivity of the different, the level times the extended base different is contained in the
absolute different. Thus $`m \cdot |\operatorname{discr}(K)|` gives an integer in the absolute
different, positive when $`m` is positive. For a cyclotomic extension of an imaginary quadratic
field this is the integer $`q_1 \cdot d` used for short-basis estimates in the source's short-basis
spanning lemma in
[grh/src/New/UpperBound/Size/ShortColumns.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Size/ShortColumns.lean)
of lsernau/grh-lean (revision [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1)).

Over $`\mathbb{Q}` the ramification at the level is explicit: in $`\mathbb{Q}(\zeta_{p k})` with
$`p \nmid k` the prime $`p` has ramification index $`p - 1`, so $`\zeta_p - 1` is a uniformizer at
every prime above $`p`.

## Main results

* {forward}`IsCyclotomicExtension.natCast_mem_differentIdeal`: the level $`m` lies in the different
  ideal of $`\mathcal{O} M` over $`\mathcal{O} K`.
* {forward}`IsCyclotomicExtension.span_natCast_mul_map_differentIdeal_le`: the level times the
  extended base different is contained in the absolute different.
* {forward}`IsCyclotomicExtension.natCast_mul_natAbs_discr_mem_differentIdeal`: the level times the
  absolute base discriminant lies in the absolute different.
* {forward}`IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem`: primes above an ideal not
  containing the level are unramified.
* {forward}`Ideal.isUnramifiedAt_int_of_isCyclotomicExtension`: a prime away from the cyclotomic
  level is unramified over $`\mathbb{Z}` if its contraction to the base number field is.
* {forward}`IsCyclotomicExtension.prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr`: a prime
  dividing {forward_lean (ns := IsCyclotomicExtension.Rat)}`discr M` divides
  {forward_lean (ns := IsCyclotomicExtension.Rat)}`discr K` or divides $`m` — the extension ramifies
  only below or at the level.
* {forward}`IsCyclotomicExtension.Rat.intValuation_sub_one_eq_exp_neg_one`: in
  $`\mathbb{Q}(\zeta_{p k})` with $`p \nmid k`, a primitive $`p`-th root of unity $`\zeta` has
  $`v(\zeta - 1) = 1` at every prime above $`p`.
* {forward}`IsPrimitiveRoot.exists_coe_eq_sub_inv_and_prime_norm`: in
  $`\mathbb{Q}(\zeta_{p^{k + 1}})` with $`p` odd, $`\zeta - \zeta^{-1}` is an integer whose norm to
  $`\mathbb{Z}` is prime.

## Implementation notes

{forward (full := IsCyclotomicExtension.natCast_mem_differentIdeal)}`natCast_mem_differentIdeal`
reads as a membership rather than as a divisibility of $`(m) \subseteq \mathcal{O} M`;
{name}`Ideal.span_singleton_le_iff_mem` gives the divisibility form where that is the one wanted.

{forward (full := IsCyclotomicExtension.natCast_mem_differentIdeal)}`natCast_mem_differentIdeal` and
{forward (full := IsCyclotomicExtension.prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr)}`prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr`
ask $`M` to be a number field alongside $`K`, because their statements mention
$`\operatorname{differentIdeal}(\mathcal{O}(K), \mathcal{O}(M))` (which needs that $`\mathcal{O}(M)`
be a Dedekind domain) and {name}`NumberField.discr` of $`M`. That is no restriction, since a
cyclotomic extension of a number field is one: {name}`IsCyclotomicExtension.numberField` applied to
$`\{m\}`, $`K` and $`M`, which
{forward (full := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem)}`isUnramifiedAt_of_natCast_notMem`,
whose statement needs neither, uses to supply the instance itself.

-/

public section

namespace IsCyclotomicExtension

open NumberField TauCeti in
/-- *The level lies in the different ideal.* For $`M / K` an {lean}`m`-th cyclotomic extension of
number fields, {lean}`m` belongs to the different ideal of {lean}`𝓞 M` over {lean}`𝓞 K`;
equivalently that different divides $`(m)`, so only primes dividing {lean}`m` can ramify in
$`M / K`. -/
theorem natCast_mem_differentIdeal (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M] :
    (m : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M) := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · -- At level `0` the claim reads `0 ∈ differentIdeal`, and every ideal contains `0`.
    simp
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) K M
    (Set.mem_singleton m) (NeZero.ne m)
  -- `M = K(ζ)` is generated over `K` by a root `ζ` of `X ^ m - 1`, so `m · 1` lies in the
  -- different.
  simpa using natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := M) (x := hζ.toInteger)
    (a := (1 : 𝓞 K)) (IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ)
    (by rw [map_one]; exact hζ.toInteger_isPrimitiveRoot.pow_eq_one)

open NumberField in
/-- In a cyclotomic extension of level {lean}`n`, multiplying the extended base different
by {lean}`n` gives an ideal contained in the absolute different of the extension. -/
theorem span_natCast_mul_map_differentIdeal_le (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (n : ℕ) [IsCyclotomicExtension {n} K E] :
    Ideal.span {(n : 𝓞 E)} * Ideal.map (algebraMap (𝓞 K) (𝓞 E)) (differentIdeal ℤ (𝓞 K)) ≤
      differentIdeal ℤ (𝓞 E) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 E)]
  apply Ideal.mul_mono_left
  rw [Ideal.span_singleton_le_iff_mem]
  exact natCast_mem_differentIdeal K E n

open NumberField in
/-- The product of the level and the absolute value of the base discriminant belongs
to the absolute different of a cyclotomic extension. No coprimality is required. -/
theorem natCast_mul_natAbs_discr_mem_differentIdeal (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (n : ℕ) [IsCyclotomicExtension {n} K E] :
    ((n * (discr K).natAbs : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) := by
  have hbase := (differentIdeal ℤ (𝓞 K)).absNorm_mem
  rw [absNorm_differentIdeal K (𝓞 K)] at hbase
  have h := Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (n : 𝓞 E)))
    (Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 E)) hbase)
  exact span_natCast_mul_map_differentIdeal_le K E n
    (by simpa only [Nat.cast_mul, map_natCast] using h)

open NumberField in
/-- In a cyclotomic extension of level {lean}`m`, every prime above an ideal not containing
{lean}`m` is unramified. -/
theorem isUnramifiedAt_of_natCast_notMem {K : Type*} [Field K] [NumberField K]
    (F : Type*) [Field F] [Algebra K F] (m : ℕ)
    [IsCyclotomicExtension {m} K F] {p : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∉ p)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver p] : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : NumberField F := IsCyclotomicExtension.numberField {m} K F
  by_contra hQ
  refine hm ((Ideal.mem_of_liesOver Q p _).mpr ?_)
  simpa using Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQ)
    (natCast_mem_differentIdeal K F m)

open NumberField in
/-- *A prime ramifying in a cyclotomic extension either ramifies below or divides the level.* For
$`M / K` an {lean}`m`-th cyclotomic extension of number fields, a prime dividing {lean}`discr M`
divides {lean}`discr K` or divides {lean}`m`. -/
theorem prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr (K M : Type*) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M]
    {p : ℕ} (hp : p.Prime) (hpM : p ∣ (NumberField.discr M).natAbs) :
    p ∣ (NumberField.discr K).natAbs ∨ p ∣ m := by
  -- `|discr M|` factors as the norm of `𝔡(𝓞 M / 𝓞 K)` times `|discr K| ^ [M : K]`, so `p`
  -- divides one of those two factors.
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M)] at hpM
  rcases hp.dvd_mul.mp hpM with h | h
  · -- That different contains `m`, so its norm divides `Algebra.norm ℤ (m : 𝓞 M) = m ^ [M : ℚ]`.
    refine Or.inr (hp.dvd_of_dvd_pow (n := Module.finrank ℤ (𝓞 M)) (h.trans ?_))
    have hnorm := Ideal.absNorm_dvd_norm_of_mem (natCast_mem_differentIdeal K M m)
    rwa [Algebra.norm_natCast, ← Nat.cast_pow, Int.natCast_dvd_natCast] at hnorm
  · exact Or.inl (hp.dvd_of_dvd_pow h)

end IsCyclotomicExtension

namespace Ideal

open NumberField

/-- In a cyclotomic extension of level {lean}`m`, a prime not containing {lean}`m` is unramified
over $`\mathbb{Z}` if its contraction to the base number field is unramified over $`\mathbb{Z}`. -/
theorem isUnramifiedAt_int_of_isCyclotomicExtension {K E : Type*} [Field K] [NumberField K]
    [Field E] [Algebra K E] {m : ℕ} [IsCyclotomicExtension {m} K E]
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Algebra.IsUnramifiedAt ℤ (Q.under (𝓞 K))]
    (hm : (m : 𝓞 E) ∉ Q) : Algebra.IsUnramifiedAt ℤ Q := by
  have hmK : (m : 𝓞 K) ∉ Q.under (𝓞 K) := by
    simpa only [mem_under, map_natCast] using hm
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E m hmK Q
  exact Algebra.IsUnramifiedAt.comp (Q.under (𝓞 K)) Q

end Ideal

namespace IsCyclotomicExtension.Rat

open IsDedekindDomain Ideal NumberField

/-- *$`\zeta - 1` is a uniformizer above {lean}`p`.* Let {lean}`L` be the {lean}`p * k`-th
cyclotomic field with {lean}`p` prime and $`p \nmid k`. At every prime {lean}`w` of {lean}`L` above
{lean}`p`, a primitive {lean}`p`-th root of unity {lean}`ζ` satisfies $`v_w(\zeta - 1) = 1`, because
{lean}`p` has ramification index $`p - 1` in {lean}`L`. -/
theorem intValuation_sub_one_eq_exp_neg_one {L : Type*} [Field L] [NumberField L] {p k : ℕ}
    [Fact p.Prime] [IsCyclotomicExtension {p * k} ℚ L] (hpk : ¬ p ∣ k)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (span {(p : ℤ)})] {ζ : 𝓞 L}
    (hζ : IsPrimitiveRoot ζ p) : w.intValuation (ζ - 1) = WithZero.exp (-1) := by
  have hp := (Fact.out : p.Prime)
  have he : w.asIdeal.ramificationIdx ℤ = p - 1 := by
    have := ramificationIdx_eq (p * k) L w.asIdeal (k := 0) (by rw [zero_add, pow_one]) hpk
    rwa [pow_zero, one_mul] at this
  -- `v(p) = exp(-(p - 1))` and `v(p) = v(ζ - 1) ^ (p - 1)`.
  have h := w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p)
  rw [he, hζ.valuation_natCast_eq_valuation_sub_one_pow w.intValuation
    w.intValuation_le_one] at h
  refine (pow_left_inj₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 (h.trans ?_)
  rw [← WithZero.exp_nsmul, smul_neg, nsmul_one]

end IsCyclotomicExtension.Rat

namespace IsPrimitiveRoot

open NumberField

variable {K : Type*} [Field K] [NumberField K] {p k : ℕ} [Fact p.Prime]
  [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}

/-- For a primitive $`p^{k + 1}`-th root of unity {lean}`ζ` with {lean}`p` odd,
$`\zeta - \zeta^{-1} = \zeta^{-1} (\zeta^2 - 1)` is an integer whose norm to $`\mathbb{Z}` is prime.
-/
theorem exists_coe_eq_sub_inv_and_prime_norm (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (hp : p ≠ 2) :
    ∃ x : 𝓞 K, (x : K) = ζ - ζ⁻¹ ∧ Prime (Algebra.norm ℤ x) := by
  have hcop : Nat.Coprime 2 (p ^ (k + 1)) := Nat.Coprime.pow_right _
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hp.symm)
  have hζ2 := hζ.pow_of_coprime 2 hcop
  have hu : IsUnit hζ.toInteger := hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne _)
  refine ⟨(hu.unit⁻¹ : (𝓞 K)ˣ) * (hζ2.toInteger - 1), ?_, ?_⟩
  · have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
    simp only [map_mul, map_units_inv, IsUnit.unit_spec, hζ.coe_toInteger, map_sub,
      hζ2.coe_toInteger, map_one]
    field_simp
  · rw [map_mul, hζ2.norm_toInteger_sub_one_of_prime_ne_two hp]
    exact (associated_unit_mul_left _ _ ((hu.unit⁻¹).isUnit.map _)).prime_iff.mpr
      (Nat.prime_iff_prime_int.mp Fact.out)

end IsPrimitiveRoot
