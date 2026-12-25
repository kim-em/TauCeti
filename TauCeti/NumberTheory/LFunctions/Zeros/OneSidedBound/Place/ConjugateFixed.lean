/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.Data.ZMod.DyadicOrder
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite places of the host field fixed by complex conjugation

Let $`E = K(\zeta)` be the host field of level $`s`, with $`K = \mathbb{Q}(\sqrt{-}d)` and $`\zeta`
a primitive root of unity of order $`q_1 = q_1(s)`, and let $`w` be a finite place of $`E` above the
prime $`p` with $`\operatorname{conjPlace}(w) = w`. Then $`w` does not contain the norm
$`\beta_K \cdot \operatorname{conj}(\beta_K) = (d + 1) / 4` of the trace-one integer
$`\beta_K = (1 + \sqrt{-}d) / 2` ({name}`TauCeti.OneSidedBound.Parameters.hostTraceOne`), so
$`p \nmid q_1`, and $`p \equiv -1 (\operatorname{mod}(2)^{s + 1})`.

The first statement holds because $`w` would contain both $`\beta_K` and
$`\operatorname{conj}(\beta_K) = 1 - \beta_K`. For the last, conjugation fixes $`w`, so it acts on
the finite residue field $`\mathcal{O} E / w` as a power $`x \mapsto x^{p^n}` of the Frobenius
({name}`RingHom.exists_eq_iterateFrobenius`); on $`\zeta` this gives
$`\zeta^{p^n + 1} \equiv 1 (\operatorname{mod}(w))`, hence $`q_1 \mid p^n + 1` because
$`p \nmid q_1`. As $`4 \mid q_1`, the exponent $`n` is positive, and modulo $`2^{s + 1}` the only
root of $`-1` of positive degree is $`-1` ({name}`ZMod.eq_neg_one_of_pow_eq_neg_one`). This argument
needs no case distinction between ramified, split and inert $`p`.

## Main results

* {forward}`TauCeti.OneSidedBound.Parameters.natCast_d_add_one_div_four_notMem_of_conjPlace_eq`: the
  integer $`(d + 1) / 4 = \beta_K \cdot \operatorname{conj}(\beta_K)` is not in a conjugation-fixed
  place.
* {forward}`TauCeti.OneSidedBound.Parameters.not_dvd_q₁_of_conjPlace_eq`: no natural number in such
  a place, in particular not the prime below it, divides $`q_1`.
* {forward}`TauCeti.OneSidedBound.Parameters.natCast_eq_neg_one_of_conjPlace_eq`: that prime is
  $`-1` modulo $`2^{s + 1}`.

## Provenance

* Adapted from the source's lemma that the norm of the trace-one integer is not in a
  conjugation-fixed place, the source's lemma that the residue characteristic of a conjugation-fixed
  place does not divide $`q_1` and the source's lemma that $`p \equiv -1` modulo $`2^{s + 1}` at a
  conjugation-fixed place in [New/Derivatives/Field/PrimeDecomposition.lean][PrimeDecomposition] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit [72fead1][grhlean-72fead1]
  (Apache 2.0, Copyright 2026 Anthropic, PBC). The last proof there splits into the ramified, split
  and inert cases; here the residue Frobenius on $`\zeta` treats all primes at once.

[PrimeDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/PrimeDecomposition.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open NumberField IsCMField IsDedekindDomain

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) {s : ℕ}

variable {w : HeightOneSpectrum (𝓞 (P.hostField s))}

/-- *$`\beta_K \cdot \operatorname{conj}(\beta_K) \notin w`.* A finite place {lean}`w` of the host
field with {lean}`w.conjPlace = w` does not contain $`(d + 1) / 4`, the norm
$`\beta_K \cdot \operatorname{conj}(\beta_K)` of $`\beta_K = (1 + \sqrt{-}d) / 2`: it would contain
$`\beta_K` and $`\operatorname{conj}(\beta_K) = 1 - \beta_K`. -/
theorem natCast_d_add_one_div_four_notMem_of_conjPlace_eq (hw : w.conjPlace = w) :
    (((P.d + 1) / 4 : ℕ) : 𝓞 (P.hostField s)) ∉ w.asIdeal := by
  rw [← P.hostTraceOne_mul_complexConj s]
  intro h
  have hiff := w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw (P.hostTraceOne s)
  have hβ : P.hostTraceOne s ∈ w.asIdeal := (w.isPrime.mem_or_mem h).elim id hiff.1
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (P.hostTraceOne_add_complexConj s ▸ add_mem hβ (hiff.2 hβ)))

/-- *$`p \nmid q_1`.* The prime {lean}`p` below a finite place {lean}`w` of the host field with
{lean}`w.conjPlace = w` does not divide {name}`q₁`, since {name}`q₁` divides a power of
$`(d + 1) / 4 = \beta_K \cdot \operatorname{conj}(\beta_K) \notin w`. The statement holds for every
natural number {lean}`p` with $`p \in w`. -/
theorem not_dvd_q₁_of_conjPlace_eq {p : ℕ}
    (hp : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) : ¬ p ∣ P.q₁ s := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ := P.q₁_dvd_norm_pow s
  refine P.natCast_d_add_one_div_four_notMem_of_conjPlace_eq hw
    (w.isPrime.mem_of_pow_mem (P.q₁ s) ?_)
  rw [← Nat.cast_pow, ha, hc, mul_assoc, Nat.cast_mul]
  exact w.asIdeal.mul_mem_right _ hp

/-- *$`p \equiv -1 (\operatorname{mod}(2)^{s + 1})`.* The prime {lean}`p` below a finite place
{lean}`w` of the host field with {lean}`w.conjPlace = w` is $`-1` modulo $`2^{s + 1}`. Conjugation
acts on $`\mathcal{O} E / w` as $`x \mapsto x^{p^n}`, so $`q_1 \mid p^n + 1` by evaluating at
$`\zeta`. -/
theorem natCast_eq_neg_one_of_conjPlace_eq {p : ℕ} [hp : Fact p.Prime]
    (hpw : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) :
    (p : ZMod (2 ^ (s + 1))) = -1 := by
  let k := 𝓞 (P.hostField s) ⧸ w.asIdeal
  let _ : Field k := Ideal.Quotient.field w.asIdeal
  have : Finite k := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpw)
  -- Conjugation descends to the residue field, where it is a power of the Frobenius.
  let f : k →+* k := Ideal.Quotient.lift w.asIdeal
    ((Ideal.Quotient.mk w.asIdeal).comp (ringOfIntegersComplexConj (P.hostField s) : _ →+* _))
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2
      ((w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw x).2 hx)
  obtain ⟨n, hn⟩ := f.exists_eq_iterateFrobenius (p := p)
  have : NeZero (P.q₁ s) := ⟨(P.q₁_pos s).ne'⟩
  have hr := P.isPrimitiveRoot_hostRoot s
  let ζ := hr.toInteger
  have hζ : IsPrimitiveRoot ζ (P.q₁ s) := hr.toInteger_isPrimitiveRoot
  have hconj : ringOfIntegersComplexConj (P.hostField s) ζ * ζ = 1 := by
    apply RingOfIntegers.ext
    push_cast [coe_ringOfIntegersComplexConj, ζ, hr.coe_toInteger]
    rw [complexConj_eq_inv_of_pow_eq_one (P.q₁_pos s).ne' hr.pow_eq_one]
    exact inv_mul_cancel₀ (hr.ne_zero (P.q₁_pos s).ne')
  -- The image of `ζ` in `k` is a primitive `q₁`-th root of unity, since `p ∤ q₁`.
  have : NeZero ((P.q₁ s : ℕ) : k) :=
    ⟨(CharP.cast_eq_zero_iff k p _).not.2 (P.not_dvd_q₁_of_conjPlace_eq hpw hw)⟩
  have hζk : IsPrimitiveRoot (Ideal.Quotient.mk w.asIdeal ζ) (P.q₁ s) :=
    Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic (hζ.isRoot_cyclotomic (P.q₁_pos s)) _
  have hpow : Ideal.Quotient.mk w.asIdeal ζ ^ (p ^ n + 1) = 1 := by
    rw [pow_succ, ← iterateFrobenius_def, ← hn, ← map_one (Ideal.Quotient.mk w.asIdeal), ← hconj,
      map_mul]
    simp only [f, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.coe_coe]
  have hq := hζk.dvd_of_pow_eq_one _ hpow
  -- `n ≠ 0`, since `4 ∣ q₁ ∣ p ^ n + 1`.
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := Nat.le_of_dvd two_pos ((P.four_dvd_q₀.trans (P.q₀_dvd_q₁ s)).trans hq)
    omega
  refine ZMod.eq_neg_one_of_pow_eq_neg_one hn0 (eq_neg_of_add_eq_zero_left ?_)
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 ((P.two_pow_succ_dvd_q₁ s).trans hq)

end TauCeti.OneSidedBound.Parameters
