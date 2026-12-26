/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.FiniteQuotient
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
public import TauCeti.RingTheory.RamificationInertia.Inertia

set_option doc.verso true

/-!
# Residue-field Frobenius order and inertia degree

Let $`p` be a rational prime and $`P` a maximal ideal of a commutative ring $`R` containing $`p`.
The inertia degree $`\operatorname{inertiaDeg}_{\mathbb{Z}}(P)` equals
$`\operatorname{finrank}_{\mathbb{Z}/p\mathbb{Z}}(R / P)` ({name}`Ideal.inertiaDeg_eq_finrank_zmod`,
in {module}`TauCeti.RingTheory.RamificationInertia.Inertia`); when $`R / P` is finite, combining
this with {name}`Ideal.finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq` (from
{name}`FiniteField.orderOf_frobeniusAlgHom`) characterizes
$`\operatorname{inertiaDeg}_{\mathbb{Z}}(P) \mid n` via Frobenius congruences on $`R` or, through
the generator reduction {name}`Ideal.forall_pow_sub_mem_iff_of_adjoin_eq_top`, on
$`\mathbb{Z}`-algebra generators. For an infinite Dedekind domain $`R` (e.g. $`\mathcal{O} K`), this
yields the degree-one norm criterion
$`\operatorname{absNorm}(P) = p \iff \forall x,\ x^p - x \in P`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean][ImaginaryQuadraticField]: the source's
lemma characterizing divisibility of the inertia degree of a finite place by power congruences and
the source's lemma characterizing when the residue field size of a quadratic field place equals its
prime via the quadratic character not being minus one.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ImaginaryQuadraticField]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean
-/

public section

namespace Ideal

section InertiaDeg

variable {R : Type*} [CommRing R] {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

/-- *Frobenius-order criterion for inertia degree.* For a maximal ideal {lean}`P` containing a
rational prime {lean}`p` with finite residue field $`R / P`, {lean}`P.inertiaDeg ℤ` divides
{lean}`n` iff $`x^{p^n} = x` in $`R / P` for every $`x : R`. -/
theorem inertiaDeg_dvd_iff_forall_mk_pow_eq [Finite (R ⧸ P)] (hP : (p : R) ∈ P) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  let _ : Algebra (ZMod p) (R ⧸ P) := ZMod.algebra (R ⧸ P) p
  rw [inertiaDeg_eq_finrank_zmod (P := P) (p := p)]
  exact finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq (P := P) (p := p) n

/-- Ideal-membership form of {name}`Ideal.inertiaDeg_dvd_iff_forall_mk_pow_eq`. -/
theorem inertiaDeg_dvd_iff_forall_pow_sub_mem [Finite (R ⧸ P)] (hP : (p : R) ∈ P) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x : R, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    inertiaDeg_dvd_iff_forall_mk_pow_eq hP n

/-- Generator form of {name}`Ideal.inertiaDeg_dvd_iff_forall_pow_sub_mem`: when
{lean}`Algebra.adjoin ℤ s = ⊤`, {lean}`P.inertiaDeg ℤ ∣ n` iff $`x^{p^n} - x \in P` for every
$`x \in s`. -/
theorem inertiaDeg_dvd_iff_of_adjoin_eq_top [Finite (R ⧸ P)] (hP : (p : R) ∈ P) {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x ∈ s, x ^ p ^ n - x ∈ P := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  rw [inertiaDeg_dvd_iff_forall_pow_sub_mem hP, forall_pow_sub_mem_iff_of_adjoin_eq_top hs]

end InertiaDeg

section AbsNorm

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
  {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

/-- *Degree-one norm criterion via Frobenius.* For a maximal ideal {lean}`P` containing a rational
prime {lean}`p` in an infinite Dedekind domain, {lean}`P.absNorm = p` iff $`x^p - x \in P` for every
$`x : R`. -/
theorem absNorm_eq_prime_iff_forall_pow_sub_mem (hP : (p : R) ∈ P) :
    P.absNorm = p ↔ ∀ x : R, x ^ p - x ∈ P := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  let _ : Algebra (ZMod p) (R ⧸ P) := ZMod.algebra (R ⧸ P) p
  by_cases hfin : Finite (R ⧸ P)
  · have _ : Fintype (R ⧸ P) := Fintype.ofFinite _
    have hcard : P.absNorm = p ^ Module.finrank (ZMod p) (R ⧸ P) := by
      rw [absNorm_eq_natCard, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p),
        ZMod.card]
    rw [hcard, Nat.pow_eq_self_iff hp.out.one_lt, ← Nat.dvd_one,
      finrank_zmod_quotient_dvd_iff_forall_pow_sub_mem (P := P) (p := p) 1, pow_one]
  · -- An infinite residue field has norm `0`, and `X ^ p - X` has only finitely many roots in it.
    have _ : Infinite (R ⧸ P) := not_finite_iff_infinite.1 hfin
    let _ : Field (R ⧸ P) := Ideal.Quotient.field P
    rw [absNorm_eq_natCard, Nat.card_eq_zero_of_infinite]
    refine ⟨fun h ↦ absurd h.symm hp.out.ne_zero, fun h ↦ (hfin ?_).elim⟩
    refine Set.finite_univ_iff.1 <|
      (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_X_ne_zero hp.out.one_lt)).subset
        fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 (h x)

/-- Generator form of {name}`Ideal.absNorm_eq_prime_iff_forall_pow_sub_mem`: when
{lean}`Algebra.adjoin ℤ s = ⊤`, {lean}`P.absNorm = p` iff $`x^p - x \in P` for every $`x \in s`. -/
theorem absNorm_eq_prime_iff_of_adjoin_eq_top (hP : (p : R) ∈ P) {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) :
    P.absNorm = p ↔ ∀ x ∈ s, x ^ p - x ∈ P := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  rw [absNorm_eq_prime_iff_forall_pow_sub_mem hP]
  simpa only [pow_one] using forall_pow_sub_mem_iff_of_adjoin_eq_top (P := P) (p := p) hs 1

end AbsNorm

end Ideal
