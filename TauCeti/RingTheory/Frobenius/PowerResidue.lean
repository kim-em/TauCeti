/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.GroupTheory.GroupAction.Closure
import Mathlib.RingTheory.IntegralDomain
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements on $`n`-th roots: the power residue criterion

Let $`S/R` be an extension of commutative rings with $`S` a domain, $`Q` a prime of $`S`, and
$`\varphi` an arithmetic Frobenius at $`Q`, so that $`\varphi(y) \equiv y^q \pmod{Q}` with
$`q = \#(R / Q \cap R)`. Suppose $`R` contains an element $`\zeta` that is a primitive $`n`-th root
of unity in $`S`, with $`n \notin Q`. If $`x \in S` is an $`n`-th root of $`a \in R` and
$`a \notin Q`, then

$`\varphi(x) = x \iff a \text{ is an } n\text{-th power modulo } Q \cap R`

({forward}`AlgHom.IsArithFrobAt.apply_eq_self_iff`). This is the Frobenius description of the
$`n`-th power residue symbol: $`\varphi x = \xi x` for the $`n`-th root of unity
$`\xi \equiv a^{(q - 1) / n}`, and $`\xi` is trivial exactly when $`a` is an $`n`-th power in the
residue field.

For a family of Frobenius elements $`\sigma i` at primes $`Q i`, the subgroup they generate fixes
$`x` exactly when $`a` is an $`n`-th power modulo every $`Q i \cap R`
({forward}`IsArithFrobAt.forall_mem_closure_smul_eq_self_iff`). This is the form in which Kummer
theory detects, through Frobenius elements, whether an $`n`-th root of $`a` lies in a given
subfield.

At $`n = 2` over $`\mathbb{Z}` the value $`\xi = \pm1` is the Legendre symbol, which is
{name (scope := "TauCeti.NumberTheory.LegendreSymbol.Frobenius")}`AlgHom.IsArithFrobAt.apply_sqrt`.

## Main results

* {forward}`Ideal.exists_pow_eq_mk_iff_pow_sub_one_mem`: Euler's criterion in a finite residue
  domain $`R / P` with $`n \mid \#(R / P) - 1`: the class of $`a \notin P` is an $`n`-th power
  exactly when $`a^{(\#(R / P) - 1) / n} \equiv 1 \pmod{P}`.
* {forward}`AlgHom.IsArithFrobAt.dvd_card_sub_one`: $`n \mid q - 1` when $`R` contains a primitive
  $`n`-th root of unity of $`S` and $`n \notin Q`.
* {forward}`AlgHom.IsArithFrobAt.sub_pow_mul_mem`:
  $`\varphi(x) \equiv a^{(q - 1) / n} \cdot x(\operatorname{mod}(Q))` for $`x^n = a`.
* {forward}`AlgHom.IsArithFrobAt.apply_eq_self_iff`, {forward}`IsArithFrobAt.smul_eq_self_iff`: a
  Frobenius fixes an $`n`-th root of $`a` exactly when $`a` is an $`n`-th power modulo $`Q \cap R`.
* {forward}`IsArithFrobAt.forall_mem_closure_smul_eq_self_iff`: the same for the subgroup generated
  by a family of Frobenius elements.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter V, §3 (the $`n`-th power residue symbol).
* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, proof of Lemma 6.3.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- *Euler's criterion in a finite residue domain.* Let {lean}`P` be a prime of {lean}`R` with
finite quotient and $`n \mid \#(R / P) - 1`. For $`a \notin P`, the class of {lean}`a` is an
{lean}`n`-th power in $`R / P` exactly when $`a^{(\#(R / P) - 1) / n} \equiv 1 \pmod{P}`. -/
theorem exists_pow_eq_mk_iff_pow_sub_one_mem {P : Ideal R} [P.IsPrime] [Finite (R ⧸ P)] {n : ℕ}
    (hdvd : n ∣ Nat.card (R ⧸ P) - 1) {a : R} (ha : a ∉ P) :
    (∃ b : R ⧸ P, b ^ n = Ideal.Quotient.mk P a) ↔
      a ^ ((Nat.card (R ⧸ P) - 1) / n) - 1 ∈ P := by
  have : P.IsMaximal := Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain (R ⧸ P))
  let := Ideal.Quotient.field P
  have ha' : Ideal.Quotient.mk P a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd ha',
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]

end Ideal

namespace AlgHom.IsArithFrobAt

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {φ : S →ₐ[R] S} {Q : Ideal S}

/-- If {lean}`R` contains an element that is a primitive {lean}`n`-th root of unity in the domain
{lean}`S` and $`n \notin Q`, then {lean}`n` divides $`q - 1`, where $`q = \#(R / Q \cap R)` is the
exponent of a Frobenius at {lean}`Q`. -/
theorem dvd_card_sub_one [IsDomain S] (H : φ.IsArithFrobAt Q) {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot (algebraMap R S ζ) n) (hn : (n : S) ∉ Q) :
    n ∣ Nat.card (R ⧸ Q.under R) - 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  -- The Frobenius fixes the root of unity and raises it to its `q`-th power.
  have h := H.apply_of_pow_eq_one hζ.pow_eq_one hn
  rw [AlgHom.commutes] at h
  apply hζ.dvd_of_pow_eq_one
  refine mul_right_cancel₀ (hζ.ne_zero hn0) ?_
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel H.card_pos, ← h]

/-- *The power residue congruence.* If $`x^n = a` with $`a \in R` and $`n \mid q - 1`, where
$`q = \#(R / Q \cap R)`, then a Frobenius at {lean}`Q` multiplies {lean}`x` by $`a^{(q - 1) / n}`
modulo {lean}`Q`. -/
theorem sub_pow_mul_mem (H : φ.IsArithFrobAt Q) {n : ℕ}
    (hdvd : n ∣ Nat.card (R ⧸ Q.under R) - 1) {x : S} {a : R}
    (hx : x ^ n = algebraMap R S a) :
    φ x - algebraMap R S (a ^ ((Nat.card (R ⧸ Q.under R) - 1) / n)) * x ∈ Q := by
  have h := H x
  rwa [← Nat.sub_add_cancel H.card_pos, pow_succ, ← Nat.mul_div_cancel' hdvd, pow_mul, hx,
    ← map_pow] at h

/-- *A Frobenius fixes an {lean}`n`-th root exactly at an {lean}`n`-th power residue.* Let {lean}`S`
be a domain, {lean}`Q` a prime of {lean}`S`, and {lean}`φ` an arithmetic Frobenius at {lean}`Q`.
Suppose that $`\zeta \in R` is a primitive {lean}`n`-th root of unity in {lean}`S` and that
$`n \notin Q`. If $`x^n = a` with $`a \in R` and $`a \notin Q`, then {lean}`φ x = x` exactly when
the class of {lean}`a` is an {lean}`n`-th power in $`R / Q \cap R`. -/
theorem apply_eq_self_iff [IsDomain S] [Q.IsPrime] (H : φ.IsArithFrobAt Q) {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot (algebraMap R S ζ) n) (hn : (n : S) ∉ Q) {x : S} {a : R}
    (hx : x ^ n = algebraMap R S a) (ha : algebraMap R S a ∉ Q) :
    φ x = x ↔ ∃ b : R ⧸ Q.under R, b ^ n = Ideal.Quotient.mk _ a := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have hdvd := H.dvd_card_sub_one hζ hn
  have := H.finite_quotient
  have hcong := H.sub_pow_mul_mem hdvd hx
  have hxQ : x ∉ Q := fun h ↦ ha (hx ▸ Q.pow_mem_of_mem h n (Nat.pos_of_ne_zero hn0))
  rw [Ideal.exists_pow_eq_mk_iff_pow_sub_one_mem hdvd (by rwa [Ideal.mem_comap]),
    Ideal.mem_comap, map_sub, map_one]
  constructor
  · intro h
    rw [h] at hcong
    have : (1 - algebraMap R S (a ^ ((Nat.card (R ⧸ Q.under R) - 1) / n))) * x ∈ Q := by
      rwa [sub_mul, one_mul]
    rw [← neg_sub, neg_mem_iff]
    exact (Ideal.IsPrime.mem_or_mem ‹_› this).resolve_right hxQ
  · intro h
    -- `φ x` is an `n`-th root of `a`, hence `ζ ^ i * x` for some `i`.
    have hroot : φ x ∈ Polynomial.nthRoots n (algebraMap R S a) := by
      rw [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn0), ← map_pow, hx, AlgHom.commutes]
    rw [hζ.nthRoots_eq hx, Multiset.mem_map] at hroot
    obtain ⟨i, -, hi⟩ := hroot
    -- Modulo `Q`, `ζ ^ i * x ≡ a ^ ((q - 1) / n) * x ≡ x`, so `ζ ^ i ≡ 1` and hence `ζ ^ i = 1`.
    have hmem : (algebraMap R S ζ ^ i - 1) * x ∈ Q := by
      have := Q.add_mem hcong (Q.mul_mem_right x h)
      rw [← hi] at this
      convert this using 1
      ring
    have h1 := TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem hn
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
      ((Ideal.IsPrime.mem_or_mem ‹_› hmem).resolve_right hxQ)
    rw [← hi, h1, one_mul]

end AlgHom.IsArithFrobAt

namespace IsArithFrobAt

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S]
  {n : ℕ} {ζ : R} {x : S} {a : R}

/-- *A Frobenius element fixes an {lean}`n`-th root exactly at an {lean}`n`-th power residue*,
action form of {name}`AlgHom.IsArithFrobAt.apply_eq_self_iff`. -/
theorem smul_eq_self_iff [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S}
    [Q.IsPrime] {σ : G} (H : IsArithFrobAt R σ Q)
    (hζ : IsPrimitiveRoot (algebraMap R S ζ) n) (hn : (n : S) ∉ Q)
    (hx : x ^ n = algebraMap R S a) (ha : algebraMap R S a ∉ Q) :
    σ • x = x ↔ ∃ b : R ⧸ Q.under R, b ^ n = Ideal.Quotient.mk _ a :=
  AlgHom.IsArithFrobAt.apply_eq_self_iff H hζ hn hx ha

/-- *The subgroup generated by Frobenius elements fixes an {lean}`n`-th root exactly at common
{lean}`n`-th power residues.* Let $`\sigma i` be an arithmetic Frobenius at the prime $`Q i` for
every $`i`. If $`x^n = a`, with {lean}`n` and {lean}`a` outside every $`Q i` and {lean}`R`
containing a primitive {lean}`n`-th root of unity of {lean}`S`, then the subgroup generated by the
$`\sigma i` fixes {lean}`x` exactly when {lean}`a` is an {lean}`n`-th power modulo every
$`Q i \cap R`. -/
theorem forall_mem_closure_smul_eq_self_iff [Group G] [MulSemiringAction G S]
    [SMulCommClass G R S] {ι : Type*} {σ : ι → G} {Q : ι → Ideal S} [∀ i, (Q i).IsPrime]
    (H : ∀ i, IsArithFrobAt R (σ i) (Q i))
    (hζ : IsPrimitiveRoot (algebraMap R S ζ) n) (hn : ∀ i, (n : S) ∉ Q i)
    (hx : x ^ n = algebraMap R S a) (ha : ∀ i, algebraMap R S a ∉ Q i) :
    (∀ g ∈ Subgroup.closure (Set.range σ), g • x = x) ↔
      ∀ i, ∃ b : R ⧸ (Q i).under R, b ^ n = Ideal.Quotient.mk _ a := by
  rw [TauCeti.forall_mem_closure_smul_eq_self_iff, Set.forall_mem_range]
  exact forall_congr' fun i ↦ (H i).smul_eq_self_iff hζ (hn i) hx (ha i)

end IsArithFrobAt
