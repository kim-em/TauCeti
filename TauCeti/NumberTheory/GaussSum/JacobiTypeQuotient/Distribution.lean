/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# The distribution relation of Jacobi-type quotients

Let $`p` be a prime, $`\psi` a nontrivial additive character of $`\mathbb{F}_p` and, for a natural
number $`c`, $`J_c(\chi, \psi) = j_c(\chi, \psi) / j_c(\chi^{-1}, \psi)` with
$`j_c(\chi, \psi) = g(\chi, \psi)^c / g(\chi^c, \psi)` the Jacobi-type quotient of Gauss sums of
{module}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic`, for characters with values in a
field $`L` of characteristic zero.

The quotients satisfy the _distribution relation_ up to roots of unity: if $`\eta` has order $`r`
and $`c` is prime to $`r`, then

  $`\prod_{b < r} J_c(\chi \eta^b, \psi) / J_c(\chi^r, \psi)`

is a root of unity. As $`b` runs below $`r`, the characters $`\chi \eta^b` are the characters whose
$`r`-th power is $`\chi^r`. In the parametrisation of the characters of $`\mathbb{F}_p` by the
$`(p - 1)`-torsion points $`x` of $`\mathbb{Q}/\mathbb{Z}` through a Teichmüller character, this is
the statement that $`\prod_{b \bmod r} J(x + b / r) / J(r x)` is a root of unity, the distribution
relation of the Euler system of Gauss sums. The Davenport–Hasse product formula gives the product
exactly; here only the orders of the quotients at the places of a number field are compared.

The proof first works in a cyclotomic field $`K = \mathbb{Q}(\zeta_{p k})` with $`p - 1 \mid k` and
$`p \nmid k`, which contains the values of all characters of $`\mathbb{F}_p`, and compares orders at
every place of $`K`. Away from $`p` every $`J_c(\chi, \psi)` is a unit. At a prime $`v` above $`p`,
Stickelberger's theorem ({name}`TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient`, in
{module}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic`) gives the order of
$`J_c(\chi, \psi)` as $`m_c(S \chi)` times the order of $`p`, where $`S` is an injective
homomorphism from the characters to $`\mathbb{Q}/\mathbb{Z}` and
$`m_c(x) = \lfloor c \langle x\rangle\rfloor - \lfloor c \langle-x\rangle\rfloor`
({name}`AddCircle.floorDiff`). The distribution relation of $`m_c`
({name}`AddCircle.sum_range_floorDiff_add_nsmul`) makes the order of the quotient zero at $`v`. So
the quotient is a unit of the ring of integers, all of whose complex absolute values are $`1`
({name}`TauCeti.norm_jacobiTypeQuotient`). By Kronecker's theorem
({name}`NumberField.Embeddings.pow_eq_one_of_norm_eq_one`) it is a root of unity. For a general
$`L`, the field $`\mathbb{Q}(\zeta_{p (p - 1)})` embeds into an algebraic closure of $`L`, and every
character of $`\mathbb{F}_p` with values there comes from one with values in
$`\mathbb{Q}(\zeta_{p (p - 1)})` ({name}`AddChar.exists_compAddChar_zmodChar_eq` for the additive
character).

## Main results

* {forward}`TauCeti.isOfFinOrder_prod_jacobiTypeQuotient_div`: the distribution relation; for
  characters with values in any field of characteristic zero, that quotient is a root of unity.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., §6.2 (Stickelberger's theorem)
  and Chapter 15 (the Euler system of Gauss sums).
* K. Rubin, _The main conjecture_, appendix to S. Lang, _Cyclotomic Fields I and II_ (1990).
* H. Davenport and H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen
  Fällen*, J. Reine Angew. Math. 172 (1935), the product formula for Gauss sums.
* The relation is the distribution clause of the source's Jacobi family predicate
  [New.OddPart.IsJacobiFamily][Stickelberger-243], established in the source's existence theorem
  [New.OddPart.exists\_isJacobiFamily][Stickelberger-336], in
  [src/Lib/Cyclotomic/Stickelberger.lean][Stickelberger] of
  grh-lean (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC).

[Stickelberger]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean
[Stickelberger-243]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean#L243
[Stickelberger-336]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean#L336
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open AddChar Finset IsDedekindDomain MulChar NumberField

namespace TauCeti

variable {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K]

variable [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]

/-- Under the hypotheses of {forward}`TauCeti.isOfFinOrder_prod_jacobiTypeQuotient_div`, the
quotient $`\prod_{b < r} J_c(\chi \eta^b, \psi) / J_c(\chi^r, \psi)` has valuation $`1` at every
prime of {lean}`𝓞 K`: its order is $`\sum_{b < r} m_c(S \chi + b S \eta) - m_c(r S \chi) = 0`, as
$`S \eta` has order {lean}`r` in $`\mathbb{Q}/\mathbb{Z}`. -/
private theorem valuation_prod_jacobiTypeQuotient_div_eq_one (hk : p - 1 ∣ k) (hpk : ¬ p ∣ k)
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {c r : ℕ} (hcr : c.Coprime r) (χ : MulChar (ZMod p) K)
    {η : MulChar (ZMod p) K} (hη : orderOf η = r) (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) = 1 := by
  obtain ⟨S, hS, hval⟩ := exists_addCircle_hom_valuation_jacobiTypeQuotient hk hpk v hψ
  have hp0 : IsUnit (v.valuation K (p : K)) := isUnit_iff_ne_zero.mpr
    ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hSη : addOrderOf (S (Additive.ofMul η)) = r := by
    rw [addOrderOf_injective S hS, addOrderOf_ofMul_eq_orderOf, hη]
  have hc : IsUnit ((c : ℤ) : ZMod r) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcr
  simp only [map_div₀, map_prod, hval, ofMul_mul, ofMul_pow, map_add, map_nsmul]
  rw [prod_zpow_eq_zpow_sum_of_isUnit _ hp0, AddCircle.sum_range_floorDiff_add_nsmul hc _ hSη,
    div_self (zpow_ne_zero _ hp0.ne_zero)]

/-- The distribution relation for characters with values in $`K = \mathbb{Q}(\zeta_{p k})`,
$`p - 1 \mid k`, $`p \nmid k`. -/
private theorem isOfFinOrder_prod_jacobiTypeQuotient_div_of_isCyclotomicExtension
    (hk : p - 1 ∣ k) (hpk : ¬ p ∣ k) {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {c r : ℕ}
    (hcr : c.Coprime r) (χ : MulChar (ZMod p) K) {η : MulChar (ZMod p) K} (hη : orderOf η = r) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) := by
  set u := (∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) / jacobiTypeQuotient c (χ ^ r) ψ
  -- `u` has valuation `1` at every finite place, so it is an algebraic integer.
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K u
    fun v ↦ (valuation_prod_jacobiTypeQuotient_div_eq_one hk hpk hψ hcr χ hη v).le
  -- Every complex absolute value of `u` is `1`.
  have hnorm (φ : K →+* ℂ) : ‖φ u‖ = 1 := by
    have hψφ : (φ.toMonoidHom.compAddChar ψ).IsPrimitive :=
      (AddChar.IsPrimitive.of_ne_one hψ).compMulHom_of_isPrimitive φ.injective
    simp only [u, map_div₀, map_prod, norm_div, norm_prod, map_jacobiTypeQuotient,
      norm_jacobiTypeQuotient _ _ hψφ, prod_const_one, div_one]
  obtain ⟨n, hn, hpow⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ
    (hx ▸ RingOfIntegers.isIntegral_coe x) hnorm
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩

omit [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]

/-- The distribution relation for characters with values in an algebraically closed field {lean}`Ω`
of characteristic zero. The cyclotomic field $`\mathbb{Q}(\zeta_{p (p - 1)})` embeds into {lean}`Ω`,
and every character of $`\mathbb{F}_p` with values in {lean}`Ω` comes from one with values in that
field. -/
private theorem isOfFinOrder_prod_jacobiTypeQuotient_div_of_isAlgClosed {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] {ψ : AddChar (ZMod p) Ω} (hψ : ψ ≠ 1) {c r : ℕ}
    (hcr : c.Coprime r) (χ : MulChar (ZMod p) Ω) {η : MulChar (ZMod p) Ω} (hη : orderOf η = r) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
  have : NeZero ((p * (p - 1) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  let F := CyclotomicField (p * (p - 1)) ℚ
  have : IsCyclotomicExtension {p * (p - 1)} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have : NumberField F := inferInstanceAs (NumberField (CyclotomicField (p * (p - 1)) ℚ))
  let σ : F →+* Ω := (IsAlgClosed.lift (R := ℚ) (S := F) (M := Ω)).toRingHom
  have hζ := IsCyclotomicExtension.zeta_spec (p * (p - 1)) ℚ F
  -- Every character with values in `Ω` is a power of the image of a character `ω` of order
  -- `p - 1` with values in `F`.
  obtain ⟨ω, hω⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := p - 1) (by rw [ZMod.card])
    (hζ.pow (NeZero.pos _) rfl)
  have hωσ : orderOf (ω.ringHomComp σ) = Nat.card (ZMod p)ˣ := by
    rw [MulChar.orderOf_ringHomComp σ.injective, hω, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  have hdesc := MulChar.surjective_ringHomComp_of_orderOf_eq_card σ hωσ
  obtain ⟨χ₀, rfl⟩ := hdesc χ
  obtain ⟨η₀, rfl⟩ := hdesc η
  obtain ⟨ζ₀, hζ₀, -, rfl⟩ := exists_compAddChar_zmodChar_eq σ.injective
    ((hζ.pow (NeZero.pos _) (mul_comm p (p - 1))).map_of_injective σ.injective) ψ
  have hψ₀ : AddChar.zmodChar p hζ₀ ≠ 1 := fun h ↦ hψ <| by
    rw [h]
    ext
    simp
  have hη₀ : orderOf η₀ = r := by rwa [← MulChar.orderOf_ringHomComp σ.injective]
  simp only [MulChar.ringHomComp_pow, ← MulChar.ringHomComp_mul, ← map_jacobiTypeQuotient,
    ← map_prod, ← map_div₀]
  have hpk : ¬ p ∣ p - 1 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  exact (Function.Injective.isOfFinOrder_iff (f := σ.toMonoidHom) σ.injective).mpr
    (isOfFinOrder_prod_jacobiTypeQuotient_div_of_isCyclotomicExtension (k := p - 1) dvd_rfl hpk
      hψ₀ hcr χ₀ hη₀)

/-- *The distribution relation for Jacobi-type quotients.* Let {lean}`p` be a prime, {lean}`ψ` a
nontrivial additive character of $`\mathbb{F}_p` with values in a field {lean}`L` of characteristic
zero, and {lean}`c` a natural number. If {lean}`η` is a character of $`\mathbb{F}_p` of order
{lean}`r` and {lean}`c` is prime to {lean}`r`, then for every character {lean}`χ` the quotient
$`\prod_{b < r} J_c(\chi \eta^b, \psi) / J_c(\chi^r, \psi)` is a root of unity. -/
theorem isOfFinOrder_prod_jacobiTypeQuotient_div {L : Type*} [Field L] [CharZero L]
    {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) {c r : ℕ} (hcr : c.Coprime r) (χ : MulChar (ZMod p) L)
    {η : MulChar (ZMod p) L} (hη : orderOf η = r) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) := by
  -- Pass to an algebraic closure of `L`.
  let ι := algebraMap L (AlgebraicClosure L)
  have hψι : ι.toMonoidHom.compAddChar ψ ≠ 1 := fun h ↦ hψ <|
    MonoidHom.compAddChar_injective_right _ ι.injective (h.trans (by ext; simp))
  have h := isOfFinOrder_prod_jacobiTypeQuotient_div_of_isAlgClosed hψι hcr (χ.ringHomComp ι)
    ((MulChar.orderOf_ringHomComp ι.injective η).trans hη)
  rw [← Function.Injective.isOfFinOrder_iff (f := ι.toMonoidHom) ι.injective]
  simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_div₀, map_prod,
    map_jacobiTypeQuotient, MulChar.ringHomComp_mul, ← MulChar.ringHomComp_pow] using h

end TauCeti
