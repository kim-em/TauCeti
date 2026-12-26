/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.RingTheory.Valuation.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# Tame generators of inertia at a place of $`\Omega`

Let $`R` be a Dedekind domain with fraction field $`K` (for example $`\mathcal{O} K` for a number
field $`K`, or a henselian discrete valuation ring), $`K \subseteq \Omega` a field extension, $`v` a
height-one prime of $`R` and $`A` a valuation subring of $`\Omega` (a place of $`\Omega`), with
inertia group $`I_A \le \operatorname{Gal}(\Omega/K)`. An element $`\gamma` of $`I_A` is a _tame
generator_ at $`A` above $`v`
({forward}`ValuationSubring.IsTameGeneratorAt` of $`A`, $`v` and $`\gamma`) if for every $`n`
prime to the residue characteristic of $`v`, that is $`(n : R) \notin v`, there are a uniformiser
$`\pi \in K` at $`v` and $`y \in \Omega` with $`y^n = \pi` such that $`\gamma y / y` is a primitive
$`n`-th root of unity. The uniformiser and the root may depend on $`n`, and the primitive root is
not prescribed.

## Main definitions

* {forward}`ValuationSubring.IsTameGeneratorAt` of $`A`, $`v` and $`\gamma`: $`\gamma` is a tame
  generator of inertia at $`A` above $`v`.
  {forward}`ValuationSubring.isTameGeneratorAt_iff` unfolds it into its two conditions.

## Main results

* {forward}`ValuationSubring.IsCenteredAt.isTameGeneratorAt_iff`: for $`A` centred at $`v` (for
  number fields,
  {name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over")}`ValuationSubring.LiesOver`
  for $`A` and $`v`), the predicate with the condition on $`n` read at $`A`
  ($`\operatorname{valuation}_A(n) = 1`).
* {forward}`ValuationSubring.IsTameGeneratorAt.exists_root_apply_ne_self`: for $`n \ge 2` prime to
  $`v`, a tame generator moves an $`n`-th root of a uniformiser of $`K` at $`v`.
* {forward}`ValuationSubring.IsTameGeneratorAt.ne_one`,
  {forward}`ValuationSubring.not_isTameGeneratorAt_one`: a tame generator is not the identity.
* {forward}`ValuationSubring.IsTameGeneratorAt.inv`,
  {forward}`ValuationSubring.isTameGeneratorAt_inv_iff`: tame generators are stable under inversion.

## Implementation notes

The place $`v` is a parameter, not read off $`A`: the predicate makes sense for any $`A`, and the
consumers assume $`A` is centred at $`v` ($`A` lies over $`v` for number fields). Being prime to the
residue characteristic is $`(n : R) \notin v`, which for $`A` centred at $`v` is
{name}`ValuationSubring.valuation` of $`A` equal to $`1` at $`n`
({name}`ValuationSubring.IsCenteredAt.valuation_natCast_eq_one_iff`); it excludes $`n = 0`. A
uniformiser at $`v` is $`\operatorname{valuation}_{v,K}(\pi) = \exp(-1)`, which for a number field
and $`A` over $`v` is irreducibility in $`A \cap K`
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over")}`ValuationSubring.LiesOver.irreducible_iff`).
This is the convention of Tau Ceti's place API. Inertia membership is stated in
$`\operatorname{Gal}(\Omega/K)`, as in
{name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above")}`TauCeti.GaloisRep.inertiaAbove`,
so a tame generator at $`A` over $`v \in T` lies in $`I_T`
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above")}`TauCeti.GaloisRep.map_inertiaSubgroup_subset_inertiaAbove`).
Tame generators are used to prescribe the value of a tamely ramified character on inertia. The
definition makes sense for any extension $`\Omega` of $`K`; tame generators need not exist for a
general $`\Omega`. Their existence when $`\Omega` is an algebraic closure of $`K` and $`A` lies over
$`v` (via the transitivity of inertia on the roots of $`X^n - \pi`) is not proved here.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps locaux_] (_Local Fields_), Chapter IV, §2, for tame
  inertia.
* J. Neukirch, _Algebraic Number Theory_, Grundlehren *322*, Springer, 1999, Chapter II, §9,
  for tamely ramified extensions.

## Provenance

The predicate follows the source's tame-generator predicate
([src/Lib/ClassField/Local/ArtinMap.lean][ArtinMap]) in grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). *Adapted, not copied*: it is stated with Mathlib's {name}`ValuationSubring.inertiaSubgroup`,
the $`v`-adic valuation of a {name (full := IsDedekindDomain.HeightOneSpectrum)}`HeightOneSpectrum`
and an element of $`\operatorname{Gal}(\Omega/K)`, for any field extension $`\Omega` of $`K`.

[ArtinMap]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Local/ArtinMap.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain

namespace ValuationSubring

variable {R K Ω : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum R)

/-- *A tame generator of inertia at a place of {lean}`Ω`.* The element {lean}`γ` of
$`\operatorname{Gal}(\Omega/K)` lies in the inertia group of {lean}`A`, and for every $`n` prime to
the residue characteristic of {lean}`v` there are a uniformiser $`\pi \in K` at {lean}`v` and
$`y \in \Omega` with $`y^n = \pi` such that $`\gamma y / y` is a primitive $`n`-th root of unity. It
is meant for {lean}`A` lying over {lean}`v`
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over")}`ValuationSubring.LiesOver`),
which the results below assume where they need it. -/
@[mk_iff]
structure IsTameGeneratorAt (γ : Ω ≃ₐ[K] Ω) : Prop where
  /-- {lean}`γ` lies in the inertia group of {lean}`A`, read in $`\operatorname{Gal}(\Omega/K)`. -/
  mem_inertia : γ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype
  /-- For {lean}`n` prime to {lean}`v`, {lean}`γ` multiplies an {lean}`n`-th root of a uniformiser
  at {lean}`v` by a primitive {lean}`n`-th root of unity. -/
  exists_root (n : ℕ) : (n : R) ∉ v.asIdeal → ∃ π : K,
    v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ y / y) n

namespace IsTameGeneratorAt

variable {A v} {γ : Ω ≃ₐ[K] Ω}

/-- *A tame generator moves roots of uniformisers.* For $`n \ge 2` prime to {lean}`v`, a tame
generator moves some {lean}`n`-th root of a uniformiser of {lean}`K` at {lean}`v`. -/
theorem exists_root_apply_ne_self (h : A.IsTameGeneratorAt v γ) {n : ℕ}
    (hn : (n : R) ∉ v.asIdeal) (hn1 : 1 < n) : ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
      ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ γ y ≠ y := by
  obtain ⟨π, hπ, y, hy, hprim⟩ := h.exists_root n hn
  have hy0 : y ≠ 0 := (div_ne_zero_iff.mp (hprim.ne_zero (by omega))).2
  exact ⟨π, hπ, y, hy, fun hγ ↦ hprim.ne_one hn1 (by rw [hγ, div_self hy0])⟩

/-- *A tame generator is not the identity.* -/
theorem ne_one (h : A.IsTameGeneratorAt v γ) : γ ≠ 1 := by
  have h23 : ((2 : ℕ) : R) ∉ v.asIdeal ∨ ((3 : ℕ) : R) ∉ v.asIdeal := by
    by_contra! hc
    have := v.isPrime
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (by decide : Nat.Coprime 2 3).cast hc.1 hc.2
  rintro rfl
  rcases h23 with h2 | h3
  · obtain ⟨_, _, y, _, hy⟩ := h.exists_root_apply_ne_self h2 one_lt_two
    exact hy (AlgEquiv.one_apply y)
  · obtain ⟨_, _, y, _, hy⟩ := h.exists_root_apply_ne_self h3 (by norm_num)
    exact hy (AlgEquiv.one_apply y)

/-- The inverse of a tame generator is a tame generator. -/
theorem inv (h : A.IsTameGeneratorAt v γ) : A.IsTameGeneratorAt v γ⁻¹ where
  mem_inertia := inv_mem h.mem_inertia
  exists_root n hn := by
    obtain ⟨π, hπ, y, hy, hprim⟩ := h.exists_root n hn
    refine ⟨π, hπ, γ y, by rw [← map_pow, hy, AlgEquiv.commutes], ?_⟩
    simpa only [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, inv_div] using hprim.inv

end IsTameGeneratorAt

/-- $`\gamma^{-1}` is a tame generator exactly when {lean}`γ` is. -/
@[simp]
theorem isTameGeneratorAt_inv_iff {γ : Ω ≃ₐ[K] Ω} :
    A.IsTameGeneratorAt v γ⁻¹ ↔ A.IsTameGeneratorAt v γ :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv, IsTameGeneratorAt.inv⟩

/-- The identity is not a tame generator. -/
@[simp]
theorem not_isTameGeneratorAt_one : ¬ A.IsTameGeneratorAt v (1 : Ω ≃ₐ[K] Ω) :=
  fun h ↦ h.ne_one rfl

/-- For {lean}`A` centred at {lean}`v`, {lean}`γ` is a tame generator exactly when it lies in the
inertia group of {lean}`A` and, for every $`n` with {name}`ValuationSubring.valuation` of $`A` equal
to $`1` at $`n`, it multiplies an $`n`-th root of a uniformiser at {lean}`v` by a primitive $`n`-th
root of unity. -/
theorem IsCenteredAt.isTameGeneratorAt_iff [Algebra R Ω] {A : ValuationSubring Ω}
    {v : HeightOneSpectrum R} (hA : A.IsCenteredAt v.asIdeal) {γ : Ω ≃ₐ[K] Ω} :
    A.IsTameGeneratorAt v γ ↔
      γ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype ∧
        ∀ n : ℕ, A.valuation (n : Ω) = 1 → ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
          ∃ y : Ω, y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ y / y) n :=
  ⟨fun h ↦ ⟨h.mem_inertia, fun n hn ↦ h.exists_root n ((hA.valuation_natCast_eq_one_iff n).mp hn)⟩,
    fun h ↦ ⟨h.1, fun n hn ↦ h.2 n ((hA.valuation_natCast_eq_one_iff n).mpr hn)⟩⟩

end ValuationSubring
