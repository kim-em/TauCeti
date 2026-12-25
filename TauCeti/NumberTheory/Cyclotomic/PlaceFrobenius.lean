/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.ValuationFrobenius
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements at a place and roots of unity

Let a group $`\Gamma` act on a field $`\Omega` by ring automorphisms and let $`A` be a valuation
subring of $`\Omega`. A Frobenius element $`\sigma` for $`q` at $`A`
({name}`ValuationSubring.IsFrob`) raises every $`N`-th root of unity to its $`q`-th power when $`N`
is a unit at $`A`, that is prime to the residue characteristic
({name}`ValuationSubring.IsFrob.smul_eq_pow_of_pow_eq_one`, in
{module}`TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic`). So the cyclotomic
characters take the value $`q` at $`\sigma`, and inertia elements lie in the kernels of the
cyclotomic characters. Being a unit at $`A` is stated as $`\operatorname{valuation}_A(N) = 1`, which
is $`\neg\, \operatorname{ringChar}(\operatorname{ResidueField}(A)) \mid N` by
{name (scope := "TauCeti.RingTheory.Valuation.ResidueCharacteristic")}`ValuationSubring.valuation_natCast_eq_one_iff`.
This reads the results of {module}`TauCeti.NumberTheory.Cyclotomic.ValuationFrobenius`, stated there
for ring automorphisms satisfying a valuation congruence, at the decomposition and inertia groups of
a place.

## Main results

* {forward}`ValuationSubring.IsFrob.coe_modularCyclotomicCharacter_eq`,
  {forward}`ValuationSubring.IsFrob.mem_ker_modularCyclotomicCharacter_iff`,
  {forward}`ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup`:
  $`\chi_N(\sigma) = q \bmod N`, so $`\sigma \in \ker \chi_N` iff {forward_lean}`q ≡ 1 [MOD N]`, and
  $`\chi_N` is trivial on inertia.
* {forward}`ValuationSubring.IsFrob.coe_cyclotomicCharacter_eq`,
  {forward}`ValuationSubring.cyclotomicCharacter_eq_one_of_mem_inertiaGroup`:
  $`\chi_{\mathcal{l}}(\sigma) = q` for $`\mathcal{l}` a unit at $`A`, and $`\chi_{\mathcal{l}}` is
  trivial on inertia.

## Provenance

Adapted from the source's lemma on the mod-$`N` cyclotomic character at a Frobenius element, its
kernel criterion for the mod-$`N` cyclotomic character at a Frobenius element, its triviality of the
mod-$`N` cyclotomic character on inertia, its lemma on the $`\ell`-adic cyclotomic character at a
Frobenius element and its triviality of the $`\ell`-adic cyclotomic character on inertia in
[grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean][DecompositionCyclotomic] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), stated for {name}`ValuationSubring.IsFrob` and proved from the valuation forms in
{module}`TauCeti.NumberTheory.Cyclotomic.ValuationFrobenius`, through the congruence
{name (full := ValuationSubring.IsFrob.valuation_smul_sub_pow_lt_one)}`IsFrob.valuation_smul_sub_pow_lt_one`
of {module}`TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic`.

[DecompositionCyclotomic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {q : ℕ} {σ : Γ}

/-- The valuation congruence of a Frobenius element, for the ring automorphism of {lean}`Ω` that
{lean}`σ` induces: the form of the hypothesis of the lemmas of
{module}`TauCeti.NumberTheory.Cyclotomic.ValuationFrobenius`. -/
private theorem IsFrob.valuation_toRingEquiv_sub_pow_lt_one (h : A.IsFrob Γ q σ) (x : Ω)
    (hx : A.valuation x ≤ 1) : A.valuation (MulSemiringAction.toRingEquiv Γ Ω σ x - x ^ q) < 1 := by
  simpa only [MulSemiringAction.toRingEquiv_apply_apply] using
    IsFrob.valuation_smul_sub_pow_lt_one Γ A h x hx

/-- *The mod {lean}`N` cyclotomic character at a Frobenius element.* If {lean}`σ` is a Frobenius
element for {lean}`q` at {lean}`A` and {lean}`N` is a unit at {lean}`A`, then $`\chi_N(\sigma) = q`
in {lean}`ZMod N`. -/
theorem IsFrob.coe_modularCyclotomicCharacter_eq (h : A.IsFrob Γ q σ) {N : ℕ} [NeZero N]
    (hn : Nat.card (rootsOfUnity N Ω) = N) (hN : A.valuation N = 1) :
    (modularCyclotomicCharacter Ω hn (MulSemiringAction.toRingEquiv Γ Ω σ) : ZMod N) = q :=
  TauCeti.coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one hn hN
    h.valuation_toRingEquiv_sub_pow_lt_one

/-- *The kernel of the mod {lean}`N` cyclotomic character at a Frobenius element.* If {lean}`σ` is a
Frobenius element for {lean}`q` at {lean}`A` and {lean}`N` is a unit at {lean}`A`, then {lean}`σ`
lies in the kernel of $`\chi_N` exactly when {lean}`q ≡ 1 [MOD N]`. -/
theorem IsFrob.mem_ker_modularCyclotomicCharacter_iff (h : A.IsFrob Γ q σ) {N : ℕ} [NeZero N]
    (hn : Nat.card (rootsOfUnity N Ω) = N) (hN : A.valuation N = 1) :
    MulSemiringAction.toRingEquiv Γ Ω σ ∈ (modularCyclotomicCharacter Ω hn).ker ↔
      q ≡ 1 [MOD N] :=
  TauCeti.mem_ker_modularCyclotomicCharacter_iff_of_valuation_sub_pow_lt_one hn hN
    h.valuation_toRingEquiv_sub_pow_lt_one

/-- *The mod {lean}`N` cyclotomic character is trivial on inertia* when {lean}`N` is a unit at
{lean}`A`. -/
theorem modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup (h : σ ∈ A.inertiaGroup Γ)
    {N : ℕ} [NeZero N] (hn : Nat.card (rootsOfUnity N Ω) = N) (hN : A.valuation N = 1) :
    modularCyclotomicCharacter Ω hn (MulSemiringAction.toRingEquiv Γ Ω σ) = 1 :=
  TauCeti.modularCyclotomicCharacter_eq_one_of_valuation_sub_lt_one hn hN fun x hx ↦ by
    simpa only [pow_one] using
      ((A.mem_inertiaGroup_iff Γ).1 h).valuation_toRingEquiv_sub_pow_lt_one x hx

/-- *The $`\mathcal{l}`-adic cyclotomic character at a Frobenius element.* If {lean}`σ` is a
Frobenius element for {lean}`q` at {lean}`A` and the prime $`\mathcal{l}` is a unit at {lean}`A`,
then $`\chi_{\mathcal{l}}(\sigma) = q` in $`\mathbb{Z}_{\mathcal{l}}`. -/
theorem IsFrob.coe_cyclotomicCharacter_eq (h : A.IsFrob Γ q σ) {l : ℕ} [Fact l.Prime]
    [∀ i, HasEnoughRootsOfUnity Ω (l ^ i)] (hl : A.valuation l = 1) :
    (cyclotomicCharacter Ω l (MulSemiringAction.toRingEquiv Γ Ω σ) : ℤ_[l]) = q :=
  TauCeti.coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one hl
    h.valuation_toRingEquiv_sub_pow_lt_one

/-- *The $`\mathcal{l}`-adic cyclotomic character is trivial on inertia* when the prime
$`\mathcal{l}` is a unit at {lean}`A`. -/
theorem cyclotomicCharacter_eq_one_of_mem_inertiaGroup (h : σ ∈ A.inertiaGroup Γ) {l : ℕ}
    [Fact l.Prime] (hl : A.valuation l = 1) :
    cyclotomicCharacter Ω l (MulSemiringAction.toRingEquiv Γ Ω σ) = 1 :=
  TauCeti.cyclotomicCharacter_eq_one_of_valuation_sub_lt_one hl fun x hx ↦ by
    simpa only [pow_one] using
      ((A.mem_inertiaGroup_iff Γ).1 h).valuation_toRingEquiv_sub_pow_lt_one x hx

end ValuationSubring
