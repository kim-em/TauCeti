/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ideal.ProductDvd

import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Multiset.Fintype
import TauCeti.RingTheory.Spectrum.Prime.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local ideal-product divisibility in products of valuation rings

This file lifts {module}`TauCeti.RingTheory.Valuation.Ideal.ProductDvd` to products $`\prod_i V_i`
of cancellative commutative semirings with total divisibility. Given ring homomorphism $`\beta` from
$`T` to $`\prod_i V_i`, $`\prod_{l \in s} q(l) \le \alpha`, and a non-unit $`z` with
{forward_lean}`z ^ (∑ l ∈ s, e l + 1) ∣ β r` for all $`r \in \alpha`,
{name}`RingHom.exists_mem_forall_pow_dvd` picks $`\tau i \in s` at each non-unit coordinate $`i`
(and reuses a default index from a non-unit coordinate at every unit coordinate), and the indicator
idempotents $`\varepsilon(l, i) = \text{if } \tau(i) = l \text{ then } 1 \text{ else } 0` sum to
$`1`. Any proper ideal $`m \ne \top` avoids some $`\varepsilon l`, giving
$`z^{e(l)} \mid \varepsilon(l) \cdot \beta(r)` for all $`r \in q l`.

## Main results

* {forward}`RingHom.exists_mem_isIdempotentElem_notMem_forall_pow_dvd_mul`: general
  {name}`Finset`/exponent form.
* {forward}`RingHom.exists_mem_isIdempotentElem_notMem_forall_dvd_mul`: unit-exponent
  specialization.
* {forward}`RingHom.exists_mem_isIdempotentElem_notMem_span_mul_map_le`: ideal-extension
  formulation.
* {forward}`RingHom.exists_mem_multiset_isIdempotentElem_notMem_forall_dvd_mul`:
  {name}`Multiset`-indexed form.
* {forward}`Ideal.exists_primeSpectrum_pi_forall_dvd_mul_of_isNoetherianRing`: uniform Noetherian
  bound.
* {forward}`Ideal.exists_primeSpectrum_pi_le_ker_comp_of_isNoetherianRing`: homomorphism-kernel
  form.

## Provenance

Adapted and generalized from the source's lemma that some indicator element avoids a maximal ideal,
the source's lemma that a map vanishes under divisibility with a unit indicator, and the source's
local Frobenius-power cancellation lemma in src/Lib/PadicComparison/CrystallineFrobenius.lean of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace RingHom

variable {T J ι : Type*} {V : ι → Type*} [CommSemiring T] [∀ i, CommSemiring (V i)]
  [∀ i, IsCancelMulZero (V i)] [∀ i, PreValuationRing (V i)]

/-- If {lean}`β : T →+* ∀ i, V i` maps into a product of cancellative commutative semirings with
total divisibility, {lean}`∏ l ∈ s, q l ≤ α`, {lean}`z` is a non-unit, and
$`z^{\sum_{l \in s} e(l) + 1} \mid \beta(r)` for all $`r \in \alpha`, then for every proper ideal
$`m \ne \top` of {lean}`∀ i, V i`, there exist $`l \in s` and an idempotent $`\varepsilon \notin m`
such that $`z^{e(l)} \mid \varepsilon \cdot \beta(r)` for all $`r \in q l`. -/
theorem exists_mem_isIdempotentElem_notMem_forall_pow_dvd_mul (β : T →+* ∀ i, V i)
    {s : Finset J} {α : Ideal T} {q : J → Ideal T} (hq : ∏ l ∈ s, q l ≤ α)
    {z : ∀ i, V i} (hz : ¬IsUnit z) (e : J → ℕ)
    (hα : ∀ r ∈ α, z ^ (∑ l ∈ s, e l + 1) ∣ β r) {m : Ideal (∀ i, V i)} (hm : m ≠ ⊤) :
    ∃ l ∈ s, ∃ ε : ∀ i, V i,
      IsIdempotentElem ε ∧ ε ∉ m ∧ ∀ r ∈ q l, z ^ e l ∣ ε * β r := by
  classical
  have ⟨i₀, hi₀⟩ : ∃ i, ¬IsUnit (z i) := by simpa [Pi.isUnit_iff] using hz
  have hcoord_nonunit (i : ι) (hi : ¬IsUnit (z i)) : ∃ l ∈ s, ∀ r ∈ q l, z i ^ e l ∣ β r i := by
    refine ((Pi.evalRingHom V i).comp β).exists_mem_forall_pow_dvd hq hi e fun r hr ↦ ?_
    simpa [Pi.pow_apply] using pi_dvd_iff.mp (hα r hr) i
  obtain ⟨l₀, hl₀_mem, -⟩ := hcoord_nonunit i₀ hi₀
  have hcoord (i : ι) : ∃ l ∈ s, ∀ r ∈ q l, z i ^ e l ∣ β r i := by
    by_cases hi : IsUnit (z i)
    · exact ⟨l₀, hl₀_mem, fun r _ ↦ (hi.pow _).dvd⟩
    · exact hcoord_nonunit i hi
  choose τ hτ_mem hτ_dvd using hcoord
  let ε (l : J) : ∀ i, V i := fun i ↦ if τ i = l then 1 else 0
  have hε_sum : ∑ l ∈ s, ε l = 1 := by
    funext i
    simp [ε, hτ_mem i]
  have h_not_all : ∃ l ∈ s, ε l ∉ m := by
    by_contra! hall
    exact hm (Ideal.eq_top_of_isUnit_mem m (hε_sum ▸ m.sum_mem hall) isUnit_one)
  obtain ⟨l, hl_mem, hl_notMem⟩ := h_not_all
  refine ⟨l, hl_mem, ε l, ?_, hl_notMem, fun r hr ↦ pi_dvd_iff.mpr fun i ↦ ?_⟩
  · funext i
    by_cases hi : τ i = l <;> simp [ε, hi]
  · by_cases hi : τ i = l
    · simpa [ε, hi] using hτ_dvd i r (hi ▸ hr)
    · simp [ε, hi]

/-- Unit-exponent specialization of
{name}`RingHom.exists_mem_isIdempotentElem_notMem_forall_pow_dvd_mul`. -/
theorem exists_mem_isIdempotentElem_notMem_forall_dvd_mul (β : T →+* ∀ i, V i)
    {s : Finset J} {α : Ideal T} {q : J → Ideal T} (hq : ∏ l ∈ s, q l ≤ α)
    {z : ∀ i, V i} (hz : ¬IsUnit z) (hα : ∀ r ∈ α, z ^ (s.card + 1) ∣ β r)
    {m : Ideal (∀ i, V i)} (hm : m ≠ ⊤) :
    ∃ l ∈ s, ∃ ε : ∀ i, V i, IsIdempotentElem ε ∧ ε ∉ m ∧ ∀ r ∈ q l, z ∣ ε * β r := by
  simpa using β.exists_mem_isIdempotentElem_notMem_forall_pow_dvd_mul hq hz (fun _ ↦ 1)
    (by simpa using hα) hm

/-- Ideal-extension form of {name}`RingHom.exists_mem_isIdempotentElem_notMem_forall_pow_dvd_mul`:
if {lean}`α.map β ≤ Ideal.span {z ^ (∑ l ∈ s, e l + 1)}`, then for every proper ideal $`m \ne \top`
there exist $`l \in s` and an idempotent $`\varepsilon \notin m` with
$`\operatorname{span}\{\varepsilon\} \cdot \operatorname{map}(\beta, q(l)) \le \operatorname{span}\{z^{e(l)}\}`.
-/
theorem exists_mem_isIdempotentElem_notMem_span_mul_map_le (β : T →+* ∀ i, V i)
    {s : Finset J} {α : Ideal T} {q : J → Ideal T} (hq : ∏ l ∈ s, q l ≤ α)
    {z : ∀ i, V i} (hz : ¬IsUnit z) (e : J → ℕ)
    (hα : α.map β ≤ Ideal.span {z ^ (∑ l ∈ s, e l + 1)}) {m : Ideal (∀ i, V i)} (hm : m ≠ ⊤) :
    ∃ l ∈ s, ∃ ε : ∀ i, V i,
      IsIdempotentElem ε ∧ ε ∉ m ∧ Ideal.span {ε} * (q l).map β ≤ Ideal.span {z ^ e l} := by
  have hα' : ∀ r ∈ α, z ^ (∑ l ∈ s, e l + 1) ∣ β r := fun r hr ↦
    Ideal.mem_span_singleton.mp (hα (Ideal.mem_map_of_mem β hr))
  obtain ⟨l, hl, ε, hε_idem, hε_notMem, hdvd⟩ :=
    β.exists_mem_isIdempotentElem_notMem_forall_pow_dvd_mul hq hz e hα' hm
  refine ⟨l, hl, ε, hε_idem, hε_notMem, ?_⟩
  rw [Ideal.map, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, rfl, _, ⟨r, hr, rfl⟩, rfl⟩
  exact Ideal.mem_span_singleton.mpr (hdvd r hr)

/-- {name}`Multiset`-indexed version of
{name}`RingHom.exists_mem_isIdempotentElem_notMem_forall_dvd_mul`. -/
theorem exists_mem_multiset_isIdempotentElem_notMem_forall_dvd_mul (β : T →+* ∀ i, V i)
    {Z : Multiset (Ideal T)} {α : Ideal T} (hZ : Z.prod ≤ α)
    {z : ∀ i, V i} (hz : ¬IsUnit z) (hα : ∀ r ∈ α, z ^ (Z.card + 1) ∣ β r)
    {m : Ideal (∀ i, V i)} (hm : m ≠ ⊤) :
    ∃ q ∈ Z, ∃ ε : ∀ i, V i, IsIdempotentElem ε ∧ ε ∉ m ∧ ∀ r ∈ q, z ∣ ε * β r := by
  classical
  rw [Multiset.prod_eq_prod_coe] at hZ
  rw [← Multiset.card_coe, ← Finset.card_univ] at hα
  obtain ⟨i, -, ε, hε_idem, hε_notMem, hdvd⟩ :=
    β.exists_mem_isIdempotentElem_notMem_forall_dvd_mul hZ hz hα hm
  exact ⟨i.fst, Multiset.coe_mem, ε, hε_idem, hε_notMem, hdvd⟩

end RingHom

namespace Ideal

/-- Uniform local prime-divisibility bound for maps from a Noetherian ring into arbitrary products
of valuation rings: for any ideal {lean}`α` of a Noetherian ring {lean}`T`, there is a finite
multiset $`Z` of primes above {lean}`α` such that for every ring homomorphism $`\beta` from $`T` to
$`\prod_i V_i` into a product of cancellative commutative semirings with total divisibility, every
non-unit $`z` with $`z^{\operatorname{card}(Z) + 1} \mid \beta(\alpha)`, and every proper ideal
$`m \ne \top`, there exist $`p \in Z` and an idempotent $`\varepsilon \notin m` such that
$`z \mid \varepsilon \cdot \beta(r)` for all $`r \in \operatorname{asIdeal}(p)`. -/
theorem exists_primeSpectrum_pi_forall_dvd_mul_of_isNoetherianRing {T : Type*} [CommRing T]
    [IsNoetherianRing T] (α : Ideal T) :
    ∃ Z : Multiset (PrimeSpectrum T),
      (∀ p ∈ Z, α ≤ p.asIdeal) ∧
      ∀ {ι : Type*} {V : ι → Type*} [∀ i, CommSemiring (V i)] [∀ i, IsCancelMulZero (V i)]
        [∀ i, PreValuationRing (V i)] (β : T →+* ∀ i, V i) {z : ∀ i, V i},
        ¬IsUnit z → (∀ r ∈ α, z ^ (Z.card + 1) ∣ β r) →
        ∀ {m : Ideal (∀ i, V i)}, m ≠ ⊤ →
        ∃ p ∈ Z, ∃ ε : ∀ i, V i,
          IsIdempotentElem ε ∧ ε ∉ m ∧ ∀ r ∈ p.asIdeal, z ∣ ε * β r := by
  obtain ⟨Z, hle, hprod⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le_and_le T α
  refine ⟨Z, hle, fun β z hz hα m hm ↦ ?_⟩
  obtain ⟨q, hq, ε, hε_idem, hε_notMem, hdvd⟩ :=
    β.exists_mem_multiset_isIdempotentElem_notMem_forall_dvd_mul hprod hz (by simpa using hα) hm
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
  exact ⟨p, hp, ε, hε_idem, hε_notMem, hdvd⟩

/-- Homomorphism-kernel form of
{name}`Ideal.exists_primeSpectrum_pi_forall_dvd_mul_of_isNoetherianRing`: every ring homomorphism
$`\rho` from $`\prod_i V_i` to $`D` inverting $`\varepsilon` and killing $`z` satisfies
$`\operatorname{asIdeal}(p) \le \ker(\rho \circ \beta)`. -/
theorem exists_primeSpectrum_pi_le_ker_comp_of_isNoetherianRing {T : Type*} [CommRing T]
    [IsNoetherianRing T] (α : Ideal T) :
    ∃ Z : Multiset (PrimeSpectrum T),
      (∀ p ∈ Z, α ≤ p.asIdeal) ∧
      ∀ {ι : Type*} {V : ι → Type*} [∀ i, CommSemiring (V i)] [∀ i, IsCancelMulZero (V i)]
        [∀ i, PreValuationRing (V i)] (β : T →+* ∀ i, V i) {z : ∀ i, V i},
        ¬IsUnit z → (∀ r ∈ α, z ^ (Z.card + 1) ∣ β r) →
        ∀ {m : Ideal (∀ i, V i)}, m ≠ ⊤ →
        ∃ p ∈ Z, ∃ ε : ∀ i, V i,
          IsIdempotentElem ε ∧ ε ∉ m ∧
            ∀ {D : Type*} [Semiring D] (ρ : (∀ i, V i) →+* D),
              IsUnit (ρ ε) → ρ z = 0 → p.asIdeal ≤ RingHom.ker (ρ.comp β) := by
  obtain ⟨Z, hle, hZ⟩ := α.exists_primeSpectrum_pi_forall_dvd_mul_of_isNoetherianRing
  refine ⟨Z, hle, fun β z hz hα m hm ↦ ?_⟩
  obtain ⟨p, hp, ε, hε_idem, hε_notMem, hdvd⟩ := hZ β hz hα hm
  refine ⟨p, hp, ε, hε_idem, hε_notMem, fun ρ hunit hz0 r hr ↦ ?_⟩
  have hρ_dvd : ρ z ∣ ρ ε * ρ (β r) := by
    simpa only [map_mul] using map_dvd ρ (hdvd r hr)
  rw [hz0, zero_dvd_iff] at hρ_dvd
  simpa only [RingHom.mem_ker, RingHom.comp_apply] using hunit.mul_right_eq_zero.mp hρ_dvd

end Ideal
