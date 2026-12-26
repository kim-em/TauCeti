/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Localization.Ideal
-- Proof-only: the instance `IsNoetherianRing O⟦X⟧` for noetherian `O`.
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Support.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Coinvariants of positive rank and the characteristic ideal

Let $`M` be a finitely generated module over a noetherian domain $`A`, and $`\mathfrak{p}` a prime
of height one. The reduction $`M / \mathfrak{p} M` has positive rank over $`A / \mathfrak{p}`
exactly when either $`M` has positive rank over $`A`, or $`M` is torsion with characteristic ideal
contained in $`\mathfrak{p}` ({forward}`TauCeti.Iwasawa.rank_quotient_smul_top_pos_iff`). Both
conditions say that $`\mathfrak{p}` lies in the support of $`M`; the containment may be checked
after inverting elements outside $`\mathfrak{p}`
({forward}`TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_le`).

For the Iwasawa algebra $`\Lambda = O[[X]]`, read in the coordinate $`\gamma = 1 + X`, the prime
$`(X)` is the augmentation ideal $`(\gamma - 1)`, the reduction $`M / X M` is the module of
coinvariants of $`\Gamma`, and $`\Lambda / (X)` is $`O`. So the coinvariants of $`M` have positive
$`O`-rank exactly when $`M` has positive $`\Lambda`-rank or
$`\operatorname{char}_{\Lambda}(M) \subseteq (X)`
({forward}`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_iff`); the containment may be checked after
inverting a nonzero $`p \in O`
({forward}`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le`). So if the characteristic
ideal of a module is divisible by a power series vanishing at $`X = 0`, such as a $`p`-adic
$`L`-function vanishing at the trivial character, its coinvariants have positive $`O`-rank.

For instance, let $`O` be a discrete valuation ring with uniformizer $`p`. Then $`\Lambda / (X^2)`
has characteristic ideal $`(X^2) \subseteq (X)` and coinvariants $`O`, and $`\Lambda` itself has
positive rank and coinvariants $`O`, while $`\Lambda / (X - p)` and the finite module
$`\Lambda / (p, X)` have characteristic ideals $`(X - p)` and $`\Lambda`, not contained in $`(X)`,
and coinvariants $`O / (p)` of rank zero.

## Main results

* {forward}`TauCeti.Iwasawa.rank_quotient_smul_top_pos_iff`: $`M / \mathfrak{p} M` has positive rank
  over $`A / \mathfrak{p}` iff $`M` has positive rank or
  $`\operatorname{char}_A(M) \le \mathfrak{p}`.
* {forward}`TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_le`: it suffices that
  $`\operatorname{char}_A(M)` lies in $`\mathfrak{p}` after localizing at a submonoid disjoint from
  $`\mathfrak{p}`.
* {forward}`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_iff`: for $`O[[X]]`-modules, $`M / X M` has
  positive $`O`-rank iff $`M` has positive $`O[[X]]`-rank or $`\operatorname{char}(M) \le (X)`.
* {forward}`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le`: it suffices that
  $`\operatorname{char}(M)` lies in $`(X)` after inverting a nonzero $`p \in O`.

## References

* C. Skinner, _A converse to a theorem of Gross, Zagier, and Kolyvagin_, Ann. of Math. 191 (2020),
  329–354, proof of Proposition 2.7.3.
-/

public section

open PowerSeries
open scoped PowerSeries

namespace TauCeti.Iwasawa

section General

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Let {lean}`M` be a finitely generated module over a noetherian domain {lean}`A` and {lean}`𝔭` a
prime of height one. The reduction $`M / \mathfrak{p} M` has positive rank over $`A / \mathfrak{p}`
exactly when {lean}`M` has positive rank over {lean}`A` or the characteristic ideal of {lean}`M`
lies in {lean}`𝔭`. -/
theorem rank_quotient_smul_top_pos_iff [IsDomain A] [IsNoetherianRing A] [Module.Finite A M]
    {𝔭 : PrimeSpectrum A} (h : 𝔭.asIdeal.height = 1) :
    0 < Module.rank (A ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule A M)) ↔
      0 < Module.rank A M ∨ charIdeal A M ≤ 𝔭.asIdeal := by
  rw [← Module.mem_support_iff_rank_quotient_smul_top_pos, pos_iff_ne_zero, Ne,
    Module.rank_eq_zero_iff_isTorsion]
  by_cases hM : Module.IsTorsion A M
  · simp [hM, charIdeal_le_iff_mem_support hM h]
  · simp [hM, Module.mem_support_of_not_isTorsion hM]

/-- Let {lean}`M` be a finitely generated module over a noetherian domain {lean}`A`, {lean}`𝔭` a
prime of height one and {lean}`B` the localization of {lean}`A` at a submonoid disjoint from
{lean}`𝔭`. If the characteristic ideal of {lean}`M` lies in {lean}`𝔭` after extension to {lean}`B`,
then $`M / \mathfrak{p} M` has positive rank over $`A / \mathfrak{p}`. -/
theorem rank_quotient_smul_top_pos_of_map_charIdeal_le [IsDomain A] [IsNoetherianRing A]
    [Module.Finite A M] {𝔭 : PrimeSpectrum A} (h : 𝔭.asIdeal.height = 1) {S : Submonoid A}
    {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : Disjoint (S : Set A) 𝔭.asIdeal)
    (hle : (charIdeal A M).map (algebraMap A B) ≤ 𝔭.asIdeal.map (algebraMap A B)) :
    0 < Module.rank (A ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule A M)) :=
  (rank_quotient_smul_top_pos_iff h).mpr <| .inr <| Ideal.le_comap_map.trans <|
    (Ideal.comap_mono hle).trans (IsLocalization.under_map_of_isPrime_disjoint S B 𝔭.isPrime hS).le

end General

section PowerSeries

variable {O M : Type*} [CommRing O] [AddCommGroup M] [Module O⟦X⟧ M] [Module O M]
  [IsScalarTower O O⟦X⟧ M]

variable [IsDomain O] [IsNoetherianRing O] [Module.Finite O⟦X⟧ M]

/-- Let {lean}`O` be a noetherian domain and {lean}`M` a finitely generated {lean}`O⟦X⟧`-module. The
quotient $`M / X M` has positive {lean}`O`-rank exactly when {lean}`M` has positive
{lean}`O⟦X⟧`-rank or the characteristic ideal of {lean}`M` lies in $`(X)`. -/
theorem rank_quotSMulTop_X_pos_iff :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) ↔
      0 < Module.rank O⟦X⟧ M ∨ charIdeal O⟦X⟧ M ≤ Ideal.span {X} := by
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  exact rank_quotient_smul_top_pos_iff
    (𝔭 := ⟨_, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩) height_span_X

/-- Let {lean}`O` be a noetherian domain, {lean}`M` a finitely generated {lean}`O⟦X⟧`-module and
$`p \in O` nonzero. If the characteristic ideal of {lean}`M` lies in $`(X)` after inverting
{lean}`p`, then $`M / X M` has positive {lean}`O`-rank. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_le {p : O} (hp : p ≠ 0) {B : Type*} [CommRing B]
    [Algebra O⟦X⟧ B] [IsLocalization.Away (C p : O⟦X⟧) B]
    (hle : (charIdeal O⟦X⟧ M).map (algebraMap O⟦X⟧ B) ≤
      (Ideal.span {X}).map (algebraMap O⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  -- No power `C (p ^ n)` of `C p` is divisible by `X`, since its constant coefficient is `p ^ n`.
  have hS : Disjoint (Submonoid.powers (C p) : Set O⟦X⟧) (Ideal.span {(X : O⟦X⟧)} : Set O⟦X⟧) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff] at hmem
    simp [hp] at hmem
  exact rank_quotient_smul_top_pos_of_map_charIdeal_le
    (𝔭 := ⟨_, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩) height_span_X hS hle

end PowerSeries

end TauCeti.Iwasawa
