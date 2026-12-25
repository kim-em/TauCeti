/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Frobenius
public import TauCeti.NumberTheory.NumberField.IntegralClosure

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements at finite places of algebraic extensions of number fields

Let $`K` be a number field and $`L` an algebraic, possibly infinite, extension of $`K`, and let a
compact totally disconnected group $`G` act continuously on $`L` with the discrete topology, by
$`K`-algebra automorphisms, with fixed field $`K` ({name}`Algebra.IsInvariant` for $`K`, $`L` and
$`G`). The main example is $`L = K^{\mathrm{alg}}` and
$`G = \operatorname{Gal}(K^{\mathrm{alg}}/K)`; another is a Galois extension $`L/K` and
$`G = \operatorname{Gal}(L/K)`, and the group may also be an abstract profinite group acting through
a quotient.

For a nonarchimedean absolute value $`w` on $`L` lying above a nonzero prime $`p` of
$`\mathcal{O} K` (that is, $`p = \{r \in \mathcal{O} K \mid w(r) < 1\}`), this file proves that some
$`\sigma : G` stabilizes the valuation subring $`A_w = \{x \mid w(x) \le 1\}` of $`w` and acts on it
by $`x \mapsto x^N(p)` modulo $`w < 1`: $`w(\sigma \cdot x - x^{\#(\mathcal{O} K / p)}) < 1`
whenever $`w x \le 1`. It also proves that any such $`\sigma`, together with the inertia group,
topologically generates the stabilizer of $`A_w`. When $`w` is a finite place
({name}`AbsoluteValue.Place`, a $`\mathbb{Q}`-normalised absolute value), the stabilizer of $`A_w`
is the decomposition group $`\operatorname{stabilizer}(G, w)` of $`w`, and the inertia group of the
centre of $`w` is the inertia group $`\operatorname{inertia}(G, w)` of $`w`, so the generation
statement becomes
$`\operatorname{closure}\langle\sigma\rangle \sqcup \operatorname{inertia}(G, w) = \operatorname{stabilizer}(G, w)`,
with no ideal of the integral closure in it.

No completion of $`L` is used. The proofs apply
{name}`AbsoluteValue.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one` to the integral closure
$`B` of $`\mathcal{O} K` in $`L`, whose elements fixed by $`G` are those of $`\mathcal{O} K`
({name}`NumberField.isInvariant_integralClosure`) and whose localizations at primes are valuation
rings ({name}`NumberField.preValuationRing_atPrime_integralClosure`), with the centre
$`Q = \{b \in B \mid w(b) < 1\}` of $`w` on $`B`, on which $`w \le 1`
({forward}`AbsoluteValue.apply_algebraMap_integralClosure_le_one`).

## Main results

* {forward}`AbsoluteValue.apply_algebraMap_integralClosure_le_one`: a nonarchimedean absolute value
  on $`L` is at most $`1` on the integral closure of $`\mathcal{O} K`.
* {forward}`AbsoluteValue.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField`:
  existence of a Frobenius element at $`w`.
* {forward}`AbsoluteValue.topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_numberField`: a
  Frobenius element at $`w` and the inertia group of the centre of $`w` generate the stabilizer
  of $`A_w`.
* {forward}`AbsoluteValue.Place.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField`
  and
  {forward}`AbsoluteValue.Place.topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_numberField`:
  the same for a finite place $`w`, with the decomposition and inertia groups of $`w`.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9 and Chapter II, §9.
* This replaces the completion argument of the source's Frobenius existence theorem for places in
  the riemann-hypothesis project (https://github.com/leanprover-community/riemann-hypothesis, file
  [src/Lib/ClassField/Places/DecompositionCompletion.lean][DecompositionCompletion] at commit
  e38782a68eb5f6ee793739847c703aa16080ef6c), which embeds $`L` in an algebraic closure of
  $`\mathbb{Q}_p`.

[DecompositionCompletion]: https://github.com/leanprover-community/riemann-hypothesis/blob/e38782a68eb5f6ee793739847c703aa16080ef6c/src/Lib/ClassField/Places/DecompositionCompletion.lean
-/

public section

open MulAction NumberField Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

namespace AbsoluteValue

variable {S : Type*} [Semifield S] [LinearOrder S] [IsStrictOrderedRing S] {w : AbsoluteValue L S}

/-- A nonarchimedean absolute value on an extension {lean}`L` of a number field {lean}`K` is at most
$`1` on {lean}`𝓞 K`. -/
theorem apply_algebraMap_ringOfIntegers_le_one (hw : IsNonarchimedean w) (r : 𝓞 K) :
    w (algebraMap (𝓞 K) L r) ≤ 1 :=
  w.apply_le_one_of_isIntegral_int hw (RingOfIntegers.isIntegral r).algebraMap

/-- A nonarchimedean absolute value on an extension {lean}`L` of a number field {lean}`K` is at most
$`1` on the integral closure of {lean}`𝓞 K` in {lean}`L`. -/
theorem apply_algebraMap_integralClosure_le_one (hw : IsNonarchimedean w)
    (b : integralClosure (𝓞 K) L) : w (algebraMap (integralClosure (𝓞 K) L) L b) ≤ 1 :=
  w.apply_le_one_of_isIntegral_int hw (isIntegral_trans (R := ℤ) (A := 𝓞 K) _ b.property)

variable (K w) in
/-- The centre {lean}`{b | w b < 1}` of a nonarchimedean absolute value {lean}`w` on the integral
closure of {lean}`𝓞 K` in {lean}`L`. -/
private noncomputable def centre (hw : IsNonarchimedean w) : Ideal (integralClosure (𝓞 K) L) :=
  (w.valuationSubring hw).valuation.centerIdeal (integralClosure (𝓞 K) L) fun b ↦
    ((w.valuationSubring hw).valuation_le_one_iff _).mpr <| (mem_valuationSubring_iff hw).mpr <|
      apply_algebraMap_integralClosure_le_one hw b

private theorem mem_centre_iff (hw : IsNonarchimedean w) (b : integralClosure (𝓞 K) L) :
    b ∈ centre K w hw ↔ w (algebraMap (integralClosure (𝓞 K) L) L b) < 1 := by
  rw [centre, Valuation.mem_centerIdeal, ← ValuationSubring.mem_nonunits_iff,
    mem_nonunits_valuationSubring_iff]

private instance (hw : IsNonarchimedean w) : (centre K w hw).IsPrime :=
  Valuation.isPrime_centerIdeal _

private theorem under_centre (hw : IsNonarchimedean w) {p : Ideal (𝓞 K)}
    (hp : ∀ r : 𝓞 K, r ∈ p ↔ w (algebraMap (𝓞 K) L r) < 1) : (centre K w hw).under (𝓞 K) = p := by
  ext r
  rw [Ideal.mem_comap, mem_centre_iff, hp, ← IsScalarTower.algebraMap_apply]

variable [NumberField K] [Algebra.IsAlgebraic K L] [Algebra.IsInvariant K L G]
  [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace L] [DiscreteTopology L] [ContinuousSMul G L]

/-- *Frobenius elements exist at finite places of algebraic extensions of number fields.* Let $`L/K`
be algebraic, {lean}`K` a number field, and let a profinite group {lean}`G` act continuously on
{lean}`L` (discrete) by {lean}`K`-automorphisms with fixed field {lean}`K`. If {lean}`w` is a
nonarchimedean absolute value on {lean}`L` above the nonzero prime
$`p = \{r \in \mathcal{O} K \mid w(r) < 1\}`, some $`\sigma : G` stabilizes the valuation subring of
{lean}`w` and satisfies $`w(\sigma \cdot x - x^{\#(\mathcal{O} K / p)}) < 1` whenever $`w x \le 1`.
-/
theorem exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField
    (hw : IsNonarchimedean w) {p : Ideal (𝓞 K)}
    (hp : ∀ r : 𝓞 K, r ∈ p ↔ w (algebraMap (𝓞 K) L r) < 1) (hp0 : p ≠ ⊥) :
    ∃ σ : G, σ ∈ stabilizer G (w.valuationSubring hw) ∧
      ∀ x, w x ≤ 1 → w (σ • x - x ^ Nat.card (𝓞 K ⧸ p)) < 1 := by
  have := Ideal.finiteQuotientOfFreeOfNeBot p hp0
  rw [← under_centre hw hp] at this ⊢
  exact exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one hw
    (apply_algebraMap_ringOfIntegers_le_one hw) (mem_centre_iff hw)

omit [Algebra.IsInvariant K L G] in
/-- *A Frobenius element and inertia generate the stabilizer of a finite place.* In the setting of
{name}`AbsoluteValue.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField`, let
{lean}`Q` be the centre {lean}`{b | w b < 1}` of {lean}`w` on the integral closure of {lean}`𝓞 K` in
{lean}`L`. If {lean}`σ` satisfies $`w(\sigma \cdot x - x^{\#(\mathcal{O} K / p)}) < 1` whenever
$`w x \le 1`, the stabilizer of the valuation subring of {lean}`w` is generated by the closure of
$`\langle\sigma\rangle` and the inertia group of {lean}`Q`, which consists of the $`g` with
$`w (g \cdot x - x) < 1` whenever $`w x \le 1`
({name}`AbsoluteValue.mem_inertia_iff_forall_apply_smul_sub_lt_one`). The fixed field of {lean}`G`
plays no role here. -/
theorem topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_numberField
    (hw : IsNonarchimedean w) {p : Ideal (𝓞 K)}
    (hp : ∀ r : 𝓞 K, r ∈ p ↔ w (algebraMap (𝓞 K) L r) < 1)
    {Q : Ideal (integralClosure (𝓞 K) L)}
    (hQ : ∀ b, b ∈ Q ↔ w (algebraMap (integralClosure (𝓞 K) L) L b) < 1) {σ : G}
    (hσ : ∀ x, w x ≤ 1 → w (σ • x - x ^ Nat.card (𝓞 K ⧸ p)) < 1) :
    (Subgroup.zpowers σ).topologicalClosure ⊔ Q.inertia G =
      stabilizer G (w.valuationSubring hw) := by
  obtain rfl : Q = centre K w hw := Ideal.ext fun b ↦ (hQ b).trans (mem_centre_iff hw b).symm
  rw [← under_centre hw hp] at hσ
  exact topologicalClosure_zpowers_sup_inertia_eq_stabilizer_valuationSubring hw
    (apply_algebraMap_integralClosure_le_one hw) (mem_centre_iff hw) hσ

end AbsoluteValue

/-! ### Places -/

namespace AbsoluteValue.Place

variable [CharZero L] [NumberField K] [Algebra.IsAlgebraic K L] [Algebra.IsInvariant K L G]
  [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace L] [DiscreteTopology L] [ContinuousSMul G L]

/-- *Frobenius elements exist at finite places of algebraic extensions of number fields.* Let $`L/K`
be algebraic, {lean}`K` a number field, and let a profinite group {lean}`G` act continuously on
{lean}`L` (discrete) by {lean}`K`-automorphisms with fixed field {lean}`K`. If the finite place
{lean}`w` of {lean}`L` lies above the prime $`p = \{r \in \mathcal{O} K \mid w(r) < 1\}`, some
$`\sigma` in the decomposition group of {lean}`w` satisfies
$`w(\sigma \cdot x - x^{\#(\mathcal{O} K / p)}) < 1` whenever $`w x \le 1`. The prime {lean}`p` is
nonzero, as it contains the rational prime below {lean}`w`. -/
theorem exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField (w : Place L)
    (hw : IsNonarchimedean w.val) {p : Ideal (𝓞 K)}
    (hp : ∀ r : 𝓞 K, r ∈ p ↔ w.val (algebraMap (𝓞 K) L r) < 1) :
    ∃ σ : G, σ ∈ stabilizer G w ∧
      ∀ x, w.val x ≤ 1 → w.val (σ • x - x ^ Nat.card (𝓞 K ⧸ p)) < 1 := by
  obtain ⟨q, hq, hwq⟩ := exists_prime_apply_natCast_lt_one hw
  have hp0 : p ≠ ⊥ := (Submodule.ne_bot_iff p).mpr
    ⟨q, (hp q).mpr (by rwa [map_natCast]), Nat.cast_ne_zero.mpr hq.ne_zero⟩
  obtain ⟨σ, hσ, h⟩ :=
    AbsoluteValue.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField (G := G)
      hw hp hp0
  exact ⟨σ, stabilizer_valuationSubring (G := G) w hw ▸ hσ, h⟩

omit [Algebra.IsInvariant K L G] in
/-- *A Frobenius element and inertia generate the decomposition group of a finite place.* In the
setting of
{name}`AbsoluteValue.Place.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one_of_numberField`,
if {lean}`σ` satisfies $`w(\sigma \cdot x - x^{\#(\mathcal{O} K / p)}) < 1` whenever $`w x \le 1`,
the decomposition group of the finite place {lean}`w` is generated by the closure of
$`\langle\sigma\rangle` and the inertia group of {lean}`w`. The fixed field of {lean}`G` plays no
role here. -/
theorem topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_numberField (w : Place L)
    (hw : IsNonarchimedean w.val) {p : Ideal (𝓞 K)}
    (hp : ∀ r : 𝓞 K, r ∈ p ↔ w.val (algebraMap (𝓞 K) L r) < 1) {σ : G}
    (hσ : ∀ x, w.val x ≤ 1 → w.val (σ • x - x ^ Nat.card (𝓞 K ⧸ p)) < 1) :
    (Subgroup.zpowers σ).topologicalClosure ⊔ w.val.inertia G = stabilizer G w := by
  rw [inertia_eq_inertia_of_forall_apply_le_one w hw
    (apply_algebraMap_integralClosure_le_one (K := K) hw) (mem_centre_iff hw),
    ← stabilizer_valuationSubring w hw]
  exact AbsoluteValue.topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_numberField hw hp
    (mem_centre_iff hw) hσ

end AbsoluteValue.Place
