/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.RamificationComparison
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.RingTheory.Invariant.Profinite.ValuationSubring

import Mathlib.Analysis.Normed.Unbundled.IsPowMulTrivial
import TauCeti.Topology.Algebra.MulAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements at a nonarchimedean absolute value for profinite actions

Let $`w` be a nonarchimedean absolute value on a field $`L`, with valuation subring
$`A_w = \{x \mid w(x) \le 1\}` ({name}`AbsoluteValue.valuationSubring`), and let a group $`G` act on
$`L` by ring automorphisms. An element $`\sigma : G` inducing $`x \mapsto x^q` on the residue field
of $`A_w` is described by the hypothesis $`\forall x,\ w(x) \le 1 \to w(\sigma \cdot x - x^q) < 1`,
with no named predicate.

This file transports the profinite Frobenius results of
{module}`TauCeti.RingTheory.Invariant.Profinite.ValuationSubring` from valuation subrings to
absolute values. The bridge is a ring $`B` with fraction field $`L` on which $`G` also acts, for
instance the integral closure of the ring of integers of a number field $`K` in an algebraic
extension $`L` of $`K`. If $`w \le 1` on $`B` and $`Q = \{b \in B \mid w(b) < 1\}`, then $`A_w` is
centred at $`Q` ({forward}`AbsoluteValue.isCenteredAt_valuationSubring`), and when the localization
$`B_Q` is a valuation ring the conditions on $`w` translate into conditions modulo $`Q`:

* $`\sigma` is an arithmetic Frobenius at $`Q` (Mathlib's {name}`IsArithFrobAt` R σ Q) exactly when
  it acts on $`A_w` by $`x \mapsto x^{\#(R / Q \cap R)}` modulo $`w < 1`;
* the inertia group of $`Q` consists of the $`g` with $`w (g \cdot x - x) < 1` whenever
  $`w x \le 1`.

For a compact totally disconnected group $`G` acting continuously on $`L` with the discrete
topology, with $`B^G = R` and $`w \le 1` on $`R` (hence on $`B`, which is integral over $`R`, by
{name}`IsNonarchimedean.apply_le_one_of_isIntegral`), this gives:

* an element of the stabilizer of $`A_w` acting on $`A_w` by $`x \mapsto x^{\#(R / Q \cap R)}`
  modulo $`w < 1` exists when $`R / Q \cap R` is finite;
* any such element and the inertia group generate the stabilizer of $`A_w` topologically.

The results are stated with the stabilizer of the valuation subring $`A_w`. For a finite place $`w`
(a $`\mathbb{Q}`-normalised nonarchimedean absolute value, {name}`AbsoluteValue.Place`) this is the
stabilizer of $`w` itself ({name}`AbsoluteValue.Place.stabilizer_valuationSubring`), and the inertia
group of $`Q` is the inertia group {name}`AbsoluteValue.inertia` G w of $`w`
({name}`AbsoluteValue.Place.inertia_eq_inertia_of_isCenteredAt`). The last section restates the
results in these terms, with no ideal in the statements of the generation theorems other than in
their hypotheses.

## Main results

* {forward}`AbsoluteValue.isCenteredAt_valuationSubring`: $`A_w` is centred at
  $`\{b \mid w(b) < 1\}`.
* {forward}`AbsoluteValue.isArithFrobAt_iff_forall_apply_smul_sub_pow_lt_one` and
  {forward}`AbsoluteValue.mem_inertia_iff_forall_apply_smul_sub_lt_one`: the Frobenius and inertia
  conditions at $`w` are those at its centre.
* {forward}`AbsoluteValue.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one`: existence of a
  Frobenius element at $`w` for a profinite action.
* {forward}`AbsoluteValue.topologicalClosure_zpowers_mul_inertia_eq_stabilizer_valuationSubring` and
  {forward}`AbsoluteValue.topologicalClosure_zpowers_sup_inertia_eq_stabilizer_valuationSubring`: a
  Frobenius element and inertia generate the stabilizer of $`A_w`.
* {forward}`AbsoluteValue.Place.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one`,
  {forward}`AbsoluteValue.Place.topologicalClosure_zpowers_mul_inertia_eq_stabilizer` and
  {forward}`AbsoluteValue.Place.topologicalClosure_zpowers_sup_inertia_eq_stabilizer`: the same for
  a finite place $`w`, with the stabilizer of $`w` and the inertia group of $`w`.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter II, §§3 and 9.
* The congruence form $`w (\sigma \cdot x - x^q) < 1` is the one of the project's Frobenius
  predicate in the riemann-hypothesis project
  (https://github.com/leanprover-community/riemann-hypothesis, file
  [src/Lib/ClassField/Places/LocalFields.lean][LocalFields] at commit
  e38782a68eb5f6ee793739847c703aa16080ef6c), where existence is proved through completions.

[LocalFields]: https://github.com/leanprover-community/riemann-hypothesis/blob/e38782a68eb5f6ee793739847c703aa16080ef6c/src/Lib/ClassField/Places/LocalFields.lean
-/

public section

open MulAction Pointwise

namespace AbsoluteValue

variable {L S : Type*} [Field L] [Semifield S] [LinearOrder S] [IsStrictOrderedRing S]
  {w : AbsoluteValue L S}

variable {B : Type*} [CommRing B] [Algebra B L] {Q : Ideal B}

/-- *The centre of an absolute value.* If $`w \le 1` on the image of {lean}`B` and {lean}`Q` is the
ideal of the $`b` with $`w(b) < 1`, the valuation subring of {lean}`w` is centred at {lean}`Q`. -/
theorem isCenteredAt_valuationSubring (hw : IsNonarchimedean w)
    (hB : ∀ b : B, w (algebraMap B L b) ≤ 1) (hQ : ∀ b : B, b ∈ Q ↔ w (algebraMap B L b) < 1) :
    (w.valuationSubring hw).IsCenteredAt Q where
  algebraMap_mem b := (mem_valuationSubring_iff hw).mpr (hB b)
  algebraMap_mem_nonunits_iff b := by rw [mem_nonunits_valuationSubring_iff, hQ]

/-- The condition "{lean}`σ` acts by $`x \mapsto x^q` modulo the nonunits" on the valuation subring
of {lean}`w`, read on {lean}`w`. -/
theorem forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff {G : Type*} [Monoid G]
    [MulSemiringAction G L] (hw : IsNonarchimedean w) {σ : G} {q : ℕ} :
    (∀ x ∈ w.valuationSubring hw, σ • x - x ^ q ∈ (w.valuationSubring hw).nonunits) ↔
      ∀ x, w x ≤ 1 → w (σ • x - x ^ q) < 1 := by
  simp only [mem_valuationSubring_iff, mem_nonunits_valuationSubring_iff]

variable [IsFractionRing B L] {G : Type*} [Group G] [MulSemiringAction G B]
  [MulSemiringAction G L] [SMulDistribClass G B L] [Q.IsPrime]
  [PreValuationRing (Localization.AtPrime Q)]

/-- *Arithmetic Frobenius elements at the centre of an absolute value.* If $`w \le 1` on {lean}`B`,
with $`Q = \{b \mid w(b) < 1\}` and $`B_Q` a valuation ring, then for a ring {lean}`R` below
{lean}`B` fixed by {lean}`G`, {lean}`σ` is an arithmetic Frobenius at {lean}`Q` exactly when
$`w(\sigma \cdot x - x^{\#(R / Q \cap R)}) < 1` whenever $`w x \le 1`. -/
theorem isArithFrobAt_iff_forall_apply_smul_sub_pow_lt_one (hw : IsNonarchimedean w)
    (hB : ∀ b : B, w (algebraMap B L b) ≤ 1) (hQ : ∀ b : B, b ∈ Q ↔ w (algebraMap B L b) < 1)
    {R : Type*} [CommRing R] [Algebra R B] [SMulCommClass G R B] {σ : G} :
    IsArithFrobAt R σ Q ↔ ∀ x, w x ≤ 1 → w (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1 := by
  rw [(isCenteredAt_valuationSubring hw hB hQ).isArithFrobAt_iff_forall_smul_sub_pow_mem,
    forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff]

/-- *The inertia group of the centre of an absolute value.* If $`w \le 1` on {lean}`B`, with
$`Q = \{b \mid w(b) < 1\}` and $`B_Q` a valuation ring, the inertia group of {lean}`Q` in {lean}`G`
consists of the {lean}`g` with $`w (g \cdot x - x) < 1` whenever $`w x \le 1`. -/
theorem mem_inertia_iff_forall_apply_smul_sub_lt_one (hw : IsNonarchimedean w)
    (hB : ∀ b : B, w (algebraMap B L b) ≤ 1) (hQ : ∀ b : B, b ∈ Q ↔ w (algebraMap B L b) < 1)
    {g : G} : g ∈ Q.inertia G ↔ ∀ x, w x ≤ 1 → w (g • x - x) < 1 := by
  rw [(isCenteredAt_valuationSubring hw hB hQ).mem_inertia_iff]
  simp

variable [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace L] [DiscreteTopology L] [ContinuousSMul G L]
  {R : Type*} [CommRing R] [Algebra R B] [SMulCommClass G R B]

/-- *Frobenius elements exist at a nonarchimedean absolute value.* Let a profinite group {lean}`G`
act continuously on {lean}`L` with the discrete topology and on a ring {lean}`B` with fraction field
{lean}`L`, with $`B^G = R`. If $`w \le 1` on {lean}`R`, $`Q = \{b \in B \mid w(b) < 1\}` has $`B_Q`
a valuation ring and $`R / Q \cap R` is finite, then some $`\sigma : G` stabilizes the valuation
subring of {lean}`w` and satisfies $`w(\sigma \cdot x - x^{\#(R / Q \cap R)}) < 1` whenever
$`w x \le 1`. -/
theorem exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one (hw : IsNonarchimedean w)
    [Algebra R L] [IsScalarTower R B L] [Algebra.IsInvariant R B G]
    (hR : ∀ r : R, w (algebraMap R L r) ≤ 1) (hQ : ∀ b : B, b ∈ Q ↔ w (algebraMap B L b) < 1)
    [Finite (R ⧸ Q.under R)] :
    ∃ σ : G, σ ∈ stabilizer G (w.valuationSubring hw) ∧
      ∀ x, w x ≤ 1 → w (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1 := by
  have hint : Algebra.IsIntegral R B :=
    (IsFractionRing.injective B L).elim_continuousSMul_discreteTopology (G := G)
      (fun _ _ ↦ algebraMap.smul' ..)
    (Algebra.IsInvariant.isIntegral_of_profinite (A := R) (B := B) (G := G))
  have hB (b : B) : w (algebraMap B L b) ≤ 1 :=
    hw.apply_le_one_of_isIntegral hR ((hint.isIntegral b).algebraMap)
  simpa only [← forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff hw] using
    (isCenteredAt_valuationSubring hw hB hQ).exists_mem_stabilizer_forall_smul_sub_pow_mem_nonunits
      (G := G) (R := R)

/-- *A Frobenius element and inertia generate the stabilizer of the valuation subring of an absolute
value*, as a product of subsets: if $`w \le 1` on {lean}`B`, $`Q = \{b \mid w(b) < 1\}` has $`B_Q` a
valuation ring, and {lean}`σ` satisfies $`w(\sigma \cdot x - x^{\#(R / Q \cap R)}) < 1` whenever
$`w x \le 1`, then every element of the stabilizer of the valuation subring of {lean}`w` is
$`s \cdot i` with $`s` in the closure of the powers of {lean}`σ` and $`i` in the inertia group of
{lean}`Q`, which {name}`AbsoluteValue.mem_inertia_iff_forall_apply_smul_sub_lt_one` describes on
{lean}`w`. -/
theorem topologicalClosure_zpowers_mul_inertia_eq_stabilizer_valuationSubring
    (hw : IsNonarchimedean w) (hB : ∀ b : B, w (algebraMap B L b) ≤ 1)
    (hQ : ∀ b : B, b ∈ Q ↔ w (algebraMap B L b) < 1) {σ : G}
    (hσ : ∀ x, w x ≤ 1 → w (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1) :
    ((Subgroup.zpowers σ).topologicalClosure : Set G) * Q.inertia G =
      stabilizer G (w.valuationSubring hw) :=
  (isCenteredAt_valuationSubring hw hB hQ).topologicalClosure_zpowers_mul_inertia_eq_stabilizer
    ((forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff hw).mpr hσ)

/-- *A Frobenius element and inertia generate the stabilizer of the valuation subring of an absolute
value*: under the hypotheses of
{name}`AbsoluteValue.topologicalClosure_zpowers_mul_inertia_eq_stabilizer_valuationSubring`, the
stabilizer of the valuation subring of {lean}`w` is generated by the closure of
$`\langle\sigma\rangle` and the inertia group of {lean}`Q`. -/
theorem topologicalClosure_zpowers_sup_inertia_eq_stabilizer_valuationSubring
    (hw : IsNonarchimedean w) (hB : ∀ b : B, w (algebraMap B L b) ≤ 1)
    (hQ : ∀ b : B, b ∈ Q ↔ w (algebraMap B L b) < 1) {σ : G}
    (hσ : ∀ x, w x ≤ 1 → w (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1) :
    (Subgroup.zpowers σ).topologicalClosure ⊔ Q.inertia G =
      stabilizer G (w.valuationSubring hw) :=
  (isCenteredAt_valuationSubring hw hB hQ).topologicalClosure_zpowers_sup_inertia_eq_stabilizer
    ((forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff hw).mpr hσ)

end AbsoluteValue

/-! ### Places -/

namespace AbsoluteValue.Place

open MulAction

variable {L : Type*} [Field L] [CharZero L] {B : Type*} [CommRing B] [Algebra B L]
  [IsFractionRing B L] {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L]
  [SMulDistribClass G B L] {Q : Ideal B} [Q.IsPrime] [PreValuationRing (Localization.AtPrime Q)]

/-- *The inertia group of a place is that of its centre.* If $`w \le 1` on {lean}`B`, with
$`Q = \{b \mid w(b) < 1\}` and $`B_Q` a valuation ring, the inertia group of the finite place
{lean}`w` is the inertia group of {lean}`Q`. -/
theorem inertia_eq_inertia_of_forall_apply_le_one (w : Place L) (hw : IsNonarchimedean w.val)
    (hB : ∀ b : B, w.val (algebraMap B L b) ≤ 1)
    (hQ : ∀ b : B, b ∈ Q ↔ w.val (algebraMap B L b) < 1) :
    w.val.inertia G = Q.inertia G :=
  inertia_eq_inertia_of_isCenteredAt w hw (isCenteredAt_valuationSubring hw hB hQ)

variable [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace L] [DiscreteTopology L] [ContinuousSMul G L]
  {R : Type*} [CommRing R] [Algebra R B] [SMulCommClass G R B]

/-- *Frobenius elements exist at a finite place.* Let a profinite group {lean}`G` act continuously
on {lean}`L` with the discrete topology and on a ring {lean}`B` with fraction field {lean}`L`, with
$`B^G = R`. If $`w \le 1` on {lean}`R`, $`Q = \{b \in B \mid w(b) < 1\}` has $`B_Q` a valuation ring
and $`R / Q \cap R` is finite, then some $`\sigma` in the decomposition group of the finite place
{lean}`w` satisfies $`w(\sigma \cdot x - x^{\#(R / Q \cap R)}) < 1` whenever $`w x \le 1`. -/
theorem exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one (w : Place L)
    (hw : IsNonarchimedean w.val) [Algebra R L] [IsScalarTower R B L] [Algebra.IsInvariant R B G]
    (hR : ∀ r : R, w.val (algebraMap R L r) ≤ 1)
    (hQ : ∀ b : B, b ∈ Q ↔ w.val (algebraMap B L b) < 1) [Finite (R ⧸ Q.under R)] :
    ∃ σ : G, σ ∈ stabilizer G w ∧
      ∀ x, w.val x ≤ 1 → w.val (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1 := by
  obtain ⟨σ, hσ, h⟩ :=
    AbsoluteValue.exists_mem_stabilizer_forall_apply_smul_sub_pow_lt_one (G := G) hw hR hQ
  exact ⟨σ, stabilizer_valuationSubring (G := G) w hw ▸ hσ, h⟩

/-- *A Frobenius element and inertia generate the decomposition group of a finite place*, as a
product of subsets: if $`w \le 1` on {lean}`B`, $`Q = \{b \mid w(b) < 1\}` has $`B_Q` a valuation
ring, and {lean}`σ` satisfies $`w(\sigma \cdot x - x^{\#(R / Q \cap R)}) < 1` whenever $`w x \le 1`,
then every element of the decomposition group of the finite place {lean}`w` is $`s \cdot i` with
$`s` in the closure of the powers of {lean}`σ` and $`i` in the inertia group of {lean}`w`. -/
theorem topologicalClosure_zpowers_mul_inertia_eq_stabilizer (w : Place L)
    (hw : IsNonarchimedean w.val) (hB : ∀ b : B, w.val (algebraMap B L b) ≤ 1)
    (hQ : ∀ b : B, b ∈ Q ↔ w.val (algebraMap B L b) < 1) {σ : G}
    (hσ : ∀ x, w.val x ≤ 1 → w.val (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1) :
    ((Subgroup.zpowers σ).topologicalClosure : Set G) * w.val.inertia G = stabilizer G w := by
  rw [inertia_eq_inertia_of_forall_apply_le_one w hw hB hQ, ← stabilizer_valuationSubring w hw]
  exact topologicalClosure_zpowers_mul_inertia_eq_stabilizer_valuationSubring hw hB hQ hσ

/-- *A Frobenius element and inertia generate the decomposition group of a finite place*: under the
hypotheses of {name}`AbsoluteValue.Place.topologicalClosure_zpowers_mul_inertia_eq_stabilizer`, the
decomposition group of {lean}`w` is generated by the closure of $`\langle\sigma\rangle` and the
inertia group of {lean}`w`. -/
theorem topologicalClosure_zpowers_sup_inertia_eq_stabilizer (w : Place L)
    (hw : IsNonarchimedean w.val) (hB : ∀ b : B, w.val (algebraMap B L b) ≤ 1)
    (hQ : ∀ b : B, b ∈ Q ↔ w.val (algebraMap B L b) < 1) {σ : G}
    (hσ : ∀ x, w.val x ≤ 1 → w.val (σ • x - x ^ Nat.card (R ⧸ Q.under R)) < 1) :
    (Subgroup.zpowers σ).topologicalClosure ⊔ w.val.inertia G = stabilizer G w := by
  rw [inertia_eq_inertia_of_forall_apply_le_one w hw hB hQ, ← stabilizer_valuationSubring w hw]
  exact topologicalClosure_zpowers_sup_inertia_eq_stabilizer_valuationSubring hw hB hQ hσ

end AbsoluteValue.Place
