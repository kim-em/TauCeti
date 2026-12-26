/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Invariant.Profinite.Frobenius
public import TauCeti.RingTheory.Valuation.LocalizationAtCenter

import TauCeti.RingTheory.Frobenius
import TauCeti.Topology.Algebra.MulAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements at a valuation subring for profinite actions

Let $`B` be a commutative ring with fraction field $`L`, and let a group $`G` act on $`B` and $`L`
compatibly. Let $`A` be a valuation subring of $`L` centred at a prime $`Q` of $`B`
({name}`ValuationSubring.IsCenteredAt` applied to $`A` and $`Q`: $`A` contains $`B` and $`Q` is the
set of elements of $`B` that are nonunits of $`A`), and assume that the localization $`B_Q` is a
valuation ring. Tau Ceti's {module}`TauCeti.RingTheory.Valuation.LocalizationAtCenter` shows that
$`A` is then $`B_Q` realized in $`L`, that the stabilizers of $`A` and $`Q` in $`G` agree, and that
$`g` raises elements of $`B` to the $`q`-th power modulo $`Q` exactly when it raises elements of
$`A` to the $`q`-th power modulo the nonunits of $`A`.

This file transports the profinite Frobenius results of
{module}`TauCeti.RingTheory.Invariant.Profinite.Frobenius`, stated for the prime $`Q`, to the
valuation subring $`A`. In the language of valuation subrings, an element $`\sigma` inducing
$`x \mapsto x^q` on the residue field of $`A` is described by the two conditions
$`\sigma \in \operatorname{stabilizer}(G, A)` and
$`\forall x \in A,\ \sigma \cdot x - x^q \in \operatorname{nonunits}(A)`, with no named predicate.
The first condition follows from the second
({forward}`ValuationSubring.IsCenteredAt.mem_stabilizer_of_forall_smul_sub_pow_mem_nonunits`), but
results state both, so that they can be quoted as they are used.

The typical setting is $`B` the integral closure of a Dedekind domain $`R` in an algebraic, possibly
infinite, Galois extension $`L` of its fraction field $`K`, and $`G` a profinite group acting on
$`L` over $`K` with fixed field $`K`, such as $`\operatorname{Gal}(L/K)`. Then every localization of
$`B` at a prime is a valuation ring (Tau Ceti's
{name (scope := "TauCeti.RingTheory.DedekindDomain.Prufer")}`IsIntegralClosure.preValuationRing_atPrime`),
and every valuation subring of $`L` containing $`B` is centred at some prime of $`B`.

For a continuous action of a profinite $`G` on $`L` with the discrete topology, with $`B^G = R`
({name}`Algebra.IsInvariant` for $`R`, $`B` and $`G`):

* an element acting by $`x \mapsto x^q` modulo the nonunits of $`A`, with $`q = \#(R / Q \cap R)`,
  exists as soon as $`R / Q \cap R` is finite;
* such an element and the inertia group of $`Q` topologically generate the stabilizer of $`A`.

The continuity hypothesis is on $`L`, not on $`B`: the discrete topology on $`B` used by the
prime-level results is introduced inside the proofs, by
{name}`Function.Injective.elim_continuousSMul_discreteTopology` applied to {name}`algebraMap` of
$`B` and $`L`.

## Main results

* {forward}`ValuationSubring.IsCenteredAt.isArithFrobAt_iff_forall_smul_sub_pow_mem`: $`\sigma` is
  an arithmetic Frobenius at $`Q` (Mathlib's {name}`IsArithFrobAt` for $`R`, $`\sigma`
  and $`Q`) exactly when it raises elements of $`A` to the $`\#(R / Q \cap R)`-th power modulo the
  nonunits of $`A`.
* {forward}`ValuationSubring.IsCenteredAt.mem_inertia_iff`: the inertia group of $`Q` consists of
  the $`g` with $`g \cdot x - x` a nonunit of $`A` for every $`x \in A`.
* {forward}`ValuationSubring.IsCenteredAt.exists_mem_stabilizer_forall_smul_sub_pow_mem_nonunits`:
  existence of a Frobenius element at $`A` for a profinite action.
* {forward}`ValuationSubring.IsCenteredAt.topologicalClosure_zpowers_mul_inertia_eq_stabilizer` and
  {forward}`ValuationSubring.IsCenteredAt.topologicalClosure_zpowers_sup_inertia_eq_stabilizer`: a
  Frobenius element and the inertia group generate the stabilizer of $`A`.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9 and Chapter II, §9.
* The statements in the form "stabilizes $`A` and acts by $`x \mapsto x^q` modulo the nonunits of
  $`A`" are those of the predicate New.IsFrob in the riemann-hypothesis project
  (https://github.com/leanprover-community/riemann-hypothesis, file
  [src/Lib/ClassField/Places/LocalFields.lean][LocalFields] at commit
  e38782a68eb5f6ee793739847c703aa16080ef6c), where existence is proved through completions.

[LocalFields]: https://github.com/leanprover-community/riemann-hypothesis/blob/e38782a68eb5f6ee793739847c703aa16080ef6c/src/Lib/ClassField/Places/LocalFields.lean
-/

public section

open MulAction Pointwise

namespace ValuationSubring.IsCenteredAt

variable {B L : Type*} [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L]
  {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L] [SMulDistribClass G B L]
  {A : ValuationSubring L} {Q : Ideal B} [Q.IsPrime] [PreValuationRing (Localization.AtPrime Q)]

/-! ### Comparison of the congruence conditions -/

/-- An element raising every element of {lean}`A` to the {lean}`q`-th power modulo the nonunits of
{lean}`A` stabilizes {lean}`A`. -/
theorem mem_stabilizer_of_forall_smul_sub_pow_mem_nonunits (h : A.IsCenteredAt Q) {g : G}
    {q : ℕ} (hg : ∀ x ∈ A, g • x - x ^ q ∈ A.nonunits) : g ∈ stabilizer G A := by
  rw [h.stabilizer_eq]
  exact Ideal.mem_stabilizer_of_forall_smul_sub_pow_mem (h.smul_sub_pow_mem_of_forall hg)

/-- *Arithmetic Frobenius elements at the centre of a valuation subring.* For a ring {lean}`R` below
{lean}`B` fixed by {lean}`G`, {lean}`σ` is an arithmetic Frobenius element at {lean}`Q` relative to
{lean}`R` exactly when it raises every element of {lean}`A` to the $`\#(R / Q \cap R)`-th power
modulo the nonunits of {lean}`A`. -/
theorem isArithFrobAt_iff_forall_smul_sub_pow_mem (h : A.IsCenteredAt Q) {R : Type*}
    [CommRing R] [Algebra R B] [SMulCommClass G R B] {σ : G} :
    IsArithFrobAt R σ Q ↔ ∀ x ∈ A, σ • x - x ^ Nat.card (R ⧸ Q.under R) ∈ A.nonunits :=
  -- `IsArithFrobAt R σ Q` unfolds to `AlgHom.IsArithFrobAt` for `MulSemiringAction.toAlgHom R B σ`,
  -- whose application to `b` is `σ • b` by definition.
  h.forall_smul_sub_pow_mem_iff

/-- *The inertia group of the centre of a valuation subring.* The inertia group of {lean}`Q` in
{lean}`G` consists of the {lean}`g` such that $`g \cdot x - x` is a nonunit of {lean}`A` for every
$`x \in A`. -/
theorem mem_inertia_iff (h : A.IsCenteredAt Q) {g : G} :
    g ∈ Q.inertia G ↔ ∀ x ∈ A, g • x - x ∈ A.nonunits := by
  simpa using h.forall_smul_sub_pow_mem_iff (g := g) (q := 1)

/-! ### Profinite actions -/

variable [TopologicalSpace G] [TopologicalSpace L] [DiscreteTopology L] [ContinuousSMul G L]

variable [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  {R : Type*} [CommRing R] [Algebra R B] [SMulCommClass G R B]

/-- *Frobenius elements exist at a valuation subring.* For a profinite group {lean}`G` acting
continuously on {lean}`L` with the discrete topology, with $`B^G = R`, and a valuation subring
{lean}`A` centred at a prime {lean}`Q` of {lean}`B` with $`R / Q \cap R` finite, some $`\sigma : G`
stabilizes {lean}`A` and acts on {lean}`A` by $`x \mapsto x^{\#(R / Q \cap R)}` modulo its nonunits.
-/
theorem exists_mem_stabilizer_forall_smul_sub_pow_mem_nonunits (h : A.IsCenteredAt Q)
    [Algebra.IsInvariant R B G] [Finite (R ⧸ Q.under R)] :
    ∃ σ : G, σ ∈ stabilizer G A ∧
      ∀ x ∈ A, σ • x - x ^ Nat.card (R ⧸ Q.under R) ∈ A.nonunits := by
  obtain ⟨σ, hσ⟩ : ∃ σ : G, IsArithFrobAt R σ Q :=
    (IsFractionRing.injective B L).elim_continuousSMul_discreteTopology (G := G)
      (fun _ _ ↦ algebraMap.smul' ..)
      (IsArithFrobAt.exists_of_isInvariant_of_profinite R G Q)
  have hσ' := h.isArithFrobAt_iff_forall_smul_sub_pow_mem.mp hσ
  exact ⟨σ, h.mem_stabilizer_of_forall_smul_sub_pow_mem_nonunits hσ', hσ'⟩

/-- *A Frobenius element and inertia generate the stabilizer of a valuation subring*, as a product
of subsets: if {lean}`σ` acts on {lean}`A` by $`x \mapsto x^{\#(R / Q \cap R)}` modulo its nonunits,
every element of the stabilizer of {lean}`A` is $`s \cdot i` with $`s` in the closure of the powers
of {lean}`σ` and $`i` in the inertia group of {lean}`Q`, which
{name}`ValuationSubring.IsCenteredAt.mem_inertia_iff` describes on {lean}`A`. No invariance
hypothesis on $`R \subseteq B` is needed. -/
theorem topologicalClosure_zpowers_mul_inertia_eq_stabilizer (h : A.IsCenteredAt Q) {σ : G}
    (hσ : ∀ x ∈ A, σ • x - x ^ Nat.card (R ⧸ Q.under R) ∈ A.nonunits) :
    ((Subgroup.zpowers σ).topologicalClosure : Set G) * Q.inertia G = stabilizer G A := by
  rw [h.stabilizer_eq]
  exact (IsFractionRing.injective B L).elim_continuousSMul_discreteTopology (G := G)
    (fun _ _ ↦ algebraMap.smul' ..)
    (Ideal.topologicalClosure_zpowers_mul_inertia_eq_stabilizer_of_isArithFrobAt Q
      (h.isArithFrobAt_iff_forall_smul_sub_pow_mem.mpr hσ))

/-- *A Frobenius element and inertia generate the stabilizer of a valuation subring*: if {lean}`σ`
acts on {lean}`A` by $`x \mapsto x^{\#(R / Q \cap R)}` modulo its nonunits, the stabilizer of
{lean}`A` is generated by the closure of $`\langle\sigma\rangle` and the inertia group of {lean}`Q`.
-/
theorem topologicalClosure_zpowers_sup_inertia_eq_stabilizer (h : A.IsCenteredAt Q) {σ : G}
    (hσ : ∀ x ∈ A, σ • x - x ^ Nat.card (R ⧸ Q.under R) ∈ A.nonunits) :
    (Subgroup.zpowers σ).topologicalClosure ⊔ Q.inertia G = stabilizer G A := by
  rw [h.stabilizer_eq]
  exact (IsFractionRing.injective B L).elim_continuousSMul_discreteTopology (G := G)
    (fun _ _ ↦ algebraMap.smul' ..)
    (Ideal.topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q
      (h.isArithFrobAt_iff_forall_smul_sub_pow_mem.mpr hσ))

end ValuationSubring.IsCenteredAt
