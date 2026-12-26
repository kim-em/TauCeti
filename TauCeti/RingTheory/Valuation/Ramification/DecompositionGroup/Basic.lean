/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Algebra.Ring.GeomSum
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RingTheory.Valuation.FrobeniusElement
import scripts.DocRoles

set_option doc.verso true

/-!
# Decomposition groups, inertia groups and Frobenius elements at a place of a fixed closure

Let $`\Omega` be a field and $`\Gamma` a group acting on $`\Omega` by ring automorphisms, for
instance the absolute Galois group $`\operatorname{Gal}(\Omega/K)` of a fixed algebraic closure
$`\Omega` of a number field $`K`. A finite place of $`\Omega` is read here as its valuation subring
$`A` of $`\Omega`, and this file sets up the vocabulary of such places for a general acting group
$`\Gamma`:

* the _decomposition group_ {forward}`ValuationSubring.decompositionGroup` of $`A` in $`\Gamma`, the
  stabiliser of $`A` in $`\Gamma`;
* the predicate {forward}`ValuationSubring.IsFrob` of $`A`, $`q` and $`\sigma`, saying that
  $`\sigma` is a _Frobenius element for $`q` at $`A`_:
  $`\sigma` lies in the decomposition group and $`\sigma(x) - x^q` lies in the maximal ideal
  {name}`ValuationSubring.nonunits` of $`A` for every $`x \in A`;
* the _inertia group_ {forward}`ValuationSubring.inertiaGroup` of $`A` in $`\Gamma`, the subgroup
  of Frobenius elements for $`q = 1`.

The calculus of Frobenius elements is proved: conjugation ({forward}`ValuationSubring.IsFrob.conj`),
the product law and its converse ({forward}`ValuationSubring.IsFrob.mul`,
{forward}`ValuationSubring.IsFrob.mul_iff`), and that two Frobenius elements for the same $`q`
differ by inertia ({forward}`ValuationSubring.IsFrob.inv_mul_mem_inertiaGroup`). In particular the
inertia group is normal in the decomposition group
({forward}`ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup`), in fact a normal
subgroup of it ({forward}`ValuationSubring.normal_inertiaGroup_subgroupOf_decompositionGroup`), and
both groups conjugate under translation of the place
({forward}`ValuationSubring.decompositionGroup_smul`,
{forward}`ValuationSubring.inertiaGroup_smul`). If a ring map $`f` from $`\Omega` to $`\Omega'`
intertwines $`\sigma \in \Gamma` with $`\tau \in \Gamma'` and $`\tau` is a Frobenius element for
$`q` at a place $`A'` of $`\Omega'`, then $`\sigma` is one at the pulled-back place
{name}`ValuationSubring.comap` of $`A'` along $`f` ({forward}`ValuationSubring.IsFrob.comap`,
{forward}`ValuationSubring.mem_decompositionGroup_comap`); for $`f` equivariant along a group
homomorphism $`\varphi` from $`\Gamma` to $`\Gamma'` this gives the subgroup inclusions
{forward}`ValuationSubring.comap_decompositionGroup_le` and
{forward}`ValuationSubring.comap_inertiaGroup_le`. A Frobenius element for $`q` raises every $`N`-th
root of unity to its $`q`-th power when $`N` is a unit at $`A`
({forward}`ValuationSubring.IsFrob.smul_eq_pow_of_pow_eq_one`), so inertia fixes these roots of
unity ({forward}`ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one`). Closedness of these
groups for a topological $`\Gamma` is in
{module -checked}`TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology`.

Mathlib's
{name (scope := "Mathlib.RingTheory.Valuation.RamificationGroup")}`ValuationSubring.decompositionSubgroup`
and
{name (scope := "Mathlib.RingTheory.Valuation.RamificationGroup")}`ValuationSubring.inertiaSubgroup`
are stated only for the group $`\operatorname{Aut}_K(L)` of $`K`-algebra automorphisms
({name}`AlgEquiv`) of a single field extension; the present
definitions are the form read at a fixed algebraic closure, where $`\Gamma` is an arbitrary (for
instance profinite) group acting on $`\Omega`.

Tau Ceti's absolute-value API ({module -checked}`TauCeti.Analysis.AbsoluteValue.Frobenius` and
{module -checked}`TauCeti.Analysis.AbsoluteValue.Inertia`) proves the analogous calculus for the
congruence $`w (\sigma \cdot x - x^q) < 1` attached to a single nonarchimedean absolute value $`w`,
relative to the centre of $`w`; the bridge lemma
{name (scope := "TauCeti.Analysis.AbsoluteValue.Frobenius")}`AbsoluteValue.forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff`
translates the congruence condition between the two forms when $`A` is the valuation subring
{name (scope := "TauCeti.Analysis.AbsoluteValue.ValuationSubring")}`AbsoluteValue.valuationSubring`
of $`w`. The present file is the valuation-subring form for an arbitrary $`A` and an arbitrary
acting group $`\Gamma`, with the decomposition-group membership carried throughout.

## Provenance

The definitions and statements follow the source's decomposition group, the source's inertia group,
the source's Frobenius predicate, the source's decomposition-group membership criterion, the
source's pullback of decomposition groups along maps, the source's conjugation lemma for Frobenius
elements, the source's product law for Frobenius elements, the source's lemma that two Frobenius
elements differ by inertia and the source's pullback lemma for Frobenius elements in
[grh/src/Lib/ClassField/Places/GaloisDefs.lean][GaloisDefs] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[GaloisDefs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/GaloisDefs.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω)

/-- *The decomposition group of a place of {lean}`Ω`.* For a valuation subring {lean}`A` of
{lean}`Ω` (the valuation subring of a finite place of a fixed algebraic closure {lean}`Ω`) and a
group {lean}`Γ` acting on {lean}`Ω` by ring automorphisms, {lean}`A.decompositionGroup Γ` is the
stabiliser of {lean}`A` in {lean}`Γ`. -/
def decompositionGroup : Subgroup Γ :=
  MulAction.stabilizer Γ A

@[simp]
theorem mem_decompositionGroup_iff {σ : Γ} : σ ∈ A.decompositionGroup Γ ↔ σ • A = A :=
  MulAction.mem_stabilizer_iff

/-- An element of the decomposition group preserves the valuation subring. -/
theorem smul_mem_of_mem_decompositionGroup {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ) {x : Ω}
    (hx : x ∈ A) : σ • x ∈ A := by
  have h := A.smul_mem_pointwise_smul σ x hx
  rwa [(A.mem_decompositionGroup_iff Γ).mp hσ] at h

/-- An element of the decomposition group preserves the maximal ideal of {lean}`A`. -/
theorem smul_mem_nonunits_of_mem_decompositionGroup {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ)
    {y : Ω} (hy : y ∈ A.nonunits) : σ • y ∈ A.nonunits := by
  have h := (smul_mem_nonunits_pointwise_smul_iff (g := σ)).mpr hy
  rwa [(A.mem_decompositionGroup_iff Γ).mp hσ] at h

/-- *Conjugation of decomposition groups.* The decomposition group of the translated
place $`g \cdot A` is the conjugate of the decomposition group of {lean}`A` by {lean}`g`. -/
theorem decompositionGroup_smul (g : Γ) :
    (g • A).decompositionGroup Γ
      = (A.decompositionGroup Γ).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g A

/-- *Frobenius elements at a place of {lean}`Ω`.* An element {lean}`σ` of {lean}`Γ` is a *Frobenius
element for {lean}`q` at {lean}`A`* if {lean}`σ` lies in the decomposition group of {lean}`A` and
$`\sigma(x) - x^q` lies in the maximal ideal {lean}`A.nonunits` of {lean}`A` for every $`x \in A`.
An _arithmetic Frobenius_ at {lean}`A` over a place $`v` of the base field is a Frobenius
element for $`q = q_v`, the cardinality of the residue field of $`v`. -/
def IsFrob (q : ℕ) (σ : Γ) : Prop :=
  σ ∈ A.decompositionGroup Γ ∧ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits

/-- Unfolding lemma for {name}`IsFrob`: membership in the decomposition group together with the
congruence $`\sigma \cdot x \equiv x^q` modulo the maximal ideal on {lean}`A`. -/
theorem isFrob_iff {q : ℕ} {σ : Γ} :
    A.IsFrob Γ q σ ↔ σ ∈ A.decompositionGroup Γ ∧ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits :=
  Iff.rfl

/-- *Introduction rule for Frobenius elements.* An element of the decomposition
group whose translates differ from the {lean}`q`-th powers by elements of the maximal ideal
is a Frobenius element for {lean}`q`. -/
theorem IsFrob.intro {q : ℕ} {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ)
    (h : ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits) : A.IsFrob Γ q σ :=
  ⟨hσ, h⟩

theorem IsFrob.mem_decompositionGroup {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) :
    σ ∈ A.decompositionGroup Γ :=
  h.1

theorem IsFrob.sub_pow_mem_nonunits {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) {x : Ω}
    (hx : x ∈ A) : σ • x - x ^ q ∈ A.nonunits :=
  h.2 x hx

/-- *The valuation congruence of a Frobenius element.* A Frobenius element {lean}`σ` for {lean}`q`
at {lean}`A` satisfies $`v (\sigma \cdot x - x^q) < 1` for every {lean}`x` with $`v x \le 1`, where
$`v` is the valuation of {lean}`A`. -/
theorem IsFrob.valuation_smul_sub_pow_lt_one {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) (x : Ω)
    (hx : A.valuation x ≤ 1) : A.valuation (σ • x - x ^ q) < 1 :=
  A.mem_nonunits_iff.1 (IsFrob.sub_pow_mem_nonunits Γ A h ((A.valuation_le_one_iff x).1 hx))

/-- The difference {lean}`(σ • x) ^ q' - (x ^ q) ^ q'` of a Frobenius element lies in the
maximal ideal: it is $`(\sigma \cdot x - x^q)` times an element of {lean}`A`, by the geometric sum
identity. -/
private theorem IsFrob.sub_pow_pow_mem_nonunits {q q' : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ)
    {x : Ω} (hx : x ∈ A) : (σ • x) ^ q' - (x ^ q) ^ q' ∈ A.nonunits := by
  have hxσ : σ • x ∈ A := A.smul_mem_of_mem_decompositionGroup Γ h.1 hx
  have htA : (∑ i ∈ Finset.range q', (σ • x) ^ i * (x ^ q) ^ (q' - 1 - i)) ∈ A :=
    sum_mem fun i _ => mul_mem A _ _ (pow_mem hxσ i) (pow_mem (pow_mem hx q) _)
  have hgeo : (σ • x) ^ q' - (x ^ q) ^ q'
      = (∑ i ∈ Finset.range q', (σ • x) ^ i * (x ^ q) ^ (q' - 1 - i))
        * (σ • x - x ^ q) :=
    (geom_sum₂_mul (σ • x) (x ^ q) q').symm
  rw [hgeo]
  exact A.mul_mem_nonunits_left htA (h.2 x hx)

/-- *Conjugation of Frobenius elements.* If {lean}`σ` is a Frobenius element for {lean}`q` at
{lean}`A`, then $`g \cdot \sigma \cdot g^{-1}` is a Frobenius element for {lean}`q` at the
translated place $`g \cdot A`. -/
theorem IsFrob.conj {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) (g : Γ) :
    (g • A).IsFrob Γ q (g * σ * g⁻¹) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [mem_decompositionGroup_iff]
    calc (g * σ * g⁻¹) • (g • A) = g • (σ • A) := by
          rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g • A := by rw [(A.mem_decompositionGroup_iff Γ).mp h.1]
  · obtain ⟨y, hy, rfl⟩ := (ValuationSubring.mem_smul_pointwise_iff_exists g x A).mp hx
    have e1 : (g * σ * g⁻¹) • (g • y) = g • (σ • y) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    rw [e1, ← smul_pow', ← smul_sub]
    exact smul_mem_nonunits_pointwise_smul_iff.mpr (h.2 y hy)

/-- *The product law for Frobenius elements.* If {lean}`σ` is a Frobenius element for {lean}`q` at
{lean}`A` and {lean}`τ` is a Frobenius element for {lean}`q'` at {lean}`A`, then
$`\sigma \cdot \tau` is a Frobenius element for $`q \cdot q'` at {lean}`A`. -/
theorem IsFrob.mul {q q' : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ) (hτ : A.IsFrob Γ q' τ) :
    A.IsFrob Γ (q * q') (σ * τ) := by
  refine ⟨Subgroup.mul_mem _ hσ.1 hτ.1, fun x hx => ?_⟩
  have key : (σ * τ) • x - x ^ (q * q')
      = σ • (τ • x - x ^ q') + ((σ • x) ^ q' - (x ^ q) ^ q') := by
    rw [mul_smul, smul_sub, smul_pow', pow_mul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [key]
  exact A.nonunits.add_mem
    (A.smul_mem_nonunits_of_mem_decompositionGroup Γ hσ.1 (hτ.2 x hx))
    (ValuationSubring.IsFrob.sub_pow_pow_mem_nonunits Γ A hσ hx)

/-- *The product law, converse form.* Given {lean}`σ` a Frobenius element for {lean}`q` at
{lean}`A`, the product $`\sigma \cdot \tau` is a Frobenius element for $`q \cdot q'` at {lean}`A` if
and only if {lean}`τ` is a Frobenius element for {lean}`q'` at {lean}`A`. -/
theorem IsFrob.mul_iff {q q' : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ) :
    A.IsFrob Γ (q * q') (σ * τ) ↔ A.IsFrob Γ q' τ := by
  constructor
  · intro h
    have hτd : τ ∈ A.decompositionGroup Γ := by
      have e : τ = σ⁻¹ * (σ * τ) := (inv_mul_cancel_left σ τ).symm
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ.1) h.1
    refine ⟨hτd, fun x hx => ?_⟩
    have h1 : σ • (τ • x - x ^ q') ∈ A.nonunits := by
      have e : σ • (τ • x - x ^ q')
          = ((σ * τ) • x - x ^ (q * q')) - ((σ • x) ^ q' - (x ^ q) ^ q') := by
        rw [smul_sub, smul_pow', mul_smul, pow_mul]
        abel
      rw [e]
      exact A.nonunits.sub_mem (h.2 x hx)
        (ValuationSubring.IsFrob.sub_pow_pow_mem_nonunits Γ A hσ hx)
    have h2 : τ • x - x ^ q' = σ⁻¹ • (σ • (τ • x - x ^ q')) := by
      rw [inv_smul_smul]
    rw [h2]
    exact A.smul_mem_nonunits_of_mem_decompositionGroup Γ (Subgroup.inv_mem _ hσ.1) h1
  · intro h
    exact ValuationSubring.IsFrob.mul Γ A hσ h

/-- *The power law for Frobenius elements.* If {lean}`σ` is a Frobenius element for {lean}`q` at
{lean}`A`, then $`\sigma^k` is a Frobenius element for $`q^k` at {lean}`A` for every
$`k : \mathbb{N}`. -/
theorem IsFrob.pow {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    {q : ℕ} {σ : Γ} (hσ : A.IsFrob Γ q σ) (k : ℕ) :
    A.IsFrob Γ (q ^ k) (σ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨Subgroup.one_mem _, fun x _ ↦ ?_⟩
    rw [one_smul, pow_one, sub_self]
    exact A.nonunits.zero_mem
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ValuationSubring.IsFrob.mul Γ A ih hσ

/-- Restricting scalars of a field automorphism preserves the Frobenius property at {lean}`A`. -/
theorem IsFrob.restrictScalars {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra S Ω] [Algebra R Ω] [IsScalarTower R S Ω]
    {A : ValuationSubring Ω} {q : ℕ} {σ : Ω ≃ₐ[S] Ω}
    (hσ : A.IsFrob (Ω ≃ₐ[S] Ω) q σ) :
    A.IsFrob (Ω ≃ₐ[R] Ω) q (σ.restrictScalars R) := by
  refine ⟨?_, fun x hx ↦ by
    simpa only [AlgEquiv.smul_def, AlgEquiv.restrictScalars_apply] using hσ.2 x hx⟩
  rw [mem_decompositionGroup_iff]
  have hdecomp := (mem_decompositionGroup_iff (Γ := Ω ≃ₐ[S] Ω) A (σ := σ)).mp hσ.1
  ext x
  simpa [mem_pointwise_smul_iff_inv_smul_mem] using SetLike.ext_iff.mp hdecomp x

/-- *The inertia group of a place of {lean}`Ω`.* The inertia group {lean}`A.inertiaGroup Γ` is
the subgroup of {lean}`Γ` formed by the Frobenius elements for $`q = 1` at {lean}`A`: the elements
of the decomposition group acting trivially on the residue field of {lean}`A`. -/
def inertiaGroup : Subgroup Γ where
  carrier := {σ | A.IsFrob Γ 1 σ}
  one_mem' := by
    refine ⟨?_, fun x _ => ?_⟩
    · exact Subgroup.one_mem _
    · rw [one_smul, pow_one, sub_self]
      exact A.nonunits.zero_mem
  mul_mem' := fun {σ τ} hσ hτ => by
    have h := ValuationSubring.IsFrob.mul Γ A hσ hτ
    rwa [mul_one] at h
  inv_mem' := fun {σ} hσ => by
    refine ⟨Subgroup.inv_mem _ hσ.1, fun x hx => ?_⟩
    have hy : σ⁻¹ • x ∈ A :=
      A.smul_mem_of_mem_decompositionGroup Γ (Subgroup.inv_mem _ hσ.1) hx
    have h := hσ.2 (σ⁻¹ • x) hy
    rw [smul_inv_smul, pow_one] at h
    rw [pow_one, ← neg_sub]
    exact A.nonunits.neg_mem h

@[simp]
theorem mem_inertiaGroup_iff {σ : Γ} : σ ∈ A.inertiaGroup Γ ↔ A.IsFrob Γ 1 σ :=
  Iff.rfl

/-- The inertia group is contained in the decomposition group. -/
theorem inertiaGroup_le_decompositionGroup : A.inertiaGroup Γ ≤ A.decompositionGroup Γ :=
  fun _σ hσ => ((A.mem_inertiaGroup_iff Γ).mp hσ).1

/-- Two Frobenius elements for the same {lean}`q` at {lean}`A` differ by an element of the inertia
group: if {lean}`σ` and {lean}`τ` are both Frobenius elements for {lean}`q` at {lean}`A`, then
$`\sigma^{-1} \cdot \tau` lies in the inertia group of {lean}`A`. -/
theorem IsFrob.inv_mul_mem_inertiaGroup {q : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ)
    (hτ : A.IsFrob Γ q τ) : σ⁻¹ * τ ∈ A.inertiaGroup Γ := by
  rw [A.mem_inertiaGroup_iff Γ]
  have h := (ValuationSubring.IsFrob.mul_iff Γ A hσ (q' := 1)).mp (by
    have e : σ * (σ⁻¹ * τ) = τ := mul_inv_cancel_left σ τ
    rw [e]
    simpa using hτ)
  exact h

/-- *The inertia group is normal in the decomposition group.* Conjugating an element
of the inertia group of {lean}`A` by an element of the decomposition group of {lean}`A` stays in
the inertia group. -/
theorem inertiaGroup.conj_mem_of_mem_decompositionGroup {σ g : Γ}
    (hσ : σ ∈ A.inertiaGroup Γ) (hg : g ∈ A.decompositionGroup Γ) :
    g * σ * g⁻¹ ∈ A.inertiaGroup Γ := by
  rw [A.mem_inertiaGroup_iff Γ] at hσ ⊢
  have h := ValuationSubring.IsFrob.conj Γ A hσ g
  rwa [(A.mem_decompositionGroup_iff Γ).mp hg] at h

/-- *The inertia group is a normal subgroup of the decomposition group.* -/
instance normal_inertiaGroup_subgroupOf_decompositionGroup :
    ((A.inertiaGroup Γ).subgroupOf (A.decompositionGroup Γ)).Normal :=
  (Subgroup.normal_subgroupOf_iff (A.inertiaGroup_le_decompositionGroup Γ)).mpr
    fun _ _ hσ hg =>
      ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup Γ A hσ hg

/-- *Conjugation of inertia groups.* The inertia group of the translated place
$`g \cdot A` is the conjugate of the inertia group of {lean}`A` by {lean}`g`. -/
theorem inertiaGroup_smul (g : Γ) :
    (g • A).inertiaGroup Γ
      = (A.inertiaGroup Γ).map (MulAut.conj g).toMonoidHom := by
  ext σ
  rw [mem_inertiaGroup_iff, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨g⁻¹ * σ * g, ?_, ?_⟩
    · rw [mem_inertiaGroup_iff]
      have h' := ValuationSubring.IsFrob.conj Γ (g • A) h g⁻¹
      simpa only [inv_smul_smul, inv_inv] using h'
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
  · rintro ⟨τ, hτ, hστ⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hστ
    have hσ : σ = g * τ * g⁻¹ := hστ.symm
    rw [mem_inertiaGroup_iff] at hτ
    rw [hσ]
    exact ValuationSubring.IsFrob.conj Γ A hτ g

/-- *A Frobenius element on roots of unity.* If {lean}`σ` is a Frobenius element for {lean}`q` at
{lean}`A` and {lean}`N` is a unit at {lean}`A` ($`v(N) = 1`), then $`\sigma \cdot \zeta = \zeta^q`
for every {lean}`N`-th root of unity {lean}`ζ`. -/
theorem IsFrob.smul_eq_pow_of_pow_eq_one {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) {N : ℕ}
    (hN : A.valuation N = 1) {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ ^ q := by
  simpa using A.valuation.eq_pow_of_sub_pow_lt_one
    (σ := MulSemiringAction.toRingEquiv Γ Ω σ) hN hζ fun x hx ↦ by
      simpa only [MulSemiringAction.toRingEquiv_apply_apply] using
        IsFrob.valuation_smul_sub_pow_lt_one Γ A h x hx

/-- *Inertia fixes roots of unity of order prime to the residue characteristic.* An element of
the inertia group of {lean}`A` fixes every {lean}`N`-th root of unity, if $`v(N) = 1`. -/
theorem smul_eq_of_mem_inertiaGroup_of_pow_eq_one {σ : Γ} (h : σ ∈ A.inertiaGroup Γ) {N : ℕ}
    (hN : A.valuation N = 1) {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ := by
  simpa using IsFrob.smul_eq_pow_of_pow_eq_one Γ A ((A.mem_inertiaGroup_iff Γ).1 h) hN hζ

/-! ### Frobenius elements along equivariant ring maps -/

/-- The decomposition group of {lean}`A` is the stabilizer of the set {lean}`A`: the coercion of
valuation subrings to sets is injective and equivariant. -/
theorem decompositionGroup_eq_stabilizer_coe :
    A.decompositionGroup Γ = MulAction.stabilizer Γ (A : Set Ω) := by
  have h := TauCeti.MulAction.stabilizer_eq_of_injective (G := Γ)
    (fun B : ValuationSubring Ω ↦ (B : Set Ω)) SetLike.coe_injective fun g ↦ coe_pointwise_smul g A
  beta_reduce at h
  -- `decompositionGroup` is by definition the stabilizer of `A`.
  rw [h, decompositionGroup]

/-- An element lies in the decomposition group of {lean}`A` exactly when its action preserves
membership in {lean}`A` in both directions. -/
theorem mem_decompositionGroup_iff_forall {σ : Γ} :
    σ ∈ A.decompositionGroup Γ ↔ ∀ x : Ω, σ • x ∈ A ↔ x ∈ A := by
  rw [decompositionGroup_eq_stabilizer_coe, MulAction.mem_stabilizer_set]
  simp only [SetLike.mem_coe]

section Comap

variable {Γ} {Ω' Γ' : Type*} [Field Ω'] [Group Γ'] [MulSemiringAction Γ' Ω'] {f : Ω →+* Ω'}

/-- *Decomposition groups along an intertwining pair.* If {lean}`f : Ω →+* Ω'` intertwines
$`\sigma \in \Gamma` with $`\tau \in \Gamma'`, that is $`f (\sigma \cdot x) = \tau \cdot f x` for
all $`x`, and {lean}`τ` lies in the decomposition group of a place {lean}`A'` of {lean}`Ω'`, then
{lean}`σ` lies in the decomposition group of the pulled-back place {lean}`A'.comap f`. -/
theorem mem_decompositionGroup_comap {σ : Γ} {τ : Γ'} (hf : ∀ x : Ω, f (σ • x) = τ • f x)
    {A' : ValuationSubring Ω'} (h : τ ∈ A'.decompositionGroup Γ') :
    σ ∈ (A'.comap f).decompositionGroup Γ :=
  (mem_decompositionGroup_iff_forall Γ _).2 fun x ↦ by
    rw [mem_comap, mem_comap, hf]
    exact (mem_decompositionGroup_iff_forall Γ' A').1 h (f x)

/-- *Frobenius elements along an intertwining pair.* If {lean}`f : Ω →+* Ω'` intertwines
$`\sigma \in \Gamma` with $`\tau \in \Gamma'` and {lean}`τ` is a Frobenius element for {lean}`q` at
a place {lean}`A'` of {lean}`Ω'`, then {lean}`σ` is a Frobenius element for {lean}`q` at the
pulled-back place {lean}`A'.comap f`. -/
theorem IsFrob.comap {σ : Γ} {τ : Γ'} (hf : ∀ x : Ω, f (σ • x) = τ • f x)
    {A' : ValuationSubring Ω'} {q : ℕ} (h : A'.IsFrob Γ' q τ) : (A'.comap f).IsFrob Γ q σ := by
  refine ⟨mem_decompositionGroup_comap hf h.1, fun x hx ↦ ?_⟩
  rw [mem_nonunits_comap, map_sub, hf, map_pow]
  exact h.2 _ (mem_comap.1 hx)

/-- Decomposition groups along equivariant ring maps: if {lean}`f : Ω →+* Ω'` is equivariant along a
group homomorphism {lean}`φ : Γ →* Γ'`, the preimage under {lean}`φ` of the decomposition group of a
place {lean}`A'` of {lean}`Ω'` lies in the decomposition group of the pulled-back place
{lean}`A'.comap f`. -/
theorem comap_decompositionGroup_le {φ : Γ →* Γ'} (hf : ∀ (σ : Γ) (x : Ω), f (σ • x) = φ σ • f x)
    (A' : ValuationSubring Ω') :
    (A'.decompositionGroup Γ').comap φ ≤ (A'.comap f).decompositionGroup Γ :=
  fun σ h ↦ mem_decompositionGroup_comap (hf σ) (Subgroup.mem_comap.1 h)

/-- Inertia groups along equivariant ring maps: if {lean}`f : Ω →+* Ω'` is equivariant along a group
homomorphism {lean}`φ : Γ →* Γ'`, the preimage under {lean}`φ` of the inertia group of a place
{lean}`A'` of {lean}`Ω'` lies in the inertia group of the pulled-back place {lean}`A'.comap f`. -/
theorem comap_inertiaGroup_le {φ : Γ →* Γ'} (hf : ∀ (σ : Γ) (x : Ω), f (σ • x) = φ σ • f x)
    (A' : ValuationSubring Ω') : (A'.inertiaGroup Γ').comap φ ≤ (A'.comap f).inertiaGroup Γ :=
  fun σ h ↦ (mem_inertiaGroup_iff Γ _).2
    (IsFrob.comap (hf σ) ((mem_inertiaGroup_iff Γ' A').1 (Subgroup.mem_comap.1 h)))

end Comap

end ValuationSubring
