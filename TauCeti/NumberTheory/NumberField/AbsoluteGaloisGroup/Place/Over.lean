/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import scripts.DocRoles

set_option doc.verso true

/-!
# Places of a fixed closure above a prime

Let $`K` be a number field, $`\Omega` a field over $`K` (for instance a fixed algebraic closure
$`\Omega` of $`\mathbb{Q}`, with every number field read as a subfield of $`\Omega`), and $`A` a
valuation subring of $`\Omega`. This file sets up the vocabulary of places of $`\Omega` _above_ a
finite place $`v` of $`K` (a nonzero prime of $`\mathcal{O} K`, bundled as a
{forward_lean (ns := IsDedekindDomain.HeightOneSpectrum)}`HeightOneSpectrum`):

* {forward}`ValuationSubring.LiesOver` for $`A` and $`v`: $`A` lies over $`v`, that is
  $`\mathcal{O} K \cap \mathfrak{m}_A = v`. This is the centred valuation subring predicate
  {name}`ValuationSubring.IsCenteredAt` for $`\mathcal{O} K` and
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v`, so its calculus (uniqueness of the
  centre, the valuation criteria, equivariance) is the
  {name (full := ValuationSubring.IsCenteredAt)}`IsCenteredAt` API.

The number-field statements proved here are: membership in
{forward (full := ValuationSubring.LiesOver)}`LiesOver` only needs the nonunit condition on the
integers of $`K` ({forward}`ValuationSubring.liesOver_iff`); a place of $`\Omega` lies over at most
one $`v` ({forward}`ValuationSubring.LiesOver.unique`); on $`K`, the valuation of a place over $`v`
is equivalent to the $`v`-adic valuation ({forward}`ValuationSubring.LiesOver.isEquiv`), so
$`A \cap K` is the valuation ring of $`v` ({forward}`ValuationSubring.LiesOver.comap_eq`): an
element of $`K` lies in $`A`, is a unit of $`A`, or lies in the maximal ideal of $`A` exactly when
it does so at $`v` ({forward}`ValuationSubring.LiesOver.algebraMap_mem_iff`,
{forward}`ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff`,
{forward}`ValuationSubring.LiesOver.algebraMap_mem_nonunits_iff`), and its uniformisers are those of
$`v` ({forward}`ValuationSubring.LiesOver.irreducible_iff`); every $`v` has a place of $`\Omega`
above it ({forward}`IsDedekindDomain.HeightOneSpectrum.exists_liesOver`); a valuation subring whose
valuation is nontrivial on $`K` lies over some $`v` ({forward}`ValuationSubring.exists_liesOver`),
so for $`\Omega` algebraic over $`K` every valuation subring $`A \ne \Omega`, that is every finite
place of $`\Omega`, lies over some $`v` ({forward}`ValuationSubring.exists_liesOver_of_ne_top`);
translating a place by an automorphism fixing $`K` keeps it over the same $`v`
({forward}`ValuationSubring.LiesOver.smul_algEquiv`); the centre of a place over $`v` on the
integral closure of $`\mathcal{O} K` in $`\Omega` contracts to $`v`
({forward}`ValuationSubring.LiesOver.under_centerIdeal_integralClosure`); and a place over a prime
of an extension field $`L` lies over the prime of $`K` below it
({forward}`ValuationSubring.LiesOver.under`).

What is _not_ in this file: the transitivity of the Galois action on the places above $`v` is
already in the library for the algebraic closure
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring")}`TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt`),
and the $`efg` formula for finite Galois extensions is
{name (scope := "Mathlib.NumberTheory.RamificationInertia.Galois")}`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`;
the prime induced by an embedding into a $`p`-adic field, with its extension to completions, is
{name (scope := "TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding")}`RingHom.padicPrime`
and
{name (scope := "TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding")}`RingHom.adicCompletionExtension`
in {module -checked}`TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding`; the finiteness
of the ramification set (an open subgroup contains almost all inertia groups) needs the profinite
topology and open subgroups of the Galois group.

## Provenance

The definition and statements follow the source's place-over predicate, its uniqueness lemma, its
Galois-equivariance lemma, the source's lemma that a finite place lies over the place it induces and
the source's existence lemma for places over a valuation different from one in
[src/Lib/ClassField/Places/ValuationSubrings.lean][ValuationSubrings] and
[src/Lib/ClassField/Places/GaloisDefs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/ClassField/Places/GaloisDefs.lean)
of grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), restated with Tau Ceti's centred valuation subrings ({name}`ValuationSubring.IsCenteredAt`) in
place of the file's own finite-place type.

[ValuationSubrings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/ValuationSubrings.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ValuationSubring

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω)
  {v w : HeightOneSpectrum (𝓞 K)}

/-- An integer of {lean}`K` maps into every valuation subring of {lean}`Ω`. -/
@[simp]
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap (𝓞 K) Ω x ∈ A :=
  A.mem_of_isIntegral_int (Algebra.IsIntegral.isIntegral (R := ℤ) x).algebraMap

/-- *A place of {lean}`Ω` above a prime of {lean}`K`.* The valuation subring {lean}`A` of {lean}`Ω`
_lies over_ the finite place {lean}`v` of {lean}`K` if it is centred at {lean}`v`: an integer of
{lean}`K` is a nonunit of {lean}`A` exactly when it lies in {lean}`v`, that is
$`\mathcal{O} K \cap \mathfrak{m}_A = v`. -/
abbrev LiesOver (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  A.IsCenteredAt v.asIdeal

/-- {lean}`A` lies over {lean}`v` exactly when an integer of {lean}`K` is a nonunit of {lean}`A`
precisely when it lies in {lean}`v`; the other condition of {name}`IsCenteredAt`, that {lean}`A`
contains the integers of {lean}`K`, always holds
({name}`ValuationSubring.algebraMap_ringOfIntegers_mem`). -/
theorem liesOver_iff :
    A.LiesOver v ↔ ∀ x : 𝓞 K, algebraMap (𝓞 K) Ω x ∈ A.nonunits ↔ x ∈ v.asIdeal :=
  ⟨fun h ↦ h.algebraMap_mem_nonunits_iff, fun h ↦ ⟨A.algebraMap_ringOfIntegers_mem, h⟩⟩

/-- *A place of {lean}`Ω` lies over at most one prime of {lean}`K`.* -/
theorem LiesOver.unique (h : A.LiesOver v) (h' : A.LiesOver w) : v = w :=
  HeightOneSpectrum.ext (IsCenteredAt.unique h h')

/-- *$`A \cap K` is the valuation ring of {lean}`v`.* If {lean}`A` lies over {lean}`v`, the
valuation subring $`A \cap K` of {lean}`K` is the valuation ring of the {lean}`v`-adic valuation:
both are centred at {lean}`v`, and {lean}`𝓞 K` localized at {lean}`v` is a valuation ring. -/
theorem LiesOver.comap_eq [NumberField K] (h : A.LiesOver v) :
    A.comap (algebraMap K Ω) = (v.valuation K).valuationSubring :=
  h.comap.eq v.isCenteredAt_valuationSubring

/-- *On {lean}`K`, a place over {lean}`v` is the {lean}`v`-adic place.* The valuation of {lean}`A`,
restricted to {lean}`K`, is equivalent to the {lean}`v`-adic valuation: $`A \cap K` is the
localization of {lean}`𝓞 K` at {lean}`v`, so an element of {lean}`K` lies in {lean}`A`, is a unit of
{lean}`A`, or lies in its maximal ideal exactly when it does so at {lean}`v`. -/
theorem LiesOver.isEquiv [NumberField K] (h : A.LiesOver v) :
    (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
    valuationSubring_valuation]
  exact h.comap_eq

/-- *Integrality at a place over {lean}`v`.* If {lean}`A` lies over {lean}`v`, an element of
{lean}`K` lies in {lean}`A` exactly when it is integral at {lean}`v`, that is $`v x \le 1`. -/
theorem LiesOver.algebraMap_mem_iff [NumberField K] (h : A.LiesOver v) (x : K) :
    algebraMap K Ω x ∈ A ↔ v.valuation K x ≤ 1 := by
  rw [← A.valuation_le_one_iff]
  exact h.isEquiv.le_one_iff_le_one

/-- *Units at a place over {lean}`v`.* If {lean}`A` lies over {lean}`v`, an element of {lean}`K` is
a unit of {lean}`A`, that is has valuation $`1`, exactly when it is a unit at {lean}`v`. -/
theorem LiesOver.valuation_algebraMap_eq_one_iff [NumberField K] (h : A.LiesOver v) (x : K) :
    A.valuation (algebraMap K Ω x) = 1 ↔ v.valuation K x = 1 :=
  h.isEquiv.eq_one_iff_eq_one

/-- *The maximal ideal at a place over {lean}`v`.* If {lean}`A` lies over {lean}`v`, an element of
{lean}`K` is a nonunit of {lean}`A`, that is lies in the maximal ideal of {lean}`A`, exactly when
{lean}`v.valuation K x < 1`. -/
theorem LiesOver.algebraMap_mem_nonunits_iff [NumberField K] (h : A.LiesOver v) (x : K) :
    algebraMap K Ω x ∈ A.nonunits ↔ v.valuation K x < 1 := by
  rw [A.mem_nonunits_iff]
  exact h.isEquiv.lt_one_iff_lt_one

/-- *Uniformisers at a place over {lean}`v`.* If {lean}`A` lies over {lean}`v`, an element {lean}`π`
of $`A \cap K` is a uniformiser (an irreducible element) of the discrete valuation ring $`A \cap K`
exactly when it is a uniformiser at {lean}`v`, that is $`v \pi = \exp (-1)`. -/
theorem LiesOver.irreducible_iff [NumberField K] (h : A.LiesOver v) {π : K}
    (hπ : π ∈ A.comap (algebraMap K Ω)) :
    Irreducible (⟨π, hπ⟩ : A.comap (algebraMap K Ω)) ↔ v.valuation K π = WithZero.exp (-1) :=
  v.irreducible_iff_valuation_eq_exp_neg_one_of_eq h.comap_eq _

/-- *A valuation subring nontrivial on {lean}`K` lies over some prime of {lean}`K`*: the centre of
its valuation on {lean}`𝓞 K` is a nonzero prime, bundled as a {name}`HeightOneSpectrum`. -/
theorem exists_liesOver [NumberField K]
    (hnt : ∃ x : K, x ≠ 0 ∧ A.valuation (algebraMap K Ω x) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.LiesOver v := by
  have hR : ∀ b : 𝓞 K, (A.valuation.comap (algebraMap K Ω)) (algebraMap (𝓞 K) K b) ≤ 1 :=
    fun b ↦ (A.valuation_le_one_iff _).mpr <|
      IsScalarTower.algebraMap_apply (𝓞 K) K Ω b ▸ A.algebraMap_ringOfIntegers_mem b
  have : (A.valuation.comap (algebraMap K Ω)).IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one _).mpr (by simpa [Valuation.comap_apply] using hnt)
  refine ⟨Valuation.heightOneSpectrum (𝓞 K) _ hR, (A.liesOver_iff).mpr fun b ↦ ?_⟩
  rw [Valuation.asIdeal_heightOneSpectrum, ValuationSubring.mem_nonunits_iff,
    Valuation.mem_centerIdeal, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]

/-- *Every finite place of an algebraic extension lies over a prime of {lean}`K`.* For {lean}`Ω`
algebraic over the number field {lean}`K`, a valuation subring $`A \ne \Omega` lies over some prime
$`v` of {lean}`𝓞 K`: its valuation is nontrivial on {lean}`K` by
{name}`ValuationSubring.eq_top_of_forall_algebraMap_mem`, so {name}`exists_liesOver` applies. -/
theorem exists_liesOver_of_ne_top [NumberField K] [Algebra.IsAlgebraic K Ω] (hA : A ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.LiesOver v := by
  refine A.exists_liesOver (not_forall_not.1 fun hnt ↦
    hA (A.eq_top_of_forall_algebraMap_mem (k := K) fun x ↦ ?_))
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    exact A.zero_mem
  -- `x⁻¹` has valuation at least `1`, so `x` has valuation at most `1`.
  have h1 : 1 ≤ A.valuation (algebraMap K Ω x⁻¹) :=
    not_lt.1 fun hlt ↦ hnt x⁻¹ ⟨inv_ne_zero hx, hlt⟩
  rw [map_inv₀, map_inv₀, one_le_inv₀ (A.valuation.pos_iff.2 ((map_ne_zero _).2 hx))] at h1
  exact (A.valuation_le_one_iff _).1 h1

/-- *Translates of a place over {lean}`v` by {lean}`K`-automorphisms of {lean}`Ω` lie over
{lean}`v`.* An automorphism of {lean}`Ω` over {lean}`K` fixes the image of {lean}`K`, so
$`g \cdot A` lies over the same prime as {lean}`A`. -/
theorem LiesOver.smul_algEquiv (h : A.LiesOver v) (g : Ω ≃ₐ[K] Ω) :
    (g • A).LiesOver v :=
  h.smul_of_forall_smul_algebraMap fun x ↦ by
    rw [AlgEquiv.smul_def, IsScalarTower.algebraMap_apply (𝓞 K) K Ω, g.commutes]

/-- The centre of a place {lean}`A` above {lean}`v`, on the integral closure of {lean}`𝓞 K` in
{lean}`Ω`, lies over {lean}`v`: its contraction to {lean}`𝓞 K` is {lean}`v`. -/
theorem LiesOver.under_centerIdeal_integralClosure (h : A.LiesOver v) :
    (A.valuation.centerIdeal (integralClosure (𝓞 K) Ω)
      A.valuation_algebraMap_integralClosure_le_one).under (𝓞 K) = v.asIdeal :=
  (A.isCenteredAt_centerIdeal _).under.unique h

section Tower

variable {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
  {u : HeightOneSpectrum (𝓞 L)}

/-- *A place over a prime of an extension lies over the prime below it.* If {lean}`A` lies over the
prime {lean}`u` of {lean}`L`, then {lean}`A` lies over the prime of {lean}`K` below {lean}`u`. -/
theorem LiesOver.under (h : A.LiesOver u) : A.LiesOver (u.under (𝓞 K)) := by
  -- The integers of `K` reach `Ω` through `K → L → Ω`, hence through those of `L`.
  have : IsScalarTower (𝓞 K) (𝓞 L) Ω := .of_algebraMap_eq fun b ↦ by
    simp only [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, IsScalarTower.algebraMap_apply K L Ω,
      IsScalarTower.algebraMap_apply (𝓞 L) L Ω, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact IsCenteredAt.under h

end Tower

end ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- *Every prime of {lean}`K` has a place of {lean}`Ω` above it.* -/
theorem exists_liesOver (v : HeightOneSpectrum (𝓞 K)) :
    ∃ A : ValuationSubring Ω, A.LiesOver v := by
  have hinj : Function.Injective (algebraMap (𝓞 K) Ω) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K Ω]
    exact (algebraMap K Ω).injective.comp RingOfIntegers.coe_injective
  obtain ⟨A, hmem, hnon⟩ := (algebraMap (𝓞 K) Ω).exists_valuationSubring_mem_and_mem_nonunits_iff
    v.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  exact ⟨A, hmem, hnon⟩

end IsDedekindDomain.HeightOneSpectrum
