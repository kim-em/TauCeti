/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import TauCeti.Topology.Algebra.ValuativeRel.Integer
import TauCeti.Topology.Algebra.IsUniformGroup.Subring
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic descriptions of the valuation topology

Let $`K` be a field whose topology is induced by its valuative relation, and let
$`\varpi \in \mathcal{O}[K]` be a nonzero topologically nilpotent element, a _pseudo-uniformizer_.
The valuation may have any rank. This file proves that the subspace topology of $`\mathcal{O}[K]` is
its $`\varpi`-adic topology, and reads the consequence back in $`K`: the ideals
$`\varpi^n \mathcal{O}[K]` form a neighbourhood basis of $`0` in $`K`. When $`K` is complete,
$`\mathcal{O}[K]` is therefore $`\varpi`-adically complete. The motivating case of higher rank is
the residue field $`k(x)` of a point $`x` of an adic space with a topologically nilpotent unit
$`\varpi` near $`x`, whose valuation topology is thus the $`\varpi`-adic one.

When $`\mathcal{O}[K]` is a discrete valuation ring, a uniformizer is such a $`\varpi` and generates
$`\mathcal{m}[K]`; a nonarchimedean local field is the motivating example. Then the subspace
topology of $`\mathcal{O}[K]` is its $`\mathcal{m}[K]`-adic topology, and the powers
$`\mathcal{m}[K]^n` form a neighbourhood basis of $`0` in $`K` consisting of open additive
subgroups, which are moreover compact when $`\mathcal{O}[K]` is.

So near $`0` the topology of $`K` is described by the ideals of $`\mathcal{O}[K]` alone, with no
reference to the value group. For a local field this is the additive counterpart of the statement
that the unit filtration $`U(K,n)` is a neighbourhood basis of $`1` in $`K^x`
({name (scope := "TauCeti.NumberTheory.LocalField.UnitFiltration.Basic")}`TauCeti.hasBasis_nhds_one_unitFiltration`).

## Main results

* {forward}`IsTopologicallyNilpotent.isAdic_span_singleton`: for a nonzero topologically nilpotent
  $`\varpi`, the topology of $`\mathcal{O}[K]` is the $`\varpi`-adic topology.
* {forward}`IsTopologicallyNilpotent.hasBasis_nhds_zero_span_singleton_pow`: the images in $`K` of
  the ideals $`(\varpi)^n` form a neighbourhood basis of $`0` in $`K`.
* {forward}`IsTopologicallyNilpotent.isAdicComplete_span_singleton`: when $`K` is complete,
  $`\mathcal{O}[K]` is $`\varpi`-adically complete.
* {forward}`Irreducible.exists_valuation_pow_lt` and
  {forward}`Irreducible.isTopologicallyNilpotent_coe`: the valuations of the powers of a uniformizer
  eventually drop below any nonzero value, so a uniformizer is topologically nilpotent.
* {forward}`TauCeti.isAdic_maximalIdeal`: if $`\mathcal{O}[K]` is a discrete valuation ring, the
  topology of $`\mathcal{O}[K]` is the $`\mathcal{m}[K]`-adic topology.
* {forward}`TauCeti.isAdicComplete_maximalIdeal`: when moreover $`K` is complete, $`\mathcal{O}[K]`
  is $`\mathcal{m}[K]`-adically complete.
* {forward}`TauCeti.hasBasis_nhds_zero_maximalIdeal_pow`: the images in $`K` of the powers
  $`\mathcal{m}[K]^n` form a neighbourhood basis of $`0` in $`K`.
* {forward}`TauCeti.isOpen_image_maximalIdeal_pow` and
  {forward}`TauCeti.isCompact_image_maximalIdeal_pow`: each of these images is open in $`K`, and
  compact when $`\mathcal{O}[K]` is.

For a nonarchimedean local field the remaining point-set facts are Mathlib's: $`\mathcal{O}[K]` is
open ({name}`Valuation.isOpen_integer`) and compact (a {name}`CompactSpace` instance), it is
$`\mathcal{m}[K]`-adically complete (an {name}`IsAdicComplete` instance), and $`K^x` is locally
compact.

The proof outline for {forward}`IsTopologicallyNilpotent.isAdic_span_singleton` follows
{name (scope := "TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion")}`IsDedekindDomain.HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers`,
adapted from the {name}`Valued` setting of an adic completion to the {name}`ValuativeRel` setting of
$`K`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter II, §1.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §§4–5.
-/

public section

open Filter Topology ValuativeRel IsLocalRing

namespace TauCeti

/-! ### Pseudo-uniformizers -/

section PseudoUniformizer

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]
  {ϖ : 𝒪[K]}

/-- *The topology of $`\mathcal{O}[K]` is the {lean}`ϖ`-adic topology* for a nonzero topologically
nilpotent {lean}`ϖ`: the powers $`(\varpi)^n` are open, and every neighbourhood of $`0` in
$`\mathcal{O}[K]` contains one of them. The valuation may have any rank. -/
theorem _root_.IsTopologicallyNilpotent.isAdic_span_singleton
    (hϖ : IsTopologicallyNilpotent (ϖ : K)) (hϖ0 : ϖ ≠ 0) :
    IsAdic (Ideal.span {ϖ}) := by
  -- `x ∈ (ϖ) ^ n` exactly when `v(x) ≤ v(ϖ) ^ n`, as `𝒪[K]` is a valuation ring.
  have hmem (n : ℕ) (x : 𝒪[K]) :
      x ∈ Ideal.span {ϖ} ^ n ↔ valuation K (x : K) ≤ valuation K (ϖ : K) ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      (Valuation.integer.integers (valuation K)).dvd_iff_le]
    simp [Algebra.algebraMap_ofSubsemiring_apply]
  have hϖv : valuation K (ϖ : K) ≠ 0 := by simpa using hϖ0
  have hbasis := IsValuativeTopology.hasBasis_nhds_zero K
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · -- `(ϖ) ^ n` contains the preimage of the open ball of radius `v(ϖ) ^ n`.
    refine (Ideal.span {ϖ} ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hball : {x : K | valuation K x < valuation K (ϖ : K) ^ n} ∈ 𝓝 (0 : K) :=
      hbasis.mem_of_mem (i := Units.mk0 _ hϖv ^ n) trivial
    exact mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hball)
      fun x hx ↦ (hmem n x).mpr (le_of_lt hx)
  · -- `s` contains the trace of a ball of some radius `γ`, which contains some `ϖ ^ n`.
    obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).mp hs
    obtain ⟨γ, -, hγ⟩ := hbasis.mem_iff.mp ht
    obtain ⟨n, hn⟩ := hϖ.exists_pow_mem_of_mem_nhds (hbasis.mem_of_mem (i := γ) trivial)
    refine ⟨n, fun x hx ↦ hts <| hγ <| ((hmem n x).mp hx).trans_lt ?_⟩
    simpa using hn

/-- *The powers of a nonzero topologically nilpotent {lean}`ϖ` form a neighbourhood basis of $`0` in
{lean}`K`*: a subset of {lean}`K` is a neighbourhood of $`0` exactly when it contains
$`\varpi^n \mathcal{O}[K]` for some $`n`. -/
theorem _root_.IsTopologicallyNilpotent.hasBasis_nhds_zero_span_singleton_pow
    (hϖ : IsTopologicallyNilpotent (ϖ : K)) (hϖ0 : ϖ ≠ 0) :
    (𝓝 (0 : K)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((↑) : 𝒪[K] → K) '' ((Ideal.span {ϖ} ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  have h := ((hϖ.isAdic_span_singleton hϖ0).hasBasis_nhds_zero).map ((↑) : 𝒪[K] → K)
  rwa [map_nhds_subtypeVal, ZeroMemClass.coe_zero,
    nhdsWithin_eq_nhds.mpr (((valuation K).isOpen_integer).mem_nhds (zero_mem _))] at h

/-- In a complete valued field {lean}`K`, the valuation ring $`\mathcal{O}[K]` is {lean}`ϖ`-adically
complete for every topologically nilpotent {lean}`ϖ`. -/
theorem _root_.IsTopologicallyNilpotent.isAdicComplete_span_singleton {K : Type*} [Field K]
    [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
    [CompleteSpace K] {ϖ : 𝒪[K]}
    (hϖ : IsTopologicallyNilpotent (ϖ : K)) :
    IsAdicComplete (Ideal.span {ϖ}) 𝒪[K] := by
  rcases eq_or_ne ϖ 0 with rfl | hϖ0
  · -- every ring is complete for the zero ideal
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  · exact (hϖ.isAdic_span_singleton hϖ0).isAdicComplete_iff.2
      ⟨completeSpace_integer K, inferInstance⟩

end PseudoUniformizer

/-! ### Discrete valuation rings -/

variable {K : Type*} [Field K] [ValuativeRel K] [IsDiscreteValuationRing 𝒪[K]]

/-- The valuations of the powers of a uniformizer {lean}`π` of {lean}`K` eventually drop below any
nonzero value of the valuation. -/
theorem _root_.Irreducible.exists_valuation_pow_lt {π : 𝒪[K]} (hπ : Irreducible π)
    (γ : (ValueGroupWithZero K)ˣ) : ∃ n : ℕ, valuation K (π : K) ^ n < γ := by
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero K)
  rw [← hc]
  by_cases hcO : valuation K c ≤ 1
  · -- An integral `c ≠ 0` is `u π ^ m` for a unit `u` of `𝒪[K]`, so `v(π ^ (m + 1)) < v(c)`.
    have hc0 : (⟨c, hcO⟩ : 𝒪[K]) ≠ 0 := by
      rintro h
      have : c = 0 := congrArg Subtype.val h
      exact γ.ne_zero (by simpa [this] using hc.symm)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hπ
    have hu1 : valuation K ((u : 𝒪[K]) : K) = 1 :=
      (Valuation.integer.integers (valuation K)).valuation_unit u
    have hcu : valuation K c = valuation K (π : K) ^ m := by
      have := congrArg (fun x : 𝒪[K] ↦ valuation K (x : K)) hu
      simpa [hu1] using this
    refine ⟨m + 1, ?_⟩
    rw [hcu, pow_succ]
    exact mul_lt_of_lt_one_right
      (pow_pos (pos_iff_ne_zero.mpr (by simpa using hπ.ne_zero)) m) hπ1
  · -- A non-integral `c` has `v(π) < 1 < v(c)`.
    exact ⟨1, (pow_one (valuation K (π : K))).symm ▸ hπ1.trans (not_le.mp hcO)⟩

variable [TopologicalSpace K] [IsValuativeTopology K]

/-- A uniformizer {lean}`π` of {lean}`K` is topologically nilpotent. -/
theorem _root_.Irreducible.isTopologicallyNilpotent_coe {π : 𝒪[K]} (hπ : Irreducible π) :
    IsTopologicallyNilpotent (π : K) := by
  refine (IsValuativeTopology.hasBasis_nhds_zero K).tendsto_right_iff.mpr fun γ _ ↦ ?_
  obtain ⟨n, hn⟩ := hπ.exists_valuation_pow_lt γ
  refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
  rw [Set.mem_ofPred_eq, map_pow]
  exact (pow_le_pow_right_of_le_one (Valuation.integer.v_irreducible_lt_one hπ).le hm).trans_lt hn

variable (K)

/-- *The topology of $`\mathcal{O}[K]` is the $`\mathcal{m}[K]`-adic topology*: the powers
$`\mathcal{m}[K]^n` are open, and every neighbourhood of $`0` in $`\mathcal{O}[K]` contains one of
them. -/
theorem isAdic_maximalIdeal : IsAdic 𝓂[K] := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [hπ.maximalIdeal_eq]
  exact hπ.isTopologicallyNilpotent_coe.isAdic_span_singleton hπ.ne_zero

/-- *The powers of the maximal ideal form a neighbourhood basis of $`0` in {lean}`K`*: a subset of
{lean}`K` is a neighbourhood of $`0` exactly when it contains $`\mathcal{m}[K]^n` for some $`n`. -/
theorem hasBasis_nhds_zero_maximalIdeal_pow :
    (𝓝 (0 : K)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((↑) : 𝒪[K] → K) '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [hπ.maximalIdeal_eq]
  exact hπ.isTopologicallyNilpotent_coe.hasBasis_nhds_zero_span_singleton_pow hπ.ne_zero

/-- Each power $`\mathcal{m}[K]^n` of the maximal ideal is open in {lean}`K`. -/
theorem isOpen_image_maximalIdeal_pow (n : ℕ) :
    IsOpen (((↑) : 𝒪[K] → K) '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) :=
  ((valuation K).isOpen_integer).isOpenMap_subtypeVal _ ((isAdic_maximalIdeal K).isOpen_pow n)

/-- If $`\mathcal{O}[K]` is compact, as for a nonarchimedean local field, then each power
$`\mathcal{m}[K]^n` of the maximal ideal is compact in {lean}`K`. -/
theorem isCompact_image_maximalIdeal_pow [CompactSpace 𝒪[K]] (n : ℕ) :
    IsCompact (((↑) : 𝒪[K] → K) '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) :=
  ((isAdic_maximalIdeal K).isClosed_pow n).isCompact.image continuous_subtypeVal

/-- In a complete discretely valued field {lean}`K`, the valuation ring $`\mathcal{O}[K]` is
$`\mathcal{m}[K]`-adically complete. Together with
{name (scope := "TauCeti.RingTheory.Henselian.Basic")}`IsAdicComplete.henselianLocalRing`, this
makes $`\mathcal{O}[K]` a Henselian local ring without any local-compactness hypothesis on
{lean}`K`. -/
theorem isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
    [IsDiscreteValuationRing 𝒪[K]] :
    IsAdicComplete 𝓂[K] 𝒪[K] :=
  (isAdicComplete_iff 𝓂[K] 𝒪[K]).2 ⟨inferInstance, (isAdic_maximalIdeal K).isPrecomplete_iff.2
    (completeSpace_integer K)⟩

end TauCeti
