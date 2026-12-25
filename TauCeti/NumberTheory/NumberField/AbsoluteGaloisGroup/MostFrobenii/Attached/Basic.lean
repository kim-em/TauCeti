/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Representations attached to a system of polynomials along most Frobenii

Let $`F` be a field, $`G_F` = {name}`Field.absoluteGaloisGroup` $`F`, $`K` a topological field and
$`P : \operatorname{HeightOneSpectrum}(\mathcal{O}_F) \to K[X]` a system of polynomials indexed by
the finite places of $`F`. A finite-dimensional continuous representation $`\rho` of a topological
monoid $`H`, read in $`G_F` through a map $`j : H \to G_F`, is _attached_ to $`P` if it is
semisimple, $`j` is open, and for every neighborhood $`U` of $`0` in $`K`, for most Frobenius data
$`(w, Q, s)` (the filter {name}`TauCeti.GaloisRep.mostFrobenii` of $`F`), every $`x : H` with
$`j(x) = s` and every $`i`, the $`i`-th coefficient of $`\det(X - \rho(x)) - P(w)` lies in $`U`.
Over a normed field this is the source's condition: for every $`\eta > 0`, along most Frobenii the
coefficient sup norm $`\operatorname{supNorm}(\det(X - \rho(x)) - P(w))` is at most $`\eta`
({forward}`TauCeti.ContinuousRep.isAttached_iff_supNorm_le`).

This replaces *the characteristic polynomial of a geometric Frobenius at $`w` is $`P(w)` for almost
all $`w`*: attachment along most Frobenii determines the characteristic polynomials, hence the
traces, of $`\rho` at every point where most Frobenii is a proper filter, when $`K` is a Hausdorff
topological ring and $`M` carries the module topology.

## Main definitions

* {forward}`TauCeti.ContinuousRep.IsAttached` applied to ρ, P and j: $`\rho`, read through $`j`, is
  attached to $`P`.

## Main results

* {forward}`TauCeti.ContinuousRep.isAttached_iff_supNorm_le`: over a normed field, attachment is the
  uniform $`\eta`-bound on the coefficient sup norm.
* {forward}`TauCeti.ContinuousRep.IsAttached.congr`: attachment only depends on $`P` along most
  Frobenii.
* {forward}`TauCeti.ContinuousRep.IsAttached.of_eventually_charpoly_eq`: exact agreement of
  characteristic polynomials along most Frobenii gives attachment.
* {forward}`TauCeti.ContinuousRep.IsAttached.isOpen_subgroup`: the domain subgroup of a
  representation attached along {name}`Subgroup.subtype` of $`S` is open in $`G_F`.
* {forward}`TauCeti.ContinuousRep.IsAttached.eventually_coeff_mem_mostFrobeniiAt`: the fiberwise
  approximation along most Frobenii at any $`g`, in the form taken by the lemmas of
  {module}`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly`.
* {forward}`TauCeti.ContinuousRep.IsAttached.tendsto_charpoly_coeff`: the $`i`-th coefficient of
  $`P(w)` tends to that of $`\det(X - \rho(x))` along most Frobenii at $`j(x)`.
* {forward}`TauCeti.ContinuousRep.IsAttached.charpoly_eq`: two representations attached to $`P` have
  the same characteristic polynomial at $`x`, $`x'` with $`j(x) = j'(x')`, if most Frobenii at
  $`j(x)` is proper, $`K` is a Hausdorff topological ring and $`M`, $`N` carry the module topology.
* {forward}`TauCeti.ContinuousRep.IsAttached.trace_eq`: under the same hypotheses, the traces agree.

## Implementation notes

The source fixes an algebraic closure $`L` of $`\mathbb{Q}_{\mathcal{l}}`, a field isomorphism
$`\iota : \mathbb{C} \simeq L` and a complex polynomial system $`Q`; here the system is already
valued in $`K[X]`: to recover the source, take $`K = L` and $`P(w)` the image of $`Q(w)` under
{name}`Polynomial.map` along the ring homomorphism underlying $`\iota`. Semisimplicity is
{name}`Representation.IsSemisimpleRepresentation`; the source instead asks that the trace pairing
$`(a, b) \mapsto \operatorname{tr}(a b)` be non-degenerate on the $`K`-linear span of the image of
$`\rho`, which is equivalent in characteristic zero. For $`F` a {name}`NumberField`, most Frobenii
at every point is proper
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density")}`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`,
in {module -checked}`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density`), so
once that module is imported the {name}`Filter.NeBot` hypotheses of the consumers are discharged by
instance search. For a representation of $`G_F` itself, take $`H = G_F` and
$`j = \operatorname{id}`.

## References

* R. Taylor, _Galois representations_, Ann. Fac. Sci. Toulouse Math. (6) *13* (2004), §1.
* L. Clozel, M. Harris, R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l Galois
  representations*, Publ. Math. IHÉS *108* (2008), §3.

## Provenance

The predicate and its two consequences follow the source's attachment predicate,
its lemma on the convergence of characteristic polynomial coefficients and its trace-equality lemma
([src/Lib/GaloisRep/Main/AttachedRepresentations.lean][AttachedRepresentations]) in grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). *Adapted, not copied*: it is stated for Tau Ceti's basis-free {name}`TauCeti.ContinuousRep`
over any topological field, with Mathlib's semisimplicity.

[AttachedRepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

section Topological

variable {F H H' K M N : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Monoid H']
  [TopologicalSpace H'] [Field K] [TopologicalSpace K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]

/-- The continuous representation {lean}`ρ` of {lean}`H`, read in $`G_F` through {lean}`j`, is
*attached* to the system {lean}`P` of polynomials indexed by the finite places of {lean}`F`:
{lean}`ρ` is semisimple, {lean}`j` is open, and for every neighborhood $`U` of $`0`, for most
Frobenius data $`y`, every $`x : H` with $`j(x)` equal to
{name}`TauCeti.GaloisRep.FrobeniusDatum.frob` of $`y` and every $`i`, the $`i`-th coefficient of
$`\det(X - \rho(x)) - P(y.\mathrm{place})` lies in $`U`. -/
structure IsAttached (ρ : ContinuousRep H K M) (P : HeightOneSpectrum (𝓞 F) → K[X])
    (j : H → Field.absoluteGaloisGroup F) : Prop where
  /-- The representation is semisimple. -/
  isSemisimple : ρ.toRepresentation.IsSemisimpleRepresentation
  /-- The map to the Galois group is open. -/
  isOpenMap : IsOpenMap j
  /-- Along most Frobenii, the characteristic polynomials approach {lean}`P` uniformly in the
  coefficient index. -/
  eventually_coeff_mem ⦃U : Set K⦄ (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      ∀ i : ℕ, ((ρ x).charpoly - P y.place).coeff i ∈ U

variable {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
  {P P' : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}

/-- Unfolding {name}`TauCeti.ContinuousRep.IsAttached` into its three conditions. -/
theorem isAttached_iff : ρ.IsAttached P j ↔ ρ.toRepresentation.IsSemisimpleRepresentation ∧
    IsOpenMap j ∧ ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ x : H, j x = y.frob → ∀ i : ℕ, ((ρ x).charpoly - P y.place).coeff i ∈ U :=
  ⟨fun h ↦ ⟨h.isSemisimple, h.isOpenMap, fun _ hU ↦ h.eventually_coeff_mem hU⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun _ hU ↦ h₃ _ hU⟩⟩

namespace IsAttached

/-- Attachment only depends on the system {lean}`P` along most Frobenii. -/
theorem congr (h : ρ.IsAttached P j)
    (hP : (fun y : FrobeniusDatum F ↦ P y.place) =ᶠ[mostFrobenii F] fun y ↦ P' y.place) :
    ρ.IsAttached P' j where
  isSemisimple := h.isSemisimple
  isOpenMap := h.isOpenMap
  eventually_coeff_mem _ hU := by
    filter_upwards [h.eventually_coeff_mem hU, hP] with y hy hPy
    simpa only [← hPy] using hy

/-- A semisimple representation, read through an open {lean}`j`, whose characteristic polynomials
equal {lean}`P` exactly along most Frobenii is attached to {lean}`P`. -/
theorem of_eventually_charpoly_eq (hs : ρ.toRepresentation.IsSemisimpleRepresentation)
    (hj : IsOpenMap j)
    (h : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      (ρ x).charpoly = P y.place) :
    ρ.IsAttached P j where
  isSemisimple := hs
  isOpenMap := hj
  eventually_coeff_mem _ hU :=
    h.mono fun y hy x hx i ↦ by
      simpa only [hy x hx, sub_self, Polynomial.coeff_zero] using mem_of_mem_nhds hU

/-- If a continuous representation on a subgroup $`S \le G_F` is attached along {lean}`S.subtype`,
then {lean}`S` is an open subgroup of $`G_F`. -/
theorem isOpen_subgroup {S : Subgroup (Field.absoluteGaloisGroup F)}
    {ρ : ContinuousRep S K M} (hρ : ρ.IsAttached P S.subtype) :
    IsOpen (S : Set (Field.absoluteGaloisGroup F)) := by
  simpa only [Subgroup.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] using
    hρ.isOpenMap.isOpen_range

end IsAttached

/-- Attachment only depends on the system {lean}`P` along most Frobenii. -/
theorem isAttached_congr
    (hP : (fun y : FrobeniusDatum F ↦ P y.place) =ᶠ[mostFrobenii F] fun y ↦ P' y.place) :
    ρ.IsAttached P j ↔ ρ.IsAttached P' j :=
  ⟨(·.congr hP), (·.congr hP.symm)⟩

namespace IsAttached

/-- Fiberwise approximation along most Frobenii at any {lean}`g`: for each neighborhood {lean}`U` of
$`0`, eventually every {lean}`i`-th coefficient of $`\det(X - \rho(z)) - P(w)` with $`j(z) = s` lies
in {lean}`U`. This is the hypothesis of
{name}`TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt` and
{name}`TauCeti.ContinuousRep.charpoly_eq_of_mostFrobeniiAt_approx`. -/
theorem eventually_coeff_mem_mostFrobeniiAt (h : ρ.IsAttached P j)
    (g : Field.absoluteGaloisGroup F) (i : ℕ) {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F g, ∀ z : H, j z = y.frob →
      ((ρ z).charpoly - P y.place).coeff i ∈ U :=
  mostFrobeniiAt_le_mostFrobenii g <|
    (h.eventually_coeff_mem hU).mono fun _ hy z hz ↦ hy z hz i

variable [IsTopologicalRing K] [IsModuleTopology K M] [IsModuleTopology K N]

/-- If {lean}`ρ`, read through {lean}`j`, is attached to {lean}`P`, then for every $`x : H` and
every {lean}`i`, the {lean}`i`-th coefficient of $`P(w)` tends to the {lean}`i`-th coefficient of
$`\det(X - \rho(x))` along most Frobenii at {lean}`j x`, for {lean}`K` a topological ring and
{lean}`M` with the module topology. This is
{name}`TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt` for an attached representation.
-/
theorem tendsto_charpoly_coeff (h : ρ.IsAttached P j) (x : H) (i : ℕ) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y.place).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) :=
  ρ.tendsto_charpoly_coeff_mostFrobeniiAt (j := j) (x := x)
    (fun _ hs ↦ h.isOpenMap.image_mem_nhds hs) (P := fun y ↦ P y.place) i
    fun _ hU ↦ h.eventually_coeff_mem_mostFrobeniiAt (j x) i hU

variable [T2Space K]

/-- Two representations attached to the same system {lean}`P`, through {lean}`j` and {lean}`j'`,
have the same characteristic polynomial at {lean}`x` and {lean}`x'` whenever {lean}`j x = j' x'` and
most Frobenii at {lean}`j x` is a proper filter, for {lean}`K` a Hausdorff topological ring and
{lean}`M`, {lean}`N` with the module topology. -/
theorem charpoly_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  ρ.charpoly_eq_of_mostFrobeniiAt_approx σ (j := j) (j' := j') (x := x) (x' := x')
    (fun _ hs ↦ hρ.isOpenMap.image_mem_nhds hs) (fun _ hs ↦ hσ.isOpenMap.image_mem_nhds hs)
    (P := fun y ↦ P y.place)
    (fun i _ hU ↦ hρ.eventually_coeff_mem_mostFrobeniiAt (j x) i hU)
    (fun i _ hU ↦ hσ.eventually_coeff_mem_mostFrobeniiAt (j' x') i hU) hxx'

/-- Two representations attached to the same system {lean}`P`, through {lean}`j` and {lean}`j'`,
have the same trace at {lean}`x` and {lean}`x'` whenever {lean}`j x = j' x'` and most Frobenii at
{lean}`j x` is a proper filter, for {lean}`K` a Hausdorff topological ring and {lean}`M`, {lean}`N`
with the module topology. -/
theorem trace_eq (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P j') {x : H} {x' : H'}
    [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x') :
    LinearMap.trace K M (ρ x) = LinearMap.trace K N (σ x') :=
  LinearMap.trace_eq_of_charpoly_eq (hρ.charpoly_eq hσ hxx')

end IsAttached

end Topological

section Normed

variable {F H K M : Type*} [Field F] [Monoid H] [TopologicalSpace H] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  {ρ : ContinuousRep H K M} {P : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F}

/-- Over a normed field, {lean}`ρ` is attached to {lean}`P` through {lean}`j` if and only if it is
semisimple, {lean}`j` is open, and for every $`\eta > 0`, for most Frobenius data $`y` and every
$`x : H` with $`j(x)` equal to {name}`TauCeti.GaloisRep.FrobeniusDatum.frob` of $`y`, the
coefficient sup norm of $`\det(X - \rho(x)) - P(y.\mathrm{place})` is at most $`\eta`. -/
theorem isAttached_iff_supNorm_le : ρ.IsAttached P j ↔
    ρ.toRepresentation.IsSemisimpleRepresentation ∧ IsOpenMap j ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
        ∀ x : H, j x = y.frob → ((ρ x).charpoly - P y.place).supNorm ≤ η := by
  refine isAttached_iff.trans <| and_congr_right' <| and_congr_right' ?_
  rw [Metric.nhds_basis_closedBall.forall_iff fun U V hUV h ↦
    h.mono fun y hy x hx i ↦ hUV (hy x hx i)]
  simp only [mem_closedBall_zero_iff, Polynomial.supNorm_le_iff]

end Normed

end TauCeti.ContinuousRep
