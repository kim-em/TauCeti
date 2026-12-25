/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Topology.Maps.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.Topology.Algebra.Group.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The filter of most Frobenii

Let $`F` be a field, $`G_F`, the absolute Galois group {name}`Field.absoluteGaloisGroup` of $`F`,
with its Krull topology, and $`O` the integral closure of $`\mathcal{O} F` in $`F^{\mathrm{alg}}`,
the algebraic closure {name}`AlgebraicClosure` of $`F`. A *Frobenius datum* over $`F`
({forward}`TauCeti.GaloisRep.FrobeniusDatum` of $`F`) is a triple $`(w, Q, s)` of a finite place
$`w` of $`F` whose residue field has prime order $`q_w`, a maximal ideal $`Q` of $`O` over $`w`, and
a geometric Frobenius $`s \in G_F` at $`Q`, that is, $`s^{-1}` is an arithmetic Frobenius at $`Q`
({name}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime`); its norm is $`q_w`. The maximal ideals of
$`O` are the finite places of $`F^{\mathrm{alg}}`
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.FinitePlace")}`TauCeti.GaloisRep.finitePlaceEquivMaximalIdeal`).

A set $`X` of Frobenius data _contains most Frobenii_ if every nonempty open $`V \subseteq G_F`
contains a nonempty open $`O` such that, for all but finitely many places $`w`, $`X` contains every
Frobenius datum $`(w, Q, s)` with $`s \in O`. These sets form the filter
{forward}`TauCeti.GaloisRep.mostFrobenii` of $`F`, a replacement for "a set of places of density
one".

The filter is first built for any type $`D` of data with maps $`\operatorname{place} : D \to P` to a
type of places and $`\operatorname{frob} : D \to G` to a topological space
({forward}`TauCeti.GaloisRep.mostFrobeniiOf`), where its filter properties, the passage from
cofinitely many places ({forward}`TauCeti.GaloisRep.tendsto_place_mostFrobeniiOf`), the transport
along an open embedding ({forward}`TauCeti.GaloisRep.eventually_mostFrobeniiOf_of_isOpenEmbedding`),
and the abstract density implication ({forward}`Filter.Eventually.dense_of_mostFrobeniiOf`) are
proved; the number-field statements specialise these, together with the general topological-group
convergence theorem {name}`TauCeti.tendsto_of_tendsto_map_nhds`.

Nothing here shows that the filter is proper: without Chebotarev's density theorem it may be
{lean}`(⊥ : Filter Unit)`, for instance when there are no Frobenius data at all. Density of the
Frobenius elements of a member, and properness of {forward}`TauCeti.GaloisRep.mostFrobeniiAt` for
$`F` and $`g`, are not proved in this file.

## Main definitions

* {forward}`TauCeti.GaloisRep.mostFrobeniiOf` applied to $`\operatorname{place}` and
  $`\operatorname{frob}`: the filter of most Frobenii for data $`D` with
  $`\operatorname{place} : D \to P` and $`\operatorname{frob} : D \to G`.
* {forward}`TauCeti.GaloisRep.FrobeniusDatum` of $`F`: the Frobenius data $`(w, Q, s)` over $`F`.
* {forward}`TauCeti.GaloisRep.mostFrobenii` of $`F`: the filter of most Frobenii on Frobenius data
  over $`F`.
* {forward}`TauCeti.GaloisRep.mostFrobeniiAt` for $`F` and $`g`: most Frobenii at $`g \in G_F`, the
  meet of {forward_lean (ns := TauCeti.GaloisRep)}`mostFrobenii F` with $`s \to g`.

## Main results

* {forward}`Filter.Eventually.dense_of_mostFrobeniiOf`: if every nonempty open set is hit by a datum
  whose place satisfies any given cofinite predicate, then any property holding for
  {forward (full := TauCeti.GaloisRep.FrobeniusDatum.frob)}`frob` along
  {forward}`TauCeti.GaloisRep.mostFrobeniiOf` applied to $`\operatorname{place}` and
  $`\operatorname{frob}` holds on a dense subset.
* {forward}`TauCeti.GaloisRep.mem_mostFrobenii_iff`: membership in
  {forward}`TauCeti.GaloisRep.mostFrobenii` of $`F`, unfolded.
* {forward}`TauCeti.GaloisRep.mostFrobeniiAt_le_mostFrobenii`,
  {forward}`TauCeti.GaloisRep.tendsto_frob_mostFrobeniiAt`,
  {forward}`TauCeti.GaloisRep.tendsto_mostFrobeniiAt_of_approx`: most Frobenii at $`g` is finer than
  most Frobenii, along it the Frobenius element tends to $`g`, and fiberwise approximations along
  {forward}`TauCeti.GaloisRep.mostFrobeniiAt` for $`F` and $`j(x)` converge when $`j` sends
  neighborhoods of $`x` to neighborhoods of $`j(x)`.
* {forward}`TauCeti.GaloisRep.eventually_mostFrobenii`: a property of all but finitely many finite
  places of $`F` holds at the place of most Frobenius data.
* {forward}`TauCeti.GaloisRep.eventually_mostFrobenii_of_isOpenEmbedding`: for an open embedding
  $`\varphi : G_E \to G_F` and a map $`\pi` of finite places, if $`p` holds for most Frobenius data
  over $`E`, then for most Frobenius data $`y` over $`F`, $`p` holds for every datum $`x` over $`E`
  with $`\pi(\operatorname{place}(x)) = \operatorname{place}(y)` and
  $`\varphi(\operatorname{frob}(x)) = \operatorname{frob}(y)`.

## References

* The statements follow the formal proof in the folder grh of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207, Lib/GaloisRep/Main/Defs (the source's version of
  {forward}`TauCeti.GaloisRep.FrobeniusDatum`, the source's version of
  {forward}`TauCeti.GaloisRep.mostFrobenii`, the source's version of
  {forward}`TauCeti.GaloisRep.mostFrobeniiAt`, the source's version of
  {forward}`TauCeti.GaloisRep.eventually_mostFrobenii`, the source's version of
  {forward}`TauCeti.GaloisRep.eventually_mostFrobenii_of_isOpenEmbedding`), and
  Lib/GaloisRep/Main/AttachedRepresentations (the source's version of
  {name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic")}`TauCeti.GaloisRep.Attached.tendsto_charpoly_coeff`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Filter Topology NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

/-! ### The filter of most Frobenii for abstract data -/

section Abstract

variable {D P G : Type*} [TopologicalSpace G]

/-- The *filter of most Frobenii* for data {lean}`D` with a place $`\operatorname{place}(d) \in P`
and a Frobenius element $`\operatorname{frob}(d) \in G`: a set $`X \subseteq D` belongs to it if
every nonempty open $`V \subseteq G` contains a nonempty open $`O` such that, for all but finitely
many $`q \in P`, $`X` contains every datum $`d` with $`\operatorname{place}(d) = q` and
$`\operatorname{frob}(d) \in O` ({forward}`TauCeti.GaloisRep.mem_mostFrobeniiOf`). -/
def mostFrobeniiOf (place : D → P) (frob : D → G) : Filter D where
  sets := {X | ∀ V : Set G, IsOpen V → V.Nonempty → ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧
    ∀ᶠ q in cofinite, ∀ d, place d = q → frob d ∈ O → d ∈ X}
  univ_sets V hV hne := ⟨V, subset_rfl, hV, hne, .of_forall fun _ _ _ _ ↦ trivial⟩
  sets_of_superset hX hXY V hV hne := (hX V hV hne).imp fun _ ⟨hOV, hO, hOne, hev⟩ ↦
    ⟨hOV, hO, hOne, hev.mono fun _ h d hd hdO ↦ hXY (h d hd hdO)⟩
  inter_sets hX hY V hV hne := by
    -- shrink `V` to `O₁` for `X`, then `O₁` to `O₂` for `Y`
    obtain ⟨O₁, h₁V, h₁, h₁ne, hev₁⟩ := hX V hV hne
    obtain ⟨O₂, h₂₁, h₂, h₂ne, hev₂⟩ := hY O₁ h₁ h₁ne
    exact ⟨O₂, h₂₁.trans h₁V, h₂, h₂ne, (hev₁.and hev₂).mono fun _ h d hd hdO ↦
      ⟨h.1 d hd (h₂₁ hdO), h.2 d hd hdO⟩⟩

variable {place : D → P} {frob : D → G}

/-- Membership in the filter of most Frobenii, unfolded. -/
theorem mem_mostFrobeniiOf {X : Set D} :
    X ∈ mostFrobeniiOf place frob ↔ ∀ V : Set G, IsOpen V → V.Nonempty →
      ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧ ∀ᶠ q in cofinite, ∀ d, place d = q → frob d ∈ O → d ∈ X :=
  Iff.rfl

/-- If all but finitely many places have a property, then so does the place of most data:
{lean}`place` tends to the cofinite filter along the filter of most Frobenii. -/
theorem tendsto_place_mostFrobeniiOf : Tendsto place (mostFrobeniiOf place frob) cofinite :=
  fun S hS ↦ mem_mostFrobeniiOf.2 fun V hV hne ↦ ⟨V, subset_rfl, hV, hne,
    Filter.mem_of_superset hS fun q hq d hd _ ↦ by rwa [Set.mem_preimage, hd]⟩

/-- *Transport along an open embedding.* Let $`\varphi : G \to G'` be an open embedding and
$`\pi : P \to P'` any map. If {lean}`p` holds for most data $`x` of {lean}`D`, then for most data
$`y` of {lean}`D'`, {lean}`p` holds for every $`x` with
$`\pi(\operatorname{place}(x)) = \operatorname{place}'(y)` and
$`\varphi(\operatorname{frob}(x)) = \operatorname{frob}'(y)`. -/
theorem eventually_mostFrobeniiOf_of_isOpenEmbedding {D' P' G' : Type*} [TopologicalSpace G']
    {place' : D' → P'} {frob' : D' → G'} {φ : G → G'} (hφ : Topology.IsOpenEmbedding φ)
    (π : P → P') {p : D → Prop} (hp : ∀ᶠ x in mostFrobeniiOf place frob, p x) :
    ∀ᶠ y in mostFrobeniiOf place' frob',
      ∀ x, π (place x) = place' y → φ (frob x) = frob' y → p x := by
  rw [Filter.Eventually, mem_mostFrobeniiOf] at hp ⊢
  intro V hV hne
  by_cases h : (φ ⁻¹' V).Nonempty
  · -- pull `V` back to `G`, shrink it there, and push the result forward
    obtain ⟨O, hOV, hO, hOne, hev⟩ := hp _ (hV.preimage hφ.continuous) h
    refine ⟨φ '' O, Set.image_subset_iff.2 hOV, hφ.isOpenMap _ hO, hOne.image φ, ?_⟩
    rw [eventually_cofinite] at hev ⊢
    refine (hev.image π).subset fun q hq ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall] at hq
    obtain ⟨y, rfl, ⟨g, hgO, hgy⟩, x, hx, hφx, hpx⟩ := hq
    refine ⟨place x, ?_, hx⟩
    simp only [Set.mem_ofPred_eq, not_forall]
    exact ⟨x, rfl, hφ.injective (hφx.trans hgy.symm) ▸ hgO, hpx⟩
  · -- no `frob' y ∈ V` is in the image of `φ`, so `V` itself works
    refine ⟨V, subset_rfl, hV, hne, .of_forall fun _ y _ hy x _ hx ↦ (h ⟨frob x, ?_⟩).elim⟩
    rwa [Set.mem_preimage, hx]

/-- If every nonempty open set in {lean}`G` is hit by $`\operatorname{frob}(x)` for some $`x : D`
whose $`\operatorname{place}(x)` satisfies any given cofinite predicate, then any property holding
for $`\operatorname{frob}(x)` along {lean}`mostFrobeniiOf place frob` holds on a dense subset of
{lean}`G`. -/
theorem _root_.Filter.Eventually.dense_of_mostFrobeniiOf
    (h_hit : ∀ {O : Set G} {R : P → Prop}, IsOpen O → O.Nonempty →
      (∀ᶠ w in cofinite, R w) → ∃ x : D, R (place x) ∧ frob x ∈ O)
    {p : G → Prop} (h : ∀ᶠ x in mostFrobeniiOf place frob, p (frob x)) :
    Dense {s : G | p s} := by
  refine dense_iff_inter_open.mpr fun V hV hV_ne ↦ ?_
  obtain ⟨O, hOV, hO, hO_ne, h_cof⟩ := mem_mostFrobeniiOf.mp h V hV hV_ne
  obtain ⟨x, hx_good, hx_mem⟩ := h_hit hO hO_ne h_cof
  exact ⟨frob x, hOV hx_mem, hx_good x rfl hx_mem⟩

end Abstract

/-! ### Frobenius data over a field -/

variable (F : Type*) [Field F]

/-- A *Frobenius datum* over {lean}`F`: a finite place $`w` of {lean}`F` whose residue field has
prime order $`q_w`, a maximal ideal $`Q` of the integral closure $`O` of {lean}`𝓞 F` in
$`F^{\mathrm{alg}}` lying over $`w` (a finite place of $`F^{\mathrm{alg}}` above $`w`), and a
geometric Frobenius $`s \in G_F` at $`Q` of norm $`q_w`, that is, an element whose inverse is an
arithmetic Frobenius at $`Q`. -/
@[ext]
structure FrobeniusDatum where
  /-- The finite place $`w` of {lean}`F`. -/
  place : HeightOneSpectrum (𝓞 F)
  /-- The residue field of $`w` has prime order $`q_w`. -/
  prime_natCard : (Nat.card (𝓞 F ⧸ place.asIdeal)).Prime
  /-- The maximal ideal $`Q` of $`O` above $`w`. -/
  primeAbove : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))
  /-- $`Q` is a maximal ideal of $`O`. -/
  isMaximal_primeAbove : primeAbove.IsMaximal
  /-- $`Q` lies over $`w`. -/
  under_primeAbove : primeAbove.under (𝓞 F) = place.asIdeal
  /-- The geometric Frobenius $`s` at $`Q`. -/
  frob : Field.absoluteGaloisGroup F
  /-- $`s^{-1}` is an arithmetic Frobenius at $`Q`; its norm is the order of $`\mathcal{O} F / w`,
  which is $`q_w` by
  {name (full := TauCeti.GaloisRep.FrobeniusDatum.under_primeAbove)}`under_primeAbove`. -/
  isArithFrobAtIntegralPrime_inv_frob : IsArithFrobAtIntegralPrime frob⁻¹ primeAbove

attribute [instance] FrobeniusDatum.isMaximal_primeAbove

/-- The *filter of most Frobenii* on Frobenius data over {lean}`F`: a set $`X` of Frobenius data
belongs to it if every nonempty open $`V \subseteq G_F` contains a nonempty open $`O` such that, for
all but finitely many finite places $`w` of {lean}`F`, $`X` contains every Frobenius datum
$`(w, Q, s)` with $`s \in O` ({forward}`TauCeti.GaloisRep.mem_mostFrobenii_iff`). -/
def mostFrobenii : Filter (FrobeniusDatum F) :=
  mostFrobeniiOf FrobeniusDatum.place FrobeniusDatum.frob

/-- *Most Frobenii at $`g \in G_F`*: the meet of the filter of most Frobenii with the condition that
the Frobenius element $`s` of the datum tends to {lean}`g`. -/
def mostFrobeniiAt (g : Field.absoluteGaloisGroup F) : Filter (FrobeniusDatum F) :=
  mostFrobenii F ⊓ comap FrobeniusDatum.frob (𝓝 g)

variable {F}

/-- {lean}`mostFrobenii F` is the filter of most Frobenii for the place and Frobenius element of a
Frobenius datum. -/
theorem mostFrobenii_def :
    mostFrobenii F = mostFrobeniiOf FrobeniusDatum.place FrobeniusDatum.frob := by
  rw [mostFrobenii]

/-- Most Frobenii at {lean}`g` is the meet of most Frobenii with $`s \to g`. -/
theorem mostFrobeniiAt_def (g : Field.absoluteGaloisGroup F) :
    mostFrobeniiAt F g = mostFrobenii F ⊓ comap FrobeniusDatum.frob (𝓝 g) := by
  rw [mostFrobeniiAt]

/-- Most Frobenii at {lean}`g` is finer than most Frobenii. -/
theorem mostFrobeniiAt_le_mostFrobenii (g : Field.absoluteGaloisGroup F) :
    mostFrobeniiAt F g ≤ mostFrobenii F := by
  rw [mostFrobeniiAt_def]
  exact inf_le_left

/-- Along most Frobenii at {lean}`g`, the Frobenius element $`s` of the datum tends to {lean}`g`. -/
theorem tendsto_frob_mostFrobeniiAt (g : Field.absoluteGaloisGroup F) :
    Tendsto FrobeniusDatum.frob (mostFrobeniiAt F g) (𝓝 g) := by
  rw [mostFrobeniiAt_def]
  exact tendsto_comap.mono_left inf_le_right

/-- If $`j : H \to G_F` maps neighborhoods of {lean}`x` to neighborhoods of {lean}`j x`,
$`c : H \to \alpha` is continuous at {lean}`x` into a topological additive group, and
{lean}`a : FrobeniusDatum F → α` satisfies the fiberwise approximation condition along
{lean}`mostFrobeniiAt F (j x)` (for each neighborhood {lean}`U` of $`0`, eventually
$`c z - a y \in U` for every $`z : H` with $`j(z)` equal to the Frobenius element
{name}`TauCeti.GaloisRep.FrobeniusDatum.frob` of $`y`), then {lean}`a` tends to {lean}`c x` along
{lean}`mostFrobeniiAt F (j x)`. -/
theorem tendsto_mostFrobeniiAt_of_approx {H α : Type*} [TopologicalSpace H]
    [AddGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α]
    {j : H → Field.absoluteGaloisGroup F} {x : H}
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) {c : H → α} (hc : ContinuousAt c x)
    {a : FrobeniusDatum F → α}
    (h_approx : ∀ U ∈ 𝓝 (0 : α), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → c z - a y ∈ U) :
    Tendsto a (mostFrobeniiAt F (j x)) (𝓝 (c x)) :=
  TauCeti.tendsto_of_tendsto_map_nhds
    ((tendsto_frob_mostFrobeniiAt (j x)).mono_right fun _ hs ↦
      Filter.mem_of_superset (hj _ (Filter.mem_map.mp hs)) (Set.image_preimage_subset _ _))
    hc h_approx

/-- A set {lean}`X` of Frobenius data contains most Frobenii if and only if every nonempty open
$`V \subseteq G_F` contains a nonempty open $`O` such that, for all but finitely many finite places
$`w`, every Frobenius datum at $`w` with Frobenius element in $`O` lies in {lean}`X`. -/
theorem mem_mostFrobenii_iff {X : Set (FrobeniusDatum F)} :
    X ∈ mostFrobenii F ↔ ∀ V : Set (Field.absoluteGaloisGroup F), IsOpen V → V.Nonempty →
      ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧
        ∀ᶠ w in cofinite, ∀ x : FrobeniusDatum F, x.place = w → x.frob ∈ O → x ∈ X :=
  Iff.rfl

/-- If all but finitely many finite places of {lean}`F` have a property, then so does the place of
most Frobenius data over {lean}`F`. -/
theorem eventually_mostFrobenii {R : HeightOneSpectrum (𝓞 F) → Prop}
    (h : ∀ᶠ w in cofinite, R w) : ∀ᶠ x in mostFrobenii F, R x.place :=
  tendsto_place_mostFrobeniiOf.eventually h

/-- *Transport of most Frobenii along an open embedding.* Let $`\varphi : G_E \to G_F` be an open
embedding and {lean}`π` a map from the finite places of {lean}`E` to those of {lean}`F`. If
{lean}`p` holds for most Frobenius data over {lean}`E`, then for most Frobenius data $`y` over
{lean}`F`, {lean}`p` holds for every Frobenius datum $`x` over {lean}`E` with
$`\pi(\operatorname{place}(x)) = \operatorname{place}(y)` and
$`\varphi(\operatorname{frob}(x)) = \operatorname{frob}(y)`. -/
theorem eventually_mostFrobenii_of_isOpenEmbedding {E : Type*} [Field E]
    {φ : Field.absoluteGaloisGroup E → Field.absoluteGaloisGroup F}
    (hφ : Topology.IsOpenEmbedding φ) (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    {p : FrobeniusDatum E → Prop} (hp : ∀ᶠ x in mostFrobenii E, p x) :
    ∀ᶠ y in mostFrobenii F, ∀ x : FrobeniusDatum E, π x.place = y.place → φ x.frob = y.frob → p x :=
  eventually_mostFrobeniiOf_of_isOpenEmbedding hφ π hp

end TauCeti.GaloisRep
