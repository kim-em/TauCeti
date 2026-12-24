/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Complex.Basic
public import TauCeti.Combinatorics.Hypergraph.Polyad.TopRegular
public import TauCeti.Data.Fintype.Card.Embedding
public import Mathlib.Order.Partition.Equipartition
import TauCeti.Algebra.Order.BigOperators.Sum.Union
import TauCeti.Combinatorics.Hypergraph.Polyad.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Triadic complexes

A {forward}`TauCeti.TriadicComplex3` over $`V` is the bounded-complexity object over which an
arity-three regular approximation of a coloring of the triples of $`V` is measured. It chooses its
own finite palette $`\operatorname{Fin}(\operatorname{pairColorCount}(C))` of pair colors, carries a
lower skeleton over that palette (vertex cells and a coherent pair coloring), and selects a finite
family of polyads over that skeleton.

Its complexity {forward}`TauCeti.TriadicComplex3.complexity` of $`C` is the number of vertex cells
plus the number of pair colors plus the number of selected polyads, so it bounds each of these
quantities. Since the selected polyads are polyads over the skeleton, the complexity is in turn
bounded in terms of the lower data alone.

Forgetting colors and roles, {forward}`TauCeti.TriadicComplex3.toHypergraphComplex` of $`C` is a
hypergraph complex of rank three: its levels zero, one and two are complete, since the pair coloring
is total, and its level three consists of the underlying unordered triples of the selected polyad
supports.

{forward}`TauCeti.TriadicComplex3.IsPolyadDecomposition` of $`C` says that every injective triple
lies in the support of a selected polyad. As distinct polyads have disjoint supports, the selected
supports then partition the $`|V| (|V| - 1) (|V| - 2)` injective triples.
$`\operatorname{VertexCellsControlled}(C, t_0)` says that the vertex cells form an equipartition
with at least $`t_0` cells; each cell then has at most $`|V| / t_0 + 1` vertices.

Finally, for a coloring $`H` of the triples, $`\operatorname{exceptionalPolyadMass}(H, C, \eta, r)`
is the proportion of the selected support carried by polyads over which $`H` is not
$`(\eta, r)`-top-regular, and
$`\operatorname{TopRegularOverMostPolyads}(H, C, \eta, \varepsilon, r)` bounds this proportion by
$`\varepsilon`. Since the selected supports are disjoint sets of injective triples, the irregular
polyads then carry at most $`\varepsilon |V| (|V| - 1) (|V| - 2)` triples. Consequently, at most
$`\binom{k}{3} \cdot \operatorname{exceptionalPolyadMass}(H, C, \eta, r) \cdot |V|^k` embeddings
{forward_lean}`Fin k ↪ V` send some increasing triple into the support of an irregular selected
polyad. This is the part of an induced count of a $`k`-vertex pattern that top regularity does not
control, and is charged to the exceptional mass instead.

## Main definitions

* {forward}`TauCeti.TriadicComplex3`: a lower skeleton over a chosen pair palette with selected
  polyads.
* {forward}`TauCeti.TriadicComplex3.complexity`: vertex cells plus pair colors plus polyads.
* {forward}`TauCeti.TriadicComplex3.toHypergraphComplex`: the underlying hypergraph complex of rank
  three.
* {forward}`TauCeti.TriadicComplex3.IsPolyadDecomposition`: the selected polyads cover all injective
  triples.
* {forward}`TauCeti.TriadicComplex3.VertexCellsControlled`: equitable vertex cells, at least $`t_0`
  of them.
* {forward}`TauCeti.Colored3Graph.exceptionalPolyadMass`: the support proportion of irregular
  polyads.
* {forward}`TauCeti.Colored3Graph.TopRegularOverMostPolyads`: top regularity off an
  $`\varepsilon`-proportion.

## Main results

* {forward}`TauCeti.TriadicComplex3.complexity_le`: the complexity is bounded by the lower data.
* {forward}`TauCeti.TriadicComplex3.faces_three`: the triple faces are the selected support triples.
* {forward}`TauCeti.TriadicComplex3.isPolyadDecomposition_of_polyads_eq_univ`: selecting all polyads
  gives a polyad decomposition.
* {forward}`TauCeti.TriadicComplex3.isPolyadDecomposition_iff_forall_mem_of_nonempty`: a polyad
  family is a decomposition exactly when it contains every polyad with nonempty support.
* {forward}`TauCeti.TriadicComplex3.IsPolyadDecomposition.sum_card_support`: the selected supports
  have $`\operatorname{descFactorial}(|V|, 3)` triples in total.
* {forward}`TauCeti.TriadicComplex3.IsPolyadDecomposition.sum_filter_card_support`: filtered sums of
  support sizes over selected polyads match sums over all polyads.
* {forward}`TauCeti.TriadicComplex3.sum_card_support_le`: in general they have at most that many.
* {forward}`TauCeti.Colored3Graph.card_filter_color_eq_sum_card_support_mul_relativeDensity`: over a
  polyad decomposition, the number of injective triples of a color is the support-weighted sum
  of its relative densities.
* {forward}`TauCeti.TriadicComplex3.VertexCellsControlled.card_le`: controlled cells are small.
* {forward}`TauCeti.TriadicComplex3.VertexCellsControlled.le_card`: control at $`t_0` needs at least
  $`t_0` vertices.
* {forward}`TauCeti.Colored3Graph.topRegularOverMostPolyads_iff_sum_card_support_le`: the support of
  the irregular polyads is at most an $`\varepsilon`-proportion of the selected support.
* {forward}`TauCeti.Colored3Graph.TopRegularOverMostPolyads.sum_card_support_small_or_irregular_le`:
  over a polyad decomposition, for $`0 \le N_0`, polyads that either have support cardinality
  smaller than $`N_0` or are irregular carry total support at most
  $`\varepsilon |V| (|V| - 1) (|V| - 2) + \operatorname{card}(\operatorname{Polyad3}(\operatorname{skeleton}(C))) \cdot N_0`.
* {forward}`TauCeti.Colored3Graph.topRegularOverMostPolyads_of_sum_charge_le` and
  {forward}`TauCeti.Colored3Graph.topRegularOverMostPolyads_of_sum_charge_univ_le`: charging bounds
  for top regularity over most selected polyads (and over a polyad decomposition).
* {forward}`TauCeti.Colored3Graph.TopRegularOverMostPolyads.of_rank_one`: rank-one top regularity
  over most polyads upgrades to any rank $`r` with explicit parameter loss.
* {forward}`TauCeti.Colored3Graph.exceptional_route_mass_le`: the embeddings of
  {forward_lean}`Fin k` meeting an irregular polyad in an increasing triple are at most a
  {forward_lean (ns := TauCeti)}`Nat.choose k 3` multiple of the exceptional mass, at scale
  $`|V|^k`.

## References

* V. Rödl and M. Schacht, _Regular partitions of hypergraphs: regularity lemmas_,
  Combin. Probab. Comput. 16 (2007).
-/

public section

open Finset

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A triadic complex on {lean}`V`: a finite palette of
{forward (full := TauCeti.TriadicComplex3.pairColorCount)}`pairColorCount` pair colors chosen by the
complex, a lower skeleton over that palette, and a finite family of polyads over that skeleton. -/
structure TriadicComplex3 (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The number of pair colors in the lower palette. -/
  pairColorCount : ℕ
  /-- The lower skeleton: vertex cells and a coherent coloring of distinct pairs. -/
  skeleton : PairSkeleton3 (Fin pairColorCount) V
  /-- The selected polyads over the lower skeleton. -/
  polyads : Finset (Polyad3 skeleton)

namespace TriadicComplex3

variable (C : TriadicComplex3 V)

/-! ### Complexity -/

/-- The complexity of a triadic complex: the number of vertex cells, plus the number of pair
colors, plus the number of selected polyads. -/
def complexity : ℕ :=
  #C.skeleton.vertexPart.parts + C.pairColorCount + #C.polyads

/-- The complexity is vertex cells plus pair colors plus polyads. -/
theorem complexity_def :
    C.complexity = #C.skeleton.vertexPart.parts + C.pairColorCount + #C.polyads :=
  (rfl)

/-- The complexity bounds the number of vertex cells. -/
theorem card_parts_le_complexity : #C.skeleton.vertexPart.parts ≤ C.complexity := by
  rw [complexity_def]
  omega

/-- The complexity bounds the number of pair colors. -/
theorem pairColorCount_le_complexity : C.pairColorCount ≤ C.complexity := by
  rw [complexity_def]
  omega

/-- The complexity bounds the number of selected polyads. -/
theorem card_polyads_le_complexity : #C.polyads ≤ C.complexity := by
  rw [complexity_def]
  omega

/-- The complexity is bounded in terms of the lower data alone: with $`t` vertex cells and $`q`
pair colors there are at most $`t^3 q^3` polyads. -/
theorem complexity_le :
    C.complexity ≤ #C.skeleton.vertexPart.parts + C.pairColorCount +
      #C.skeleton.vertexPart.parts ^ 3 * C.pairColorCount ^ 3 := by
  have h := (card_le_univ C.polyads).trans (card_polyad3_le C.skeleton)
  rw [Fintype.card_fin] at h
  rw [complexity_def]
  omega

/-! ### The underlying hypergraph complex -/

/-- The unordered triples underlying the supports of the selected polyads. -/
noncomputable def topFaces : Finset (Finset V) :=
  C.polyads.biUnion fun P ↦ P.support.image fun x ↦
    (Set.powersetCard.ofFinEmb 3 V ⟨x.val, x.property⟩).val

/-- A top face is the underlying triple of a triple supported by a selected polyad. -/
@[simp]
theorem mem_topFaces {s : Finset V} :
    s ∈ C.topFaces ↔ ∃ P ∈ C.polyads, ∃ x ∈ P.support, univ.map ⟨x.val, x.property⟩ = s := by
  simp [topFaces]

/-- Every top face has three elements. -/
theorem card_eq_three_of_mem_topFaces {s : Finset V} (hs : s ∈ C.topFaces) : #s = 3 := by
  obtain ⟨-, -, x, -, rfl⟩ := C.mem_topFaces.1 hs
  simp

/-- The hypergraph complex of rank three underlying a triadic complex. Its levels zero, one and two
contain all sets of the corresponding size, since the pair coloring is total; its level three
consists of the unordered triples underlying the selected polyad supports. Level zero is
{lean}`({∅} : Finset (Finset V))`, as in every hypergraph complex
({name}`HypergraphComplex.faces_zero`). -/
noncomputable def toHypergraphComplex : HypergraphComplex 3 V where
  faces k _ := {s ∈ univ.powersetCard k | k ≤ 2 ∨ s ∈ C.topFaces}
  face_card _ _ _ hs := (mem_powersetCard.1 (mem_filter.1 hs).1).2
  down_closed k hk s hs t hts ht := by
    obtain ⟨hs, hface⟩ := mem_filter.1 hs
    rw [mem_powersetCard] at hs
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, rfl⟩, ?_⟩
    by_cases ht₂ : #t ≤ 2
    · exact Or.inl ht₂
    · -- A subset with at least three elements of a face of size at most three is the face.
      obtain rfl : t = s := eq_of_subset_of_card_le hts (by omega)
      exact Or.inr (hface.resolve_left (by omega))
  empty_mem := by simp

/-- Membership in a level of the underlying hypergraph complex. -/
@[simp]
theorem mem_faces_toHypergraphComplex {k : ℕ} (hk : k ≤ 3) {s : Finset V} :
    s ∈ C.toHypergraphComplex.faces k hk ↔ #s = k ∧ (k ≤ 2 ∨ s ∈ C.topFaces) := by
  simp [toHypergraphComplex]

/-- Every vertex is a face of the underlying hypergraph complex. -/
theorem faces_one : C.toHypergraphComplex.faces 1 (by decide) = univ.powersetCard 1 := by
  ext s
  simp

/-- Every unordered pair of distinct vertices is a face of the underlying hypergraph complex. -/
theorem faces_two : C.toHypergraphComplex.faces 2 (by decide) = univ.powersetCard 2 := by
  ext s
  simp

/-- The triple faces of the underlying hypergraph complex are exactly the unordered triples
underlying the selected polyad supports. -/
theorem faces_three : C.toHypergraphComplex.faces 3 (by decide) = C.topFaces := by
  ext s
  simp only [mem_faces_toHypergraphComplex, show ¬3 ≤ 2 by decide, false_or]
  exact ⟨And.right, fun hs ↦ ⟨C.card_eq_three_of_mem_topFaces hs, hs⟩⟩

/-! ### Polyad decompositions -/

/-- The selected polyads decompose the injective triples: every injective triple lies in the
support of a selected polyad. Distinct polyads have disjoint supports
({name}`Polyad3.pairwise_disjoint_support`), so this polyad is unique. -/
def IsPolyadDecomposition : Prop :=
  ∀ x : {x : Fin 3 → V // Function.Injective x}, ∃ P ∈ C.polyads, x ∈ P.support

/-- Unfolded form of {name}`TriadicComplex3.IsPolyadDecomposition`. -/
theorem isPolyadDecomposition_iff :
    C.IsPolyadDecomposition ↔
      ∀ x : {x : Fin 3 → V // Function.Injective x}, ∃ P ∈ C.polyads, x ∈ P.support :=
  Iff.rfl

/-- The selected polyads form a decomposition exactly when they contain the polyad of every
injective triple. -/
theorem isPolyadDecomposition_iff_ofTriple_mem :
    C.IsPolyadDecomposition ↔ ∀ x, Polyad3.ofTriple C.skeleton x ∈ C.polyads := by
  refine forall_congr' fun x ↦ ⟨?_, fun h ↦ ⟨_, h, Polyad3.mem_support_ofTriple x⟩⟩
  rintro ⟨P, hP, hx⟩
  rwa [← Polyad3.mem_support_iff_eq_ofTriple.1 hx]

/-- Selecting all polyads of a skeleton gives a polyad decomposition. -/
theorem isPolyadDecomposition_of_polyads_eq_univ (h : C.polyads = univ) :
    C.IsPolyadDecomposition :=
  C.isPolyadDecomposition_iff_ofTriple_mem.2 fun _ ↦ h ▸ mem_univ _

/-- The selected polyads form a decomposition exactly when they contain every polyad over the
skeleton with nonempty support. -/
theorem isPolyadDecomposition_iff_forall_mem_of_nonempty :
    C.IsPolyadDecomposition ↔ ∀ P : Polyad3 C.skeleton, P.support.Nonempty → P ∈ C.polyads := by
  rw [isPolyadDecomposition_iff_ofTriple_mem]
  refine ⟨fun h P ⟨x, hx⟩ ↦ ?_, fun h x ↦ h _ ⟨x, Polyad3.mem_support_ofTriple x⟩⟩
  rw [Polyad3.mem_support_iff_eq_ofTriple.1 hx]
  exact h x

variable {C}

/-- In a polyad decomposition, every injective triple lies in exactly one selected polyad. -/
theorem IsPolyadDecomposition.existsUnique (h : C.IsPolyadDecomposition)
    (x : {x : Fin 3 → V // Function.Injective x}) :
    ∃! P, P ∈ C.polyads ∧ x ∈ P.support := by
  obtain ⟨P, hP, hx⟩ := h x
  refine ⟨P, ⟨hP, hx⟩, fun Q hQ ↦ ?_⟩
  rw [Polyad3.mem_support_iff_eq_ofTriple.1 hQ.2, Polyad3.mem_support_iff_eq_ofTriple.1 hx]

/-- In a polyad decomposition, filtering a sum of support sizes over the selected polyads gives
the same total as filtering over all polyads of the skeleton, because omitted polyads have empty
support. -/
theorem IsPolyadDecomposition.sum_filter_card_support (h : C.IsPolyadDecomposition)
    (p : Polyad3 C.skeleton → Prop) [DecidablePred p] :
    ∑ P ∈ C.polyads with p P, #P.support =
      ∑ P : Polyad3 C.skeleton with p P, #P.support := by
  rw [sum_filter, sum_filter]
  refine sum_subset (subset_univ _) fun P _ hP ↦ ?_
  have hzero : P.support = ∅ := not_nonempty_iff_eq_empty.1 fun hne ↦
    hP (C.isPolyadDecomposition_iff_forall_mem_of_nonempty.1 h P hne)
  simp [hzero]

/-- The supports of the selected polyads of a decomposition contain $`|V| (|V| - 1) (|V| - 2)`
triples in total, the number of injective triples. -/
theorem IsPolyadDecomposition.sum_card_support (h : C.IsPolyadDecomposition) :
    ∑ P ∈ C.polyads, #P.support = (Fintype.card V).descFactorial 3 := by
  classical
  have hfilt := h.sum_filter_card_support (fun _ ↦ True)
  simp only [filter_true] at hfilt
  exact hfilt.trans (Polyad3.sum_card_support_eq_descFactorial C.skeleton)

variable (C)

/-- The supports of the selected polyads contain at most $`|V| (|V| - 1) (|V| - 2)` triples in
total, with equality for a polyad decomposition ({name}`IsPolyadDecomposition.sum_card_support`). -/
theorem sum_card_support_le :
    ∑ P ∈ C.polyads, #P.support ≤ (Fintype.card V).descFactorial 3 :=
  (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
    (Polyad3.sum_card_support_eq_descFactorial C.skeleton)

/-! ### Controlled vertex cells -/

/-- The vertex cells are controlled at {lean}`t₀`: they form an equipartition with at least
{lean}`t₀` cells. -/
def VertexCellsControlled (t₀ : ℕ) : Prop :=
  C.skeleton.vertexPart.IsEquipartition ∧ t₀ ≤ #C.skeleton.vertexPart.parts

variable {C} {t₀ t : ℕ}

/-- Unfolded form of {name}`TriadicComplex3.VertexCellsControlled`. -/
theorem vertexCellsControlled_iff :
    C.VertexCellsControlled t₀ ↔
      C.skeleton.vertexPart.IsEquipartition ∧ t₀ ≤ #C.skeleton.vertexPart.parts :=
  Iff.rfl

/-- Control at {lean}`t₀` implies control at every smaller floor. -/
theorem VertexCellsControlled.mono (h : C.VertexCellsControlled t₀) (ht : t ≤ t₀) :
    C.VertexCellsControlled t :=
  ⟨h.1, ht.trans h.2⟩

/-- Every vertex cell of a complex controlled at a positive floor {lean}`t₀` has at most
$`|V| / t_0 + 1` vertices. -/
theorem VertexCellsControlled.card_le (h : C.VertexCellsControlled t₀) (ht₀ : 0 < t₀)
    {A : Finset V} (hA : A ∈ C.skeleton.vertexPart.parts) : #A ≤ Fintype.card V / t₀ + 1 := by
  have hle := h.1.card_part_le_average_add_one hA
  rw [card_univ] at hle
  exact hle.trans (Nat.add_le_add_right (Nat.div_le_div_left h.2 ht₀) 1)

/-- A host carrying a complex with vertex cells controlled at {lean}`t₀` has at least {lean}`t₀`
vertices, since the cells are nonempty. -/
theorem VertexCellsControlled.le_card (h : C.VertexCellsControlled t₀) : t₀ ≤ Fintype.card V :=
  h.2.trans (C.skeleton.vertexPart.card_parts_le_card.trans_eq card_univ)

end TriadicComplex3

/-! ### Colors over a polyad decomposition -/

namespace Colored3Graph

variable {κ : Type*} [DecidableEq κ] {C : TriadicComplex3 V}

/-- *Counting triples of a color over a polyad decomposition.* When the selected polyads of
{lean}`C` decompose the injective triples, the number of injective triples whose underlying triple
has color {lean}`c` is the sum over the selected polyads of the support size times the relative
density of {lean}`c`. -/
theorem card_filter_color_eq_sum_card_support_mul_relativeDensity
    (hC : C.IsPolyadDecomposition) (H : Colored3Graph κ V) (c : κ) :
    (#{x : {x : Fin 3 → V // Function.Injective x} |
        H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.val, x.property⟩) = c} : ℝ) =
      ∑ P ∈ C.polyads, (#P.support : ℝ) * (H.relativeDensity c P : ℝ) := by
  have hcover : ({x : {x : Fin 3 → V // Function.Injective x} |
      H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.val, x.property⟩) = c} : Finset _) =
      C.polyads.biUnion fun P ↦
        {x ∈ P.support | H.color (Set.powersetCard.ofFinEmb 3 V ⟨x.val, x.property⟩) = c} := by
    ext x
    obtain ⟨P, hP, hx⟩ := (C.isPolyadDecomposition_iff.1 hC) x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun h ↦ ⟨P, hP, hx, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  rw [hcover, card_biUnion fun P _ Q _ hPQ ↦ disjoint_filter_filter
    (Polyad3.pairwise_disjoint_support hPQ), Nat.cast_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [mul_comm, relativeDensity_def]
  exact_mod_cast (H.relDensityOn_mul_card c P.support).symm

end Colored3Graph

/-! ### Exceptional polyads -/

namespace Colored3Graph

variable {κ : Type*} [DecidableEq κ] (H : Colored3Graph κ V) (C : TriadicComplex3 V)

open Classical in
/-- The exceptional polyad mass of a coloring {lean}`H` over a triadic complex {lean}`C`: the
proportion of the total support of the selected polyads carried by those over which {lean}`H` is not
$`(\eta, r)`-top-regular. It is $`0` when the selected polyads have empty supports. -/
noncomputable def exceptionalPolyadMass (η : ℝ) (r : ℕ) : ℝ :=
  (∑ P ∈ C.polyads with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ)) /
    ∑ P ∈ C.polyads, (#P.support : ℝ)

open Classical in
/-- The exceptional polyad mass is the support of the irregular polyads over the total
support. -/
theorem exceptionalPolyadMass_def (η : ℝ) (r : ℕ) :
    H.exceptionalPolyadMass C η r =
      (∑ P ∈ C.polyads with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ)) /
        ∑ P ∈ C.polyads, (#P.support : ℝ) :=
  (rfl)

variable {H C} {η η' ε ε' : ℝ} {r r' : ℕ}

open Classical in
/-- For a polyad decomposition, exceptional mass can be computed over all polyads of the
skeleton, normalized by the number of injective triples. Omitted polyads have empty support. -/
theorem exceptionalPolyadMass_eq_sum_div (hC : C.IsPolyadDecomposition) :
    H.exceptionalPolyadMass C η r =
      (∑ P : Polyad3 C.skeleton with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ)) /
        (Fintype.card V).descFactorial 3 := by
  simp only [exceptionalPolyadMass_def, ← Nat.cast_sum, hC.sum_filter_card_support,
    hC.sum_card_support]

/-- The exceptional polyad mass is nonnegative. -/
theorem exceptionalPolyadMass_nonneg : 0 ≤ H.exceptionalPolyadMass C η r := by
  classical
  rw [exceptionalPolyadMass_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The exceptional polyad mass is at most one. -/
theorem exceptionalPolyadMass_le_one : H.exceptionalPolyadMass C η r ≤ 1 := by
  classical
  rw [exceptionalPolyadMass_def]
  exact div_le_one_of_le₀ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ ↦ Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The exceptional polyad mass vanishes when {lean}`H` is top-regular over every selected polyad.
-/
theorem exceptionalPolyadMass_eq_zero (h : ∀ P ∈ C.polyads, H.IsTopRegularOverPolyad P η r) :
    H.exceptionalPolyadMass C η r = 0 := by
  classical
  rw [exceptionalPolyadMass_def, filter_false_of_mem fun P hP ↦ not_not.2 (h P hP), sum_empty,
    zero_div]

/-- The exceptional polyad mass decreases as the regularity parameter grows and as the rank
drops. -/
theorem exceptionalPolyadMass_le_exceptionalPolyadMass (hη : η ≤ η') (hr : r' ≤ r) :
    H.exceptionalPolyadMass C η' r' ≤ H.exceptionalPolyadMass C η r := by
  classical
  rw [exceptionalPolyadMass_def, exceptionalPolyadMass_def]
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
    fun _ _ _ ↦ Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  intro P
  simp only [mem_filter]
  exact fun ⟨hP, h⟩ ↦ ⟨hP, fun h' ↦ h ((h'.of_rank_le hr).mono hη)⟩

variable (H C) in
/-- {lean}`H` is $`(\eta, r)`-top-regular over most polyads of {lean}`C`: the polyads over which
{lean}`H` is not $`(\eta, r)`-top-regular carry at most an {lean}`ε`-proportion of the selected
support. -/
def TopRegularOverMostPolyads (η ε : ℝ) (r : ℕ) : Prop :=
  H.exceptionalPolyadMass C η r ≤ ε

/-- Unfolded form of {name}`Colored3Graph.TopRegularOverMostPolyads`. -/
theorem topRegularOverMostPolyads_iff :
    H.TopRegularOverMostPolyads C η ε r ↔ H.exceptionalPolyadMass C η r ≤ ε :=
  Iff.rfl

open Classical in
/-- *Elimination form.* For $`0 \le \varepsilon`, top regularity over most polyads says that the
support of the irregular selected polyads is at most {lean}`ε` times the total selected support. -/
theorem topRegularOverMostPolyads_iff_sum_card_support_le (hε : 0 ≤ ε) :
    H.TopRegularOverMostPolyads C η ε r ↔
      ∑ P ∈ C.polyads with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ) ≤
        ε * ∑ P ∈ C.polyads, (#P.support : ℝ) := by
  rw [topRegularOverMostPolyads_iff, exceptionalPolyadMass_def]
  have hsub : ∑ P ∈ C.polyads with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ) ≤
      ∑ P ∈ C.polyads, (#P.support : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hT : 0 ≤ ∑ P ∈ C.polyads, (#P.support : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  obtain h₀ | h₀ := hT.eq_or_lt
  · -- With empty total support, both sides hold trivially.
    rw [← h₀, div_zero, mul_zero]
    exact iff_of_true hε (h₀ ▸ hsub)
  · rw [div_le_iff₀ h₀, mul_comm]

/-- Top regularity over most polyads forces a nonnegative exceptional proportion. -/
theorem TopRegularOverMostPolyads.nonneg (h : H.TopRegularOverMostPolyads C η ε r) : 0 ≤ ε :=
  exceptionalPolyadMass_nonneg.trans h

open Classical in
/-- The irregular polyads of a coloring top-regular over most polyads carry at most
$`\varepsilon |V| (|V| - 1) (|V| - 2)` injective triples. -/
theorem TopRegularOverMostPolyads.sum_card_support_le (h : H.TopRegularOverMostPolyads C η ε r) :
    ∑ P ∈ C.polyads with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ) ≤
      ε * (Fintype.card V).descFactorial 3 := by
  refine ((topRegularOverMostPolyads_iff_sum_card_support_le h.nonneg).1 h).trans ?_
  rw [← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast C.sum_card_support_le) h.nonneg

open Classical in
/-- Over a polyad decomposition {lean}`C`, if {lean}`H` is $`(\eta, r)`-top-regular over most
polyads of {lean}`C` with exceptional proportion {lean}`ε` and $`0 \le N_0`, then the polyads of
{lean}`C.skeleton` that either have support cardinality smaller than {lean}`N₀` or are not
$`(\eta, r)`-top-regular carry total support at most
$`\varepsilon |V| (|V| - 1) (|V| - 2) + \operatorname{card}(\operatorname{Polyad3}(\operatorname{skeleton}(C))) \cdot N_0`.
-/
theorem TopRegularOverMostPolyads.sum_card_support_small_or_irregular_le
    (h : H.TopRegularOverMostPolyads C η ε r) (hC : C.IsPolyadDecomposition)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∑ P : Polyad3 C.skeleton with ¬(N₀ ≤ (#P.support : ℝ) ∧ H.IsTopRegularOverPolyad P η r),
        (#P.support : ℝ) ≤
      ε * (Fintype.card V).descFactorial 3 + Fintype.card (Polyad3 C.skeleton) * N₀ := by
  let s₁ := univ.filter fun P : Polyad3 C.skeleton ↦ ¬N₀ ≤ (#P.support : ℝ)
  let s₂ := univ.filter fun P : Polyad3 C.skeleton ↦ ¬H.IsTopRegularOverPolyad P η r
  have hunion : (univ.filter fun P : Polyad3 C.skeleton ↦
      ¬(N₀ ≤ (#P.support : ℝ) ∧ H.IsTopRegularOverPolyad P η r)) = s₁ ∪ s₂ := by
    simp only [not_and_or, Finset.filter_or, s₁, s₂]
  have hsmall : ∑ P ∈ s₁, (#P.support : ℝ) ≤ Fintype.card (Polyad3 C.skeleton) * N₀ :=
    (Finset.sum_le_card_nsmul s₁ _ N₀ fun P hP ↦ (not_le.1 (mem_filter.1 hP).2).le).trans <| by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ s₁)) hN₀
  have hirr : ∑ P ∈ s₂, (#P.support : ℝ) ≤ ε * (Fintype.card V).descFactorial 3 := by
    have hle := h.sum_card_support_le
    rw [← Nat.cast_sum, hC.sum_filter_card_support, Nat.cast_sum] at hle
    simpa only [s₂] using hle
  rw [hunion]
  exact (Finset.sum_union_le (fun _ _ ↦ Nat.cast_nonneg _)).trans
    ((add_le_add hsmall hirr).trans_eq (add_comm _ _))

open Classical in
/-- For any triadic complex {lean}`C`, if $`0 \le \varepsilon`, every $`(\eta, r)`-irregular
selected polyad $`P` in {lean}`C.polyads` has
$`\#\operatorname{support}(P) \le \operatorname{charge}(P)` for a charge
{lean}`charge : Polyad3 C.skeleton → ℝ` that is nonnegative on {lean}`C.polyads`, and the total
charge over {lean}`C.polyads` is at most {lean}`ε` times the total selected support whenever that
total support is positive, then {lean}`H.TopRegularOverMostPolyads C η ε r`. -/
theorem topRegularOverMostPolyads_of_sum_charge_le
    (charge : Polyad3 C.skeleton → ℝ)
    (hcharge₀ : ∀ P ∈ C.polyads, 0 ≤ charge P) (hε : 0 ≤ ε)
    (hB : 0 < ∑ P ∈ C.polyads, #P.support →
      ∑ P ∈ C.polyads, charge P ≤ ε * ∑ P ∈ C.polyads, (#P.support : ℝ))
    (hloc : ∀ P ∈ C.polyads, ¬H.IsTopRegularOverPolyad P η r → (#P.support : ℝ) ≤ charge P) :
    H.TopRegularOverMostPolyads C η ε r := by
  rcases Nat.eq_zero_or_pos (∑ P ∈ C.polyads, #P.support) with hN₀ | hN
  · have hN₀' : ∑ P ∈ C.polyads, (#P.support : ℝ) = 0 := by exact_mod_cast hN₀
    rw [topRegularOverMostPolyads_iff, exceptionalPolyadMass_def, hN₀', div_zero]
    exact hε
  · rw [topRegularOverMostPolyads_iff_sum_card_support_le hε]
    calc ∑ P ∈ C.polyads with ¬H.IsTopRegularOverPolyad P η r, (#P.support : ℝ)
        = ∑ P ∈ C.polyads,
            if ¬H.IsTopRegularOverPolyad P η r then (#P.support : ℝ) else 0 := sum_filter _ _
      _ ≤ ∑ P ∈ C.polyads, charge P := by
          refine sum_le_sum fun P hPm ↦ ?_
          by_cases hP : H.IsTopRegularOverPolyad P η r
          · simp [hP, hcharge₀ P hPm]
          · simp [hP, hloc P hPm hP]
      _ ≤ ε * ∑ P ∈ C.polyads, (#P.support : ℝ) := hB hN

open Classical in
/-- Over a polyad decomposition {lean}`C`, if $`0 \le \varepsilon`, every $`(\eta, r)`-irregular
polyad $`P` has $`\#\operatorname{support}(P) \le \operatorname{charge}(P)` for a nonnegative charge
{lean}`charge : Polyad3 C.skeleton → ℝ`, and the total charge is at most
{lean}`ε * (Fintype.card V).descFactorial 3` whenever {lean}`0 < (Fintype.card V).descFactorial 3`,
then {lean}`H.TopRegularOverMostPolyads C η ε r`. -/
theorem topRegularOverMostPolyads_of_sum_charge_univ_le
    (hC : C.IsPolyadDecomposition) (charge : Polyad3 C.skeleton → ℝ)
    (hcharge₀ : ∀ P, 0 ≤ charge P) (hε : 0 ≤ ε)
    (hB : 0 < (Fintype.card V).descFactorial 3 →
      ∑ P, charge P ≤ ε * (Fintype.card V).descFactorial 3)
    (hloc : ∀ P, ¬H.IsTopRegularOverPolyad P η r → (#P.support : ℝ) ≤ charge P) :
    H.TopRegularOverMostPolyads C η ε r := by
  refine topRegularOverMostPolyads_of_sum_charge_le charge (fun P _ ↦ hcharge₀ P) hε
    (fun hN ↦ ?_) (fun P _ hP ↦ hloc P hP)
  have hsum : ∑ P ∈ C.polyads, (#P.support : ℝ) = (Fintype.card V).descFactorial 3 := by
    exact_mod_cast hC.sum_card_support
  rw [hC.sum_card_support] at hN
  calc ∑ P ∈ C.polyads, charge P
      ≤ ∑ P : Polyad3 C.skeleton, charge P := sum_le_univ_sum_of_nonneg hcharge₀
    _ ≤ ε * (Fintype.card V).descFactorial 3 := hB hN
    _ = ε * ∑ P ∈ C.polyads, (#P.support : ℝ) := by rw [hsum]

/-- Top regularity over most polyads weakens as the regularity parameter and the exceptional
proportion grow and as the rank drops. -/
theorem TopRegularOverMostPolyads.mono (h : H.TopRegularOverMostPolyads C η ε r)
    (hη : η ≤ η') (hε : ε ≤ ε') (hr : r' ≤ r) : H.TopRegularOverMostPolyads C η' ε' r' :=
  ((exceptionalPolyadMass_le_exceptionalPolyadMass hη hr).trans h).trans hε

/-- Rank-one exceptional mass bounds rank-{lean}`r` exceptional mass whenever
$`2^r \cdot \delta \le \eta^2` and {lean}`η` is positive. -/
theorem exceptionalPolyadMass_le_of_rank_one {δ : ℝ} (hη : 0 < η)
    (hδη : (2 : ℝ) ^ r * δ ≤ η ^ 2) :
    H.exceptionalPolyadMass C η r ≤ H.exceptionalPolyadMass C δ 1 := by
  classical
  rw [exceptionalPolyadMass_def, exceptionalPolyadMass_def]
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
    fun _ _ _ ↦ Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  intro P
  simp only [mem_filter]
  exact fun ⟨hP, h⟩ ↦ ⟨hP, fun h' ↦ h (h'.of_rank_one hη hδη)⟩

/-- Rank-one top regularity over most polyads implies rank-{lean}`r` top regularity over most
polyads whenever $`2^r \cdot \delta \le \eta^2` and {lean}`η` is positive. -/
theorem TopRegularOverMostPolyads.of_rank_one {δ : ℝ} (h : H.TopRegularOverMostPolyads C δ ε 1)
    (hη : 0 < η) (hδη : (2 : ℝ) ^ r * δ ≤ η ^ 2) :
    H.TopRegularOverMostPolyads C η ε r :=
  (exceptionalPolyadMass_le_of_rank_one hη hδη).trans h

/-- The explicit calibration $`\eta^2 / 2^r` of rank-one top regularity over most polyads suffices
for rank-{lean}`r` top regularity over most polyads at every positive parameter {lean}`η`. -/
theorem TopRegularOverMostPolyads.of_rank_one_div_pow
    (h : H.TopRegularOverMostPolyads C (η ^ 2 / (2 : ℝ) ^ r) ε 1) (hη : 0 < η) :
    H.TopRegularOverMostPolyads C η ε r := by
  refine h.of_rank_one hη ?_
  rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

/-- A coloring top-regular over every selected polyad is top-regular over most polyads, for every
nonnegative exceptional proportion. -/
theorem topRegularOverMostPolyads_of_forall
    (h : ∀ P ∈ C.polyads, H.IsTopRegularOverPolyad P η r) (hε : 0 ≤ ε) :
    H.TopRegularOverMostPolyads C η ε r :=
  (exceptionalPolyadMass_eq_zero h).trans_le hε

variable (C r) in
/-- A constant coloring is top-regular over most polyads of every triadic complex, for every
positive regularity parameter and every nonnegative exceptional proportion. -/
theorem topRegularOverMostPolyads_const (c₀ : κ) (hη : 0 < η) (hε : 0 ≤ ε) :
    (const c₀ : Colored3Graph κ V).TopRegularOverMostPolyads C η ε r :=
  topRegularOverMostPolyads_of_forall (fun P _ ↦ isTopRegularOverPolyad_const P r c₀ hη) hε

/-! ### Exceptional routes -/

variable (H C) in
open Classical in
/-- *Exceptional routes.* At most
$`\binom{k}{3} \cdot \operatorname{exceptionalPolyadMass}(H, C, \eta, r) \cdot |V|^k` embeddings
$`f` of type {lean}`Fin k ↪ V` send some increasing triple $`i < j < l` into the support of a
selected polyad over which {lean}`H` is not $`(\eta, r)`-top-regular. Every labelled copy of a
{lean}`k`-vertex pattern routed through an exceptional polyad is such an embedding, so this bounds
the part of an induced count that top regularity does not control. Since {lean}`k.choose 3 ≤ k ^ 3`,
the bound is at most {lean}`(k ^ 3 : ℝ) * H.exceptionalPolyadMass C η r * (Fintype.card V : ℝ) ^ k`.
-/
theorem exceptional_route_mass_le (k : ℕ) (η : ℝ) (r : ℕ) :
    (#{f : Fin k ↪ V | ∃ P ∈ C.polyads, ¬H.IsTopRegularOverPolyad P η r ∧
        ∃ i j l : Fin k, i < j ∧ j < l ∧ ∃ x ∈ P.support, x.val = ![f i, f j, f l]} : ℝ) ≤
      k.choose 3 * H.exceptionalPolyadMass C η r * (Fintype.card V : ℝ) ^ k := by
  set n := Fintype.card V
  -- The triples supported by the irregular selected polyads.
  let T : Finset (Fin 3 → V) := {P ∈ C.polyads | ¬H.IsTopRegularOverPolyad P η r}.biUnion
    fun P ↦ P.support.map (Function.Embedding.subtype _)
  have hT : (#T : ℝ) ≤ H.exceptionalPolyadMass C η r * n.descFactorial 3 := by
    refine le_trans ?_ (topRegularOverMostPolyads_iff.2 le_rfl).sum_card_support_le
    exact_mod_cast card_biUnion_le.trans_eq (by simp)
  -- Each such embedding sends the increasing enumeration of some triple into `T`.
  have hsub : #{f : Fin k ↪ V | ∃ P ∈ C.polyads, ¬H.IsTopRegularOverPolyad P η r ∧
      ∃ i j l : Fin k, i < j ∧ j < l ∧ ∃ x ∈ P.support, x.val = ![f i, f j, f l]} ≤
      Nat.card {f : Fin k ↪ V // ∃ g : Fin 3 ↪o Fin k, ⇑f ∘ g ∈ T} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card fun f hf ↦ ?_
    obtain ⟨P, hP, hirr, i, j, l, hij, hjl, x, hx, hxf⟩ := (mem_filter.1 hf).2
    refine mem_filter.2 ⟨mem_univ _, OrderEmbedding.ofStrictMono ![i, j, l]
      (Fin.strictMono_iff_lt_succ.2 fun m ↦ by fin_cases m; exacts [hij, hjl]), ?_⟩
    refine mem_biUnion.2 ⟨P, mem_filter.2 ⟨hP, hirr⟩, mem_map.2 ⟨x, hx, ?_⟩⟩
    ext m
    fin_cases m <;> simp [hxf]
  have hcount := T.natCard_embedding_exists_comp_mem_le (β := Fin k)
  rw [Fintype.card_fin] at hcount
  have hmass := exceptionalPolyadMass_nonneg (H := H) (C := C) (η := η) (r := r)
  calc _ ≤ (k.choose 3 * #T * n ^ (k - 3) : ℝ) := by exact_mod_cast hsub.trans hcount
    _ ≤ k.choose 3 * (H.exceptionalPolyadMass C η r * n.descFactorial 3) * n ^ (k - 3) := by
      gcongr
    _ ≤ k.choose 3 * H.exceptionalPolyadMass C η r * n ^ k := by
      obtain hk | hk := lt_or_ge k 3
      · simp [Nat.choose_eq_zero_of_lt hk]
      -- For `k ≥ 3`, `(n)₃ n ^ (k - 3) ≤ n ^ 3 n ^ (k - 3) = n ^ k`.
      have hpow : (n.descFactorial 3 : ℝ) * n ^ (k - 3) ≤ (n : ℝ) ^ k := by
        calc (n.descFactorial 3 : ℝ) * n ^ (k - 3) ≤ (n : ℝ) ^ 3 * n ^ (k - 3) := by
              gcongr
              exact_mod_cast Nat.descFactorial_le_pow n 3
          _ = (n : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_cancel' hk]
      simp only [mul_assoc] at hpow ⊢
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hmass) (Nat.cast_nonneg _)

end Colored3Graph

end TauCeti
