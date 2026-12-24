/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Kempe
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotating the colours at a vertex

Given a proper edge-colouring $`c` of a simple graph, a vertex $`x` and a permutation $`\sigma`
sending neighbours of $`x` to neighbours of $`x`, the rotation at $`x` by $`\sigma` gives each edge
$`s(x, z)` the colour of $`s(x, \sigma z)` and keeps every edge away from $`x`. It is again a proper
edge-colouring when each new colour at a neighbour $`z` of $`x` is the old one or is missing at
$`z`. Shifting the colours along a fan in the proof of Vizing's theorem is such a rotation (Diestel,
_Graph Theory_, proof of Theorem 5.3.2, pp. 132–133).

A rotation at $`x` keeps every colour missing at $`x`, and it changes the Kempe graph of two colours
only at $`x`. If one of the two colours is missing at $`x`, then $`x` has at most one Kempe
neighbour after the rotation, and a Kempe chain of the rotation that ends at $`x` becomes a Kempe
chain of $`c` ending at that neighbour.

## Main declarations

* {forward}`SimpleGraph.EdgeColoring.IsRotation`: $`d` is the rotation of $`c` at $`x` by $`\sigma`.
* {forward}`SimpleGraph.EdgeColoring.exists_isRotation`: the rotation is a proper edge-colouring
  when each new colour is the old one or is missing at the far end.
* {forward}`SimpleGraph.EdgeColoring.IsRotation.mem_missingColors_self` and
  {forward}`SimpleGraph.EdgeColoring.IsRotation.mem_missingColors_of_ne`: missing colours after a
  rotation.
* {forward}`SimpleGraph.EdgeColoring.IsRotation.reachable_kempeGraph`: Kempe chains through a
  rotation.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {β : Type*}

namespace EdgeColoring

/-- {lean}`d` is obtained from {lean}`c` by giving each edge $`s(x, z)` the colour of
$`s(x, \sigma z)`, where {lean}`σ` permutes the neighbours of {lean}`x`, and keeping every edge away
from {lean}`x`. -/
structure IsRotation (c d : G.EdgeColoring β) (x : V) (σ : Equiv.Perm V) : Prop where
  /-- {lean}`σ` sends neighbours of {lean}`x` to neighbours of {lean}`x`. -/
  adj : ∀ z, G.Adj x z → G.Adj x (σ z)
  /-- Every edge away from {lean}`x` keeps its colour. -/
  apply_of_notMem : ∀ e : G.edgeSet, x ∉ (e : Sym2 V) → d e = c e
  /-- The edge $`s(x, z)` receives the colour of {lean}`s(x, σ z)`. -/
  apply_mk : ∀ z (h : G.Adj x z) (h' : G.Adj x (σ z)), d ⟨s(x, z), h⟩ = c ⟨s(x, σ z), h'⟩

/-- A rotation at {lean}`x` by {lean}`σ` is an edge-colouring when each new colour at a neighbour
$`z` of {lean}`x` is the old one or is missing at $`z`. -/
theorem exists_isRotation (c : G.EdgeColoring β) (x : V) (σ : Equiv.Perm V)
    (hσ : ∀ z, G.Adj x z → G.Adj x (σ z))
    (hval : ∀ z (h : G.Adj x z), c ⟨s(x, σ z), hσ z h⟩ = c ⟨s(x, z), h⟩ ∨
      c ⟨s(x, σ z), hσ z h⟩ ∈ missingColors c z) :
    ∃ d : G.EdgeColoring β, IsRotation c d x σ := by
  classical
  let f : G.edgeSet → β := fun e ↦ if h : x ∈ (e : Sym2 V) then
    c ⟨s(x, σ (Sym2.Mem.other h)),
      hσ _ (by rw [← mem_edgeSet, Sym2.other_spec h]; exact e.property)⟩
    else c e
  have hf₁ : ∀ e : G.edgeSet, x ∉ (e : Sym2 V) → f e = c e := fun e h ↦ dite_eq_right h
  have hf₂ : ∀ z (h : G.Adj x z) (h' : G.Adj x (σ z)), f ⟨s(x, z), h⟩ = c ⟨s(x, σ z), h'⟩ := by
    intro z h h'
    have hx : x ∈ s(x, z) := Sym2.mem_mk_left x z
    refine (dite_eq_left hx).trans (apply_mk_congr c ?_ _ _)
    rw [Sym2.congr_right.1 (Sym2.other_spec hx)]
  refine ⟨mk f fun e₁ e₂ y hne hy₁ hy₂ ↦ ?_, ⟨hσ, fun e h ↦ (congrFun (coe_mk f _) e).trans
    (hf₁ e h), fun z h h' ↦ (congrFun (coe_mk f _) _).trans (hf₂ z h h')⟩⟩
  obtain ⟨e₁, he₁⟩ := e₁
  obtain ⟨e₂, he₂⟩ := e₂
  -- An edge `s(x, y)` at `x` against an edge `e` at `y` away from `x`.
  have hmixed : ∀ (y : V) (he : G.Adj x y) (e : G.edgeSet), y ∈ (e : Sym2 V) →
      e ≠ ⟨s(x, y), he⟩ → c ⟨s(x, σ y), hσ y he⟩ ≠ c e := by
    intro y he e hy hne
    rcases hval y he with h | h
    · rw [h]
      exact ne_of_mem c hne.symm (Sym2.mem_mk_right x y) hy
    · exact (mem_missingColors.1 h e hy).symm
  by_cases h₁ : x ∈ e₁ <;> by_cases h₂ : x ∈ e₂
  · obtain ⟨z₁, rfl⟩ := Sym2.mem_iff_exists.1 h₁
    obtain ⟨z₂, rfl⟩ := Sym2.mem_iff_exists.1 h₂
    rw [hf₂ z₁ he₁ (hσ z₁ he₁), hf₂ z₂ he₂ (hσ z₂ he₂)]
    refine ne_of_mem c (fun h ↦ hne ?_) (Sym2.mem_mk_left x _) (Sym2.mem_mk_left x _)
    obtain rfl := σ.injective (Sym2.congr_right.1 (congrArg Subtype.val h))
    rfl
  · obtain ⟨z₁, rfl⟩ := Sym2.mem_iff_exists.1 h₁
    obtain rfl : y = z₁ := (Sym2.mem_iff.1 hy₁).resolve_left fun h ↦ h₂ (h ▸ hy₂)
    rw [hf₂ y he₁ (hσ y he₁), hf₁ ⟨e₂, he₂⟩ h₂]
    exact hmixed y he₁ _ hy₂ hne.symm
  · obtain ⟨z₂, rfl⟩ := Sym2.mem_iff_exists.1 h₂
    obtain rfl : y = z₂ := (Sym2.mem_iff.1 hy₂).resolve_left fun h ↦ h₁ (h ▸ hy₁)
    rw [hf₂ y he₂ (hσ y he₂), hf₁ ⟨e₁, he₁⟩ h₁]
    exact (hmixed y he₂ _ hy₁ hne).symm
  · rw [hf₁ ⟨e₁, he₁⟩ h₁, hf₁ ⟨e₂, he₂⟩ h₂]
    exact ne_of_mem c hne hy₁ hy₂

namespace IsRotation

variable {c d : G.EdgeColoring β} {x : V} {σ : Equiv.Perm V}

/-- A rotation at {lean}`x` keeps every colour missing at {lean}`x`. -/
theorem mem_missingColors_self (hd : IsRotation c d x σ) {p : β}
    (hp : p ∈ missingColors c x) : p ∈ missingColors d x := by
  refine mem_missingColors.2 fun e hxe he ↦ ?_
  obtain ⟨e, he'⟩ := e
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  rw [hd.apply_mk z he' (hd.adj z he')] at he
  exact mem_missingColors.1 hp _ (Sym2.mem_mk_left _ _) he

/-- A colour missing at $`z \ne x` stays missing after a rotation at {lean}`x`, unless $`s(x, z)`
takes it. -/
theorem mem_missingColors_of_ne (hd : IsRotation c d x σ) {z : V} (hzx : z ≠ x) {p : β}
    (hp : p ∈ missingColors c z) (hσz : ∀ h : G.Adj x (σ z), c ⟨s(x, σ z), h⟩ ≠ p) :
    p ∈ missingColors d z := by
  refine EdgeColoring.mem_missingColors.2 fun e hze he ↦ ?_
  obtain ⟨e, he'⟩ := e
  by_cases hx : x ∈ e
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hx
    obtain rfl : z = w := (Sym2.mem_iff.1 hze).resolve_left hzx
    exact hσz _ ((hd.apply_mk z he' (hd.adj z he')).symm.trans he)
  · rw [hd.apply_of_notMem _ hx] at he
    exact EdgeColoring.mem_missingColors.1 hp _ hze he

/-- If every edge of colour {lean}`q` is $`s(x, y_0)` and {lean}`σ` sends only {lean}`z₀` to
{lean}`y₀`, then after the rotation every edge of colour {lean}`q` is $`s(x, z_0)`. -/
theorem eq_of_apply_eq (hd : IsRotation c d x σ) {q : β} {y₀ z₀ : V}
    (hq : ∀ e : G.edgeSet, c e = q → (e : Sym2 V) = s(x, y₀)) (hz₀ : ∀ z, σ z = y₀ → z = z₀)
    (e : G.edgeSet) (he : d e = q) : (e : Sym2 V) = s(x, z₀) := by
  obtain ⟨e, he'⟩ := e
  by_cases hx : x ∈ e
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx
    rw [hd.apply_mk z he' (hd.adj z he')] at he
    have := hq _ he
    simp only at this ⊢
    rw [hz₀ z (Sym2.congr_right.1 this)]
  · rw [hd.apply_of_notMem _ hx] at he
    have := hq _ he
    simp only at this
    exact absurd (this ▸ Sym2.mem_mk_left x y₀) hx

/-- An edge of the Kempe graph of a rotation at {lean}`x` that avoids {lean}`x` is an edge of the
Kempe graph of {lean}`c`. -/
theorem kempeGraph_adj_of_ne (hd : IsRotation c d x σ) {p q : β} {v w : V}
    (h : (kempeGraph d p q).Adj v w) (hv : v ≠ x) (hw : w ≠ x) : (kempeGraph c p q).Adj v w := by
  obtain ⟨hvw, hpq⟩ := EdgeColoring.kempeGraph_adj.1 h
  refine EdgeColoring.kempeGraph_adj.2 ⟨hvw, ?_⟩
  rwa [← hd.apply_of_notMem _ fun hx ↦
    (Sym2.mem_iff.1 hx).elim (fun h ↦ hv h.symm) fun h ↦ hw h.symm]

end IsRotation

/-- Kempe chains through a rotation. Let {lean}`q` be missing at {lean}`x` and let $`s(x, z_1)` be
the edge of colour {lean}`p` at {lean}`x`. If $`y \ne x` is joined to {lean}`x` in the Kempe graph
of {lean}`p` and {lean}`q` of a rotation of {lean}`c` at {lean}`x` by {lean}`σ`, then {lean}`y` is
joined to {lean}`σ⁻¹ z₁` in the Kempe graph of {lean}`c`: the only Kempe edge at {lean}`x` after the
rotation is the one to {lean}`σ⁻¹ z₁`, and the other Kempe edges are those of {lean}`c`. -/
theorem IsRotation.reachable_kempeGraph {c d : G.EdgeColoring β} {x : V}
    {σ : Equiv.Perm V} (hd : IsRotation c d x σ) {p q : β} (hq : q ∈ missingColors c x)
    {z₁ : V} (hz₁ : G.Adj x z₁) (hcz₁ : c ⟨s(x, z₁), hz₁⟩ = p) {y : V} (hy : y ≠ x)
    (h : (kempeGraph d p q).Reachable y x) : (kempeGraph c p q).Reachable y (σ.symm z₁) := by
  refine reachable_of_reachable_of_adj (fun v w h hv hw ↦ hd.kempeGraph_adj_of_ne h hv hw)
    (fun v hv ↦ ?_) hy h
  obtain ⟨hxv, hc⟩ := EdgeColoring.kempeGraph_adj.1 hv.symm
  rw [hd.apply_mk v hxv (hd.adj v hxv)] at hc
  rcases hc with hc | hc
  · exact (Equiv.eq_symm_apply σ).2 (eq_of_apply_mk_eq c _ hz₁ (hc.trans hcz₁.symm))
  · exact absurd hc (EdgeColoring.mem_missingColors.1 hq _ (Sym2.mem_mk_left _ _))

end EdgeColoring

end SimpleGraph
