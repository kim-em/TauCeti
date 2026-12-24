/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Homeomorph.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The non-wandering set of a self-map

A point $`x` of a topological space is _non-wandering_ for a self-map $`f` when every neighbourhood
$`U` of $`x` meets its image {forward_lean}`f^[n] '' U` under some iterate with $`n \ge 1`. This
file defines the set of non-wandering points and proves its basic properties.

## Main definitions

* {forward}`TauCeti.nonwanderingSet` of $`f`: the set of non-wandering points of $`f`.

## Main results

* {forward}`TauCeti.isClosed_nonwanderingSet`: the non-wandering set is closed.
* {forward}`Function.IsPeriodicPt.mem_nonwanderingSet`: every periodic point is non-wandering.
* {forward}`Continuous.mapsTo_nonwanderingSet`: a continuous map sends the non-wandering set into
  itself; {forward}`Homeomorph.image_nonwanderingSet`: a homeomorphism maps it onto itself.
* {forward}`Homeomorph.nonwanderingSet_symm`: a homeomorphism and its inverse have the same
  non-wandering set.
* {forward}`Homeomorph.nonwanderingSet_symm_comp_comp`: the non-wandering set of a conjugate
  $`e^{-1} \circ g \circ e` is the preimage under $`e` of the non-wandering set of $`g`.
* {forward}`MeasureTheory.Conservative.nonwanderingSet_eq_univ` and
  {forward}`MeasureTheory.MeasurePreserving.nonwanderingSet_eq_univ`: if $`f` is conservative for a
  measure that is positive on nonempty open sets, for instance if it preserves a finite measure of
  full support, every point is non-wandering (topological Poincaré recurrence).
* {forward}`Dense.nonwanderingSet_eq_univ`: if every point of a dense set is non-wandering, so
  is every point.
* {forward}`Continuous.nonwanderingSet_eq_univ_of_isTopologicallyTransitive`: a continuous map with
  dense range that is topologically transitive in forward time has every point non-wandering.
* {forward}`Function.Semiconj.mapsTo_nonwanderingSet`: a continuous semiconjugacy from $`g` to $`f`
  sends non-wandering points of $`g` to non-wandering points of $`f`; with dense range, it transfers
  $`\operatorname{nonwanderingSet}(g) = \operatorname{univ}` to
  $`\operatorname{nonwanderingSet}(f) = \operatorname{univ}`
  ({forward}`Function.Semiconj.nonwanderingSet_eq_univ`).

## References

* M. R. Herman, _Sur les courbes invariantes par les difféomorphismes de l'anneau_, Vol. 1,
  Astérisque 103-104, 1983, Chapitre I, 3.4.3 and 3.4.4.
-/

public section

open Set Filter Function MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {f g : X → X} {x : X} {s : Set X}

namespace TauCeti

/-- The non-wandering set of a self-map {lean}`f` of a topological space: the points $`x` such that
every neighbourhood $`U` of $`x` meets its image {forward_lean}`f^[n] '' U` under some iterate with
$`n \ge 1`. -/
def nonwanderingSet (f : X → X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ U).Nonempty}

/-- Unfolding lemma for {name}`nonwanderingSet`. -/
theorem mem_nonwanderingSet_iff :
    x ∈ nonwanderingSet f ↔ ∀ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ U).Nonempty :=
  Iff.rfl

/-- It suffices to test the open neighbourhoods. -/
theorem mem_nonwanderingSet_iff_forall_isOpen :
    x ∈ nonwanderingSet f ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ U).Nonempty := by
  refine ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦ ?_⟩
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨n, hn, y, hy⟩ := h V hV hxV
  exact ⟨n, hn, y, image_mono hVU hy.1, hVU hy.2⟩

/-- A point is non-wandering when every neighbourhood $`U` contains a point $`y` with
$`f^n y \in U` for some $`n \ge 1`. -/
theorem mem_nonwanderingSet_iff_exists_iterate_mem :
    x ∈ nonwanderingSet f ↔ ∀ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ ∃ y ∈ U, f^[n] y ∈ U := by
  simp only [mem_nonwanderingSet_iff, Set.Nonempty, mem_inter_iff, mem_image]
  refine forall₂_congr fun U _ ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, h⟩⟩

/-- The non-wandering set is closed. -/
theorem isClosed_nonwanderingSet (f : X → X) : IsClosed (nonwanderingSet f) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_)
  rw [mem_compl_iff, mem_nonwanderingSet_iff_forall_isOpen] at hx
  push Not at hx
  obtain ⟨U, hU, hxU, hUf⟩ := hx
  refine ⟨U, fun y hyU hy ↦ ?_, hU, hxU⟩
  obtain ⟨n, hn, hne⟩ := hy U (hU.mem_nhds hyU)
  exact hne.ne_empty (hUf n hn)

/-- A set of non-wandering points has non-wandering closure. -/
theorem closure_subset_nonwanderingSet (h : s ⊆ nonwanderingSet f) :
    closure s ⊆ nonwanderingSet f :=
  (isClosed_nonwanderingSet f).closure_subset_iff.2 h

end TauCeti

open TauCeti

/-- If every point of a dense set is non-wandering, then every point is non-wandering. -/
theorem Dense.nonwanderingSet_eq_univ (hs : Dense s) (h : s ⊆ nonwanderingSet f) :
    nonwanderingSet f = univ :=
  univ_subset_iff.1 (hs.closure_eq ▸ closure_subset_nonwanderingSet h)

/-- Every periodic point is non-wandering. -/
theorem Function.IsPeriodicPt.mem_nonwanderingSet {n : ℕ} (hx : IsPeriodicPt f n x)
    (hn : 0 < n) : x ∈ nonwanderingSet f :=
  fun _ hU ↦ ⟨n, hn, x, ⟨x, mem_of_mem_nhds hU, hx.eq⟩, mem_of_mem_nhds hU⟩

/-- Every fixed point is non-wandering. -/
theorem Function.IsFixedPt.mem_nonwanderingSet (hx : IsFixedPt f x) :
    x ∈ nonwanderingSet f :=
  (hx.isPeriodicPt 1).mem_nonwanderingSet one_pos

/-- If a continuous map {lean}`φ` semiconjugates {lean}`g` to {lean}`f`, it sends the non-wandering
points of {lean}`g` to non-wandering points of {lean}`f`. -/
theorem Function.Semiconj.mapsTo_nonwanderingSet {Y : Type*} [TopologicalSpace Y] {φ : Y → X}
    {g : Y → Y} (h : Semiconj φ g f) (hφ : Continuous φ) :
    MapsTo φ (nonwanderingSet g) (nonwanderingSet f) := by
  intro x hx
  rw [mem_nonwanderingSet_iff_exists_iterate_mem] at hx ⊢
  intro U hU
  obtain ⟨n, hn, y, hy, hny⟩ := hx _ (hφ.continuousAt hU)
  exact ⟨n, hn, φ y, hy, by rwa [← (h.iterate_right n).eq]⟩

/-- If a continuous map {lean}`φ` with dense range semiconjugates {lean}`g` to {lean}`f` and every
point is non-wandering for {lean}`g`, then every point is non-wandering for {lean}`f`. -/
theorem Function.Semiconj.nonwanderingSet_eq_univ {Y : Type*} [TopologicalSpace Y] {φ : Y → X}
    {g : Y → Y} (h : Semiconj φ g f) (hφ : Continuous φ) (hd : DenseRange φ)
    (hg : nonwanderingSet g = univ) : nonwanderingSet f = univ :=
  hd.nonwanderingSet_eq_univ <| range_subset_iff.2 fun y ↦
    h.mapsTo_nonwanderingSet hφ (hg ▸ mem_univ y)

/-- A continuous map {lean}`f` with dense range that is topologically transitive in forward time has
every point non-wandering. -/
theorem Continuous.nonwanderingSet_eq_univ_of_isTopologicallyTransitive
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] (hf : Continuous f)
    (hd : DenseRange f) : nonwanderingSet f = univ := by
  -- Transitivity carries `U` into its preimage `f ⁻¹' U` under some iterate `f^[n]`, so `U`
  -- returns to itself at the positive time `n + 1`.
  refine eq_univ_of_forall fun x ↦ mem_nonwanderingSet_iff_forall_isOpen.2 fun U hU hxU ↦ ?_
  obtain ⟨⟨n⟩, -, ⟨y, hy, rfl⟩, hny⟩ :=
    MulAction.IsTopologicallyTransitive.exists_smul_inter (M := IterateMulAct f) hU ⟨x, hxU⟩
      (hU.preimage hf) (hd.exists_mem_open hU ⟨x, hxU⟩)
  refine ⟨n + 1, n.succ_pos, f^[n + 1] y, mem_image_of_mem _ hy, ?_⟩
  rwa [iterate_succ_apply', ← IterateMulAct.mk_smul]

/-- A continuous map sends its non-wandering set into itself. -/
theorem Continuous.mapsTo_nonwanderingSet (hf : Continuous f) :
    MapsTo f (nonwanderingSet f) (nonwanderingSet f) :=
  (Function.Commute.refl f).mapsTo_nonwanderingSet hf

/-- If {lean}`g` is a left inverse of {lean}`f`, every non-wandering point of {lean}`f` is
non-wandering for {lean}`g`. -/
theorem Function.LeftInverse.nonwanderingSet_subset (h : LeftInverse g f) :
    nonwanderingSet f ⊆ nonwanderingSet g := by
  intro x hx
  rw [mem_nonwanderingSet_iff_exists_iterate_mem] at hx ⊢
  intro U hU
  obtain ⟨n, hn, y, hy, hny⟩ := hx U hU
  exact ⟨n, hn, f^[n] y, hny, by rwa [(h.iterate n) y]⟩

namespace TauCeti

/-- The periodic points of {lean}`f` are non-wandering. -/
theorem periodicPts_subset_nonwanderingSet : periodicPts f ⊆ nonwanderingSet f :=
  fun _ ⟨_, hn, hx⟩ ↦ hx.mem_nonwanderingSet hn

/-- Every point is non-wandering for the identity map. -/
@[simp]
theorem nonwanderingSet_id : nonwanderingSet (id : X → X) = univ :=
  eq_univ_of_forall fun _ ↦ (isFixedPt_id _).mem_nonwanderingSet

end TauCeti

namespace Homeomorph

/-- A homeomorphism and its inverse have the same non-wandering set. -/
@[simp]
theorem nonwanderingSet_symm (e : X ≃ₜ X) : nonwanderingSet e.symm = nonwanderingSet e :=
  (Function.LeftInverse.nonwanderingSet_subset (g := e.symm) (f := e) e.symm_apply_apply).antisymm
    (Function.LeftInverse.nonwanderingSet_subset (g := e) (f := e.symm) e.apply_symm_apply) |>.symm

/-- A homeomorphism maps its non-wandering set onto itself. -/
@[simp]
theorem image_nonwanderingSet (e : X ≃ₜ X) : e '' nonwanderingSet e = nonwanderingSet e := by
  refine e.continuous.mapsTo_nonwanderingSet.image_subset.antisymm fun x hx ↦ ?_
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  rw [← nonwanderingSet_symm] at hx ⊢
  exact e.symm.continuous.mapsTo_nonwanderingSet hx

/-- The preimage of the non-wandering set under the homeomorphism is the set itself. -/
@[simp]
theorem preimage_nonwanderingSet (e : X ≃ₜ X) : e ⁻¹' nonwanderingSet e = nonwanderingSet e := by
  calc e ⁻¹' nonwanderingSet e = e ⁻¹' (e '' nonwanderingSet e) := by
        rw [image_nonwanderingSet]
    _ = nonwanderingSet e := e.preimage_image _

/-- Conjugating a self-map {lean}`g` by a homeomorphism {lean}`e` pulls back its non-wandering set:
the non-wandering set of $`e^{-1} \circ g \circ e` is the preimage under {lean}`e` of the
non-wandering set of {lean}`g`. -/
theorem nonwanderingSet_symm_comp_comp {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (g : Y → Y) : nonwanderingSet (e.symm ∘ g ∘ e) = e ⁻¹' nonwanderingSet g := by
  refine Subset.antisymm (Semiconj.mapsTo_nonwanderingSet (fun x ↦ ?_) e.continuous)
    fun x hx ↦ ?_
  · simp
  · simpa using Semiconj.mapsTo_nonwanderingSet (φ := e.symm) (f := e.symm ∘ g ∘ e)
      (fun y ↦ by simp) e.symm.continuous hx

end Homeomorph

namespace MeasureTheory

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- Topological Poincaré recurrence: if {lean}`f` is conservative for a measure that is positive on
nonempty open sets, every point is non-wandering. -/
theorem Conservative.nonwanderingSet_eq_univ (hf : Conservative f μ) :
    nonwanderingSet f = univ := by
  refine eq_univ_of_forall fun x ↦ mem_nonwanderingSet_iff_forall_isOpen.2 fun U hU hxU ↦ ?_
  obtain ⟨y, hy, m, hm, hmy⟩ :=
    hf.exists_mem_iterate_mem hU.measurableSet.nullMeasurableSet (hU.measure_ne_zero μ ⟨x, hxU⟩)
  exact ⟨m, Nat.pos_of_ne_zero hm, f^[m] y, mem_image_of_mem _ hy, hmy⟩

/-- If {lean}`f` preserves a finite measure of full support (positive on nonempty open sets), every
point is non-wandering. -/
theorem MeasurePreserving.nonwanderingSet_eq_univ [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) : nonwanderingSet f = univ :=
  hf.conservative.nonwanderingSet_eq_univ

end MeasureTheory
