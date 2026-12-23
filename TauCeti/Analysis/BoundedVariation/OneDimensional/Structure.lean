/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Topology.Instances.Real.RegularOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# Sets of locally finite perimeter on the line are unions of intervals

Let $`\Omega \subseteq \mathbb{R}` be open and let $`s \subseteq \mathbb{R}` be a null-measurable
set of locally finite perimeter in $`\Omega`. Then $`s \cap \Omega` agrees almost everywhere with
$`W \cap \Omega` for an open set $`W \subseteq \mathbb{R}` whose connected components, open
intervals, have pairwise disjoint closures, and whose frontier in $`\Omega`, the set of endpoints of
these intervals lying in $`\Omega`, is the essential boundary $`\partial^e s \cap \Omega`, a locally
finite subset of $`\Omega`
({forward}`TauCeti.Real.exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter`).

## Proof

The essential boundary meets every compact subset of $`\Omega` in finitely many points
({name}`TauCeti.Real.finite_essentialBoundary_inter_of_perimeter_ne_top`), so every point of
$`\Omega` off $`\partial^e s` has a ball in $`\Omega` without essential boundary points, on which
$`s` is null or conull
({name}`TauCeti.Real.measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero`); such a ball lies in
the essential interior or in the essential exterior of $`s`
({name}`TauCeti.Real.ball_subset_essentialInterior_or_essentialExterior`). Hence
$`W_0 = \Omega \cap \partial^i s`, the points of $`\Omega` of density one, is open, and it agrees
almost everywhere with $`s \cap \Omega` by Lebesgue's density theorem. Two intervals of $`W_0` may
share an endpoint outside $`\Omega`; the regularization
$`W = \operatorname{interior}(\operatorname{closure}(W_0))` merges them, adds to $`W_0` only points
of $`\partial^e s` inside $`\Omega`, and is a regular open set, whose components have pairwise
disjoint closures ({name}`TauCeti.Real.disjoint_closure_connectedComponentIn`).

## Main results

* {forward}`TauCeti.Real.finite_essentialBoundary_inter_of_locallyFinite_perimeter`: the essential
  boundary of a set of locally finite perimeter in $`\Omega` meets each compact subset of $`\Omega`
  in a finite set.
* {forward}`TauCeti.Real.isOpen_essentialInterior_inter_of_locallyFinite_perimeter`: its points of
  density one in $`\Omega` form an open set.
* {forward}`TauCeti.Real.frontier_interior_closure_essentialInterior_inter_of_locallyFinite_perimeter`:
  the frontier in $`\Omega` of the regularization of this open set is $`\partial^e s \cap \Omega`.
* {forward}`TauCeti.Real.exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter`: the structure
  statement.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, _On the isoperimetric deficit in Gauss space_,
  Amer. J. Math. (2011) (the one-dimensional characterization of sets of finite perimeter).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

namespace TauCeti.Real

variable {s : Set ℝ} {Ω : Opens ℝ}

/-- *Locally finite essential boundary.* If {lean}`s` has locally finite perimeter in {lean}`Ω`, the
essential boundary of {lean}`s` meets every compact subset of {lean}`Ω` in finitely many points. -/
theorem finite_essentialBoundary_inter_of_locallyFinite_perimeter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞)
    {K : Set ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (essentialBoundary volume s ∩ K).Finite := by
  obtain ⟨U, hKU, hU⟩ := hfin K hK hKΩ
  exact (finite_essentialBoundary_inter_of_perimeter_ne_top hs hU).subset
    (inter_subset_inter_right _ hKU)

/-- Every point of {lean}`Ω` off the essential boundary of a set of locally finite perimeter in
{lean}`Ω` has a ball in {lean}`Ω` that lies in the points of {lean}`Ω` of density one or misses
their closure. -/
private theorem exists_ball_subset_or_disjoint (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞)
    {x : ℝ} (hxΩ : x ∈ Ω) (hx : x ∉ essentialBoundary volume s) :
    ∃ ε > 0, ball x ε ⊆ Ω ∧ (ball x ε ⊆ essentialInterior volume s ∩ Ω ∨
      Disjoint (ball x ε) (closure (essentialInterior volume s ∩ Ω))) := by
  obtain ⟨U, hxU, hU⟩ := hfin {x} isCompact_singleton (singleton_subset_iff.2 hxΩ)
  have hF := finite_essentialBoundary_inter_of_perimeter_ne_top hs hU
  have hV : IsOpen (((U : Set ℝ) ∩ Ω) \ (essentialBoundary volume s ∩ U)) :=
    (U.isOpen.inter Ω.isOpen).sdiff hF.isClosed
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x
    ⟨⟨singleton_subset_iff.1 hxU, hxΩ⟩, fun h => hx h.1⟩
  have hεΩ : ball x ε ⊆ Ω := fun y hy => (hεV hy).1.2
  refine ⟨ε, hε, hεΩ, ?_⟩
  rcases ball_subset_essentialInterior_or_essentialExterior hs
    (fun y hy hyE => (hεV hy).2 ⟨hyE, (hεV hy).1.1⟩) with h | h
  · exact Or.inl (subset_inter h hεΩ)
  · refine Or.inr (Disjoint.closure_right (disjoint_left.2 fun y hy hyW => ?_) isOpen_ball)
    exact disjoint_left.1 disjoint_essentialInterior_essentialExterior hyW.1 (h hy)

/-- *The points of density one form an open set.* If {lean}`s` has locally finite perimeter in
{lean}`Ω`, the points of {lean}`Ω` at which {lean}`s` has density one form an open set. -/
theorem isOpen_essentialInterior_inter_of_locallyFinite_perimeter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    IsOpen (essentialInterior volume s ∩ Ω) := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨ε, hε, -, h | h⟩ :=
    exists_ball_subset_or_disjoint hs hfin hx.2 fun h => (mem_essentialBoundary.1 h).1 hx.1
  · exact ⟨ε, hε, h⟩
  · exact absurd (subset_closure hx) (disjoint_left.1 h (mem_ball_self hε))

/-- The regularization $`\operatorname{interior}(\operatorname{closure}(\partial^i s \cap \Omega))`
adds to the points of {lean}`Ω` of density one only points of the essential boundary. -/
private theorem interior_closure_inter_subset (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    interior (closure (essentialInterior volume s ∩ Ω)) ∩ Ω ⊆
      (essentialInterior volume s ∩ Ω) ∪ essentialBoundary volume s := by
  rintro x ⟨hxW, hxΩ⟩
  by_cases hxE : x ∈ essentialBoundary volume s
  · exact Or.inr hxE
  obtain ⟨ε, hε, -, h | h⟩ := exists_ball_subset_or_disjoint hs hfin hxΩ hxE
  · exact Or.inl (h (mem_ball_self hε))
  · exact absurd (interior_subset hxW) (disjoint_left.1 h (mem_ball_self hε))

/-- *The endpoints of the regularized intervals.* If {lean}`s` has locally finite perimeter in
{lean}`Ω`, the frontier in {lean}`Ω` of the regularization
$`\operatorname{interior}(\operatorname{closure}(\partial^i s \cap \Omega))` of the points of
{lean}`Ω` of density one is the essential boundary $`\partial^e s \cap \Omega`. -/
theorem frontier_interior_closure_essentialInterior_inter_of_locallyFinite_perimeter
    (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    frontier (interior (closure (essentialInterior volume s ∩ Ω))) ∩ Ω =
      essentialBoundary volume s ∩ Ω := by
  set E := essentialBoundary volume s
  set W₀ := essentialInterior volume s ∩ Ω
  set W := interior (closure W₀)
  have hW₀W : W₀ ⊆ W :=
    (isOpen_essentialInterior_inter_of_locallyFinite_perimeter hs hfin).subset_interior_closure
  have hclW : closure W ⊆ closure W₀ := closure_minimal interior_subset isClosed_closure
  ext x
  rw [mem_inter_iff, isOpen_interior.frontier_eq]
  refine ⟨fun ⟨hxf, hxΩ⟩ => ⟨?_, hxΩ⟩, fun ⟨hxE, hxΩ⟩ => ⟨⟨?_, fun hxW => ?_⟩, hxΩ⟩⟩
  · by_contra hxE
    obtain ⟨ε, hε, -, h | h⟩ := exists_ball_subset_or_disjoint hs hfin hxΩ hxE
    · exact hxf.2 (hW₀W (h (mem_ball_self hε)))
    · exact disjoint_left.1 h (mem_ball_self hε) (hclW hxf.1)
  · refine by_contra fun hcl => (mem_essentialBoundary.1 hxE).2 ?_
    refine subset_essentialExterior_of_measure_inter_eq_zero
      (isClosed_closure.isOpen_compl.inter Ω.isOpen)
      (measure_mono_null ?_ (ae_eq_set.1 (essentialInterior_ae_eq hs)).2) ⟨hcl, hxΩ⟩
    rintro y ⟨hys, hycl, hyΩ⟩
    exact ⟨hys, fun hyI => hycl (subset_closure (hW₀W ⟨hyI, hyΩ⟩))⟩
  · refine (mem_essentialBoundary.1 hxE).1 (subset_essentialInterior_of_measure_sdiff_eq_zero
      (isOpen_interior.inter Ω.isOpen) (measure_mono_null ?_ (measure_union_null
        (ae_eq_set.1 (essentialInterior_ae_eq hs)).1 (measure_essentialBoundary hs))) ⟨hxW, hxΩ⟩)
    rintro y ⟨hyWΩ, hys⟩
    rcases interior_closure_inter_subset hs hfin hyWΩ with hy | hy
    · exact Or.inl ⟨hy.1, hys⟩
    · exact Or.inr hy

/-- *Sets of locally finite perimeter on the line are unions of intervals.* Let
$`s \subseteq \mathbb{R}` be null-measurable with locally finite perimeter in the open set
{lean}`Ω`. Then there is an open set $`W \subseteq \mathbb{R}` such that

* distinct connected components of $`W` (open intervals) have disjoint closures;
* the frontier of $`W` in {lean}`Ω`, the set of endpoints in {lean}`Ω` of these intervals, is the
  essential boundary $`\partial^e s \cap \Omega`;
* this set meets every compact subset of {lean}`Ω` in finitely many points;
* $`s \cap \Omega` agrees almost everywhere with $`W \cap \Omega`. -/
theorem exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    ∃ W : Set ℝ, IsOpen W ∧
      (∀ x y, connectedComponentIn W x ≠ connectedComponentIn W y →
        Disjoint (closure (connectedComponentIn W x)) (closure (connectedComponentIn W y))) ∧
      frontier W ∩ Ω = essentialBoundary volume s ∩ Ω ∧
      (∀ K, IsCompact K → K ⊆ Ω → (frontier W ∩ K).Finite) ∧
      (s ∩ Ω : Set ℝ) =ᵐ[volume] (W ∩ Ω : Set ℝ) := by
  have hfr := frontier_interior_closure_essentialInterior_inter_of_locallyFinite_perimeter hs hfin
  refine ⟨_, isOpen_interior, fun x y hxy =>
    disjoint_closure_connectedComponentIn interior_closure_idem hxy, hfr, fun K hK hKΩ => ?_, ?_⟩
  · refine (finite_essentialBoundary_inter_of_locallyFinite_perimeter hs hfin hK hKΩ).subset
      fun x hx => ?_
    have : x ∈ frontier (interior (closure (essentialInterior volume s ∩ Ω))) ∩ Ω :=
      ⟨hx.1, hKΩ hx.2⟩
    rw [hfr] at this
    exact ⟨this.1, hx.2⟩
  · refine ((essentialInterior_ae_eq hs).symm.inter (EventuallyEqSet.rfl (s := (Ω : Set ℝ)))).trans
      (ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) measure_empty, measure_mono_null
        (fun y hy => (interior_closure_inter_subset hs hfin hy.1).resolve_left hy.2)
        (measure_essentialBoundary hs)⟩)
    exact absurd ⟨(isOpen_essentialInterior_inter_of_locallyFinite_perimeter hs
      hfin).subset_interior_closure hy.1, hy.1.2⟩ hy.2

end TauCeti.Real
