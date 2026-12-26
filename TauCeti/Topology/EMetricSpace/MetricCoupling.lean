/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Topology.MetricSpace.HausdorffDistance

import TauCeti.Data.ENNReal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric couplings of two extended pseudometric spaces

Two extended pseudometric spaces $`X` and $`Y` can be compared only after placing them in a common
space. The most economical common space is their disjoint union $`X \oplus Y`, equipped with an
extended pseudometric that restricts to the given distances on $`X` and on $`Y`. Such a pseudometric
is determined by its _cross distances_ $`f(x, y)` between a point of $`X` and a point of $`Y`, and
{forward}`TauCeti.IsMetricCoupling` of $`f` says that these cross distances, together with the
distances of $`X` and $`Y`, satisfy the triangle inequality on $`X \oplus Y`
({forward}`TauCeti.isMetricCoupling_iff_exists_pseudoEMetricSpace`). Sturm calls such a pseudometric
on the disjoint union a _coupling_ of the two metrics, by analogy with couplings of two measures;
here its cross distances $`f` are called a _metric coupling_ of $`X` and $`Y`.

Metric couplings are the metric half of Sturm's transportation distance between metric-measure
spaces,
{name (scope := "TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance.Basic")}`TauCeti.sturmEDist`,
which minimises a transport cost over a metric coupling and a coupling of the two measures, and of
the Gromov–Prokhorov distance
{name (scope := "TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov")}`TauCeti.gromovProkhorovEDist`,
which minimises a Lévy–Prokhorov distance over metric couplings. These distances use the following
facts proved here.

* In any metric coupling, the discrepancy between two within-space distances is bounded by the
  sum of the two cross distances.

* Every pair of isometric embeddings into a common space induces a metric coupling
  ({forward}`TauCeti.IsMetricCoupling.of_isometry`); in particular the distance of $`X` is a metric
  coupling of $`X` with itself, and two spaces can always be glued at a point
  ({forward}`TauCeti.isMetricCoupling_edist_add_edist`).
* Metric couplings of $`X` with $`Y` and of $`Y` with $`Z` glue to a metric coupling of $`X` with
  $`Z`, whose cross distance is the length of the shortest path through $`Y`
  ({forward}`TauCeti.IsMetricCoupling.comp`). This is the metric gluing behind the triangle
  inequality.
* The cross distances are $`1`-Lipschitz in each variable, hence jointly continuous
  ({forward}`TauCeti.IsMetricCoupling.continuous`), so they are measurable whenever the open sets of
  $`X \times Y` are.
* The glued pseudometric itself, {forward}`TauCeti.IsMetricCoupling.pseudoEMetricSpace`, places
  measures on $`X` and on $`Y` in one space, where they can be compared by the Lévy–Prokhorov
  distance. The points of $`Y` at cross distance less than $`a` from a set of $`X` form an open set
  ({forward}`TauCeti.IsMetricCoupling.isOpen_setOf_exists_lt`).

The cross distances take values in $`[0, \infty]`. On ordinary pseudometric spaces this is no extra
generality where it matters: a metric coupling with one finite cross distance has only finite ones
({forward}`TauCeti.IsMetricCoupling.ne_top_iff`), so a metric coupling is either a finite
pseudometric coupling or identically $`\infty`.

## Main definitions

* {forward}`TauCeti.IsMetricCoupling` of $`f`: the cross distances
  $`f : X \to Y \to \mathbb{R}\ge0\infty` extend the distances of $`X` and $`Y` to an extended
  pseudometric on $`X \oplus Y`.
* {forward}`TauCeti.IsMetricCoupling.pseudoEMetricSpace` applied to $`hf`: that extended
  pseudometric on $`X \oplus Y`.

## Main statements

* {forward}`TauCeti.IsMetricCoupling.edist_edist_le_add`: the two cross distances bound the change
  in within-space distance.

* {forward}`TauCeti.isMetricCoupling_iff_exists_pseudoEMetricSpace`: the characterization by
  extended pseudometrics on the disjoint union.
* {forward}`TauCeti.IsMetricCoupling.swap`, {forward}`TauCeti.IsMetricCoupling.of_isometry`,
  {forward}`TauCeti.isMetricCoupling_edist`, {forward}`TauCeti.isMetricCoupling_const`,
  {forward}`TauCeti.isMetricCoupling_top` and {forward}`TauCeti.isMetricCoupling_edist_add_edist`:
  the basic constructions.
* {forward}`TauCeti.IsMetricCoupling.comp`: gluing two metric couplings along a common space.
* {forward}`TauCeti.IsMetricCoupling.edist_sum_ne_top`,
  {forward}`TauCeti.IsMetricCoupling.isometry_inl`, {forward}`TauCeti.IsMetricCoupling.isometry_inr`
  and {forward}`TauCeti.IsMetricCoupling.compactSpace`: finiteness, the two inclusion isometries and
  compactness for the glued pseudometric.
* {forward}`TauCeti.IsMetricCoupling.continuous`: joint continuity of the cross distances.
* {forward}`TauCeti.IsMetricCoupling.isOpen_setOf_exists_lt`: cross thickenings are open.
* {forward}`TauCeti.IsMetricCoupling.hausdorffEDist_range_inl_inr` and
  {forward}`TauCeti.IsMetricCoupling.hausdorffEDist_comp_le`: the Hausdorff edistance between the
  two carriers, and its subadditivity under composition.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.2, p. 7, for
  {forward}`TauCeti.IsMetricCoupling.hausdorffEDist_comp_le`.
* K.-T. Sturm, _On the geometry of metric measure spaces. I_, Acta Math. 196 (2006), 65--131, §3.1,
  where a pseudometric on $`X \sqcup Y` restricting to the two given metrics is called a coupling of
  them.
* D. Burago, Yu. Burago and S. Ivanov, _A Course in Metric Geometry_, GSM 33, AMS 2001, §7.3,
  where the same metrics on disjoint unions realize the Gromov–Hausdorff distance.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- A *metric coupling* of {lean}`X` and {lean}`Y`: the cross distances $`f(x, y)` extend the
distances of {lean}`X` and {lean}`Y` to an extended pseudometric on the disjoint union $`X \oplus Y`
({forward}`TauCeti.isMetricCoupling_iff_exists_pseudoEMetricSpace`). The four fields are the
triangle inequalities of the triangles with vertices in both spaces; the remaining ones hold in
{lean}`X` and in {lean}`Y`. -/
structure IsMetricCoupling (f : X → Y → ℝ≥0∞) : Prop where
  /-- Moving the point of {lean}`X` changes a cross distance by at most the distance moved. -/
  le_edist_add_left (x x' : X) (y : Y) : f x y ≤ edist x x' + f x' y
  /-- Moving the point of {lean}`Y` changes a cross distance by at most the distance moved. -/
  le_add_edist_right (x : X) (y y' : Y) : f x y ≤ f x y' + edist y' y
  /-- Two points of {lean}`X` are no farther apart than their cross distances to a point of
  {lean}`Y`. -/
  edist_left_le (x x' : X) (y : Y) : edist x x' ≤ f x y + f x' y
  /-- Two points of {lean}`Y` are no farther apart than their cross distances to a point of
  {lean}`X`. -/
  edist_right_le (x : X) (y y' : Y) : edist y y' ≤ f x y + f x y'

namespace IsMetricCoupling

variable {f : X → Y → ℝ≥0∞}

/-- The extended pseudometric on $`X \oplus Y` glued from a metric coupling {lean}`f`: it restricts
to the distances of {lean}`X` and of {lean}`Y`, and its cross distances are given by {lean}`f`. It
is not an instance, since it depends on the coupling. -/
@[instance_reducible]
noncomputable def pseudoEMetricSpace (hf : IsMetricCoupling f) : PseudoEMetricSpace (X ⊕ Y) where
  edist := Sum.elim (fun x ↦ Sum.elim (edist x) (f x)) fun y ↦ Sum.elim (fun x ↦ f x y) (edist y)
  edist_self := by rintro (x | y) <;> simp
  edist_comm := by rintro (x | y) (x' | y') <;> simp [edist_comm]
  edist_triangle := by
    rintro (x | y) (x' | y') (x'' | y'') <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact edist_triangle x x' x''
    · exact hf.le_edist_add_left x x' y''
    · exact hf.edist_left_le x x'' y'
    · exact hf.le_add_edist_right x y'' y'
    · rw [add_comm, edist_comm]
      exact hf.le_edist_add_left x'' x' y
    · exact hf.edist_right_le x' y y''
    · rw [add_comm, edist_comm]
      exact hf.le_add_edist_right x'' y y'
    · exact edist_triangle y y' y''

@[simp]
theorem pseudoEMetricSpace_edist_inl_inl (hf : IsMetricCoupling f) (x x' : X) :
    hf.pseudoEMetricSpace.edist (.inl x) (.inl x') = edist x x' := (rfl)

@[simp]
theorem pseudoEMetricSpace_edist_inr_inr (hf : IsMetricCoupling f) (y y' : Y) :
    hf.pseudoEMetricSpace.edist (.inr y) (.inr y') = edist y y' := (rfl)

@[simp]
theorem pseudoEMetricSpace_edist_inl_inr (hf : IsMetricCoupling f) (x : X) (y : Y) :
    hf.pseudoEMetricSpace.edist (.inl x) (.inr y) = f x y := (rfl)

@[simp]
theorem pseudoEMetricSpace_edist_inr_inl (hf : IsMetricCoupling f) (y : Y) (x : X) :
    hf.pseudoEMetricSpace.edist (.inr y) (.inl x) = f x y := (rfl)

/-- Finiteness of the cross distances makes every distance in the glued pseudometric finite. -/
theorem edist_sum_ne_top {X' Y' : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {f : X' → Y' → ℝ≥0∞} (hf : IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ∞) :
    letI := hf.pseudoEMetricSpace
    ∀ z z' : X' ⊕ Y', edist z z' ≠ ∞ := by
  let _ := hf.pseudoEMetricSpace
  rintro (x | y) (x' | y')
  · simpa only [hf.pseudoEMetricSpace_edist_inl_inl] using _root_.edist_ne_top x x'
  · simpa only [hf.pseudoEMetricSpace_edist_inl_inr] using hfin x y'
  · simpa only [hf.pseudoEMetricSpace_edist_inr_inl] using hfin x' y
  · simpa only [hf.pseudoEMetricSpace_edist_inr_inr] using _root_.edist_ne_top y y'

/-- The left inclusion is an isometry for the glued extended pseudometric. -/
theorem isometry_inl {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    Isometry (Sum.inl : X → X ⊕ Y) := by
  let _ := hf.pseudoEMetricSpace
  exact fun x x' ↦ hf.pseudoEMetricSpace_edist_inl_inl x x'

/-- The right inclusion is an isometry for the glued extended pseudometric. -/
theorem isometry_inr {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    Isometry (Sum.inr : Y → X ⊕ Y) := by
  let _ := hf.pseudoEMetricSpace
  exact fun y y' ↦ hf.pseudoEMetricSpace_edist_inr_inr y y'

/-- The disjoint sum of compact spaces, with the topology glued by a metric coupling, is compact. -/
theorem compactSpace [CompactSpace X] [CompactSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    letI : TopologicalSpace (X ⊕ Y) :=
      hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
    CompactSpace (X ⊕ Y) := by
  let _ := hf.pseudoEMetricSpace
  let _ : TopologicalSpace (X ⊕ Y) :=
    hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  exact ⟨by
    rw [← Set.range_inl_union_range_inr]
    exact (isCompact_range hf.isometry_inl.continuous).union
      (isCompact_range hf.isometry_inr.continuous)⟩

end IsMetricCoupling

/-- *Metric couplings are pseudometrics on the disjoint union.* A function
$`f : X \to Y \to \mathbb{R}\ge0\infty` is a metric coupling exactly when there is an extended
pseudometric on $`X \oplus Y` restricting to the distances of {lean}`X` and {lean}`Y` and with cross
distances {lean}`f`. -/
theorem isMetricCoupling_iff_exists_pseudoEMetricSpace {f : X → Y → ℝ≥0∞} :
    IsMetricCoupling f ↔ ∃ d : PseudoEMetricSpace (X ⊕ Y),
      (∀ x x' : X, d.edist (.inl x) (.inl x') = edist x x') ∧
      (∀ y y' : Y, d.edist (.inr y) (.inr y') = edist y y') ∧
      ∀ x y, d.edist (.inl x) (.inr y) = f x y := by
  constructor
  · intro hf
    exact ⟨hf.pseudoEMetricSpace, hf.pseudoEMetricSpace_edist_inl_inl,
      hf.pseudoEMetricSpace_edist_inr_inr, hf.pseudoEMetricSpace_edist_inl_inr⟩
  · rintro ⟨d, hX, hY, hXY⟩
    refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_, fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
    · rw [← hX, ← hXY, ← hXY]
      exact d.edist_triangle _ _ _
    · rw [← hY, ← hXY, ← hXY]
      exact d.edist_triangle _ _ _
    · rw [← hX, ← hXY, ← hXY, d.edist_comm (.inl x') (.inr y)]
      exact d.edist_triangle _ _ _
    · rw [← hY, ← hXY, ← hXY, d.edist_comm (.inl x) (.inr y)]
      exact d.edist_triangle _ _ _

/-- Two isometric embeddings into a common space induce the metric coupling of their cross
distances. -/
theorem IsMetricCoupling.of_isometry {T : X → Z} {S : Y → Z} (hT : Isometry T) (hS : Isometry S) :
    IsMetricCoupling fun x y ↦ edist (T x) (S y) where
  le_edist_add_left x x' y := hT x x' ▸ edist_triangle (T x) (T x') (S y)
  le_add_edist_right x y y' := hS y' y ▸ edist_triangle (T x) (S y') (S y)
  edist_left_le x x' y := hT x x' ▸ edist_comm (T x') (S y) ▸ edist_triangle (T x) (S y) (T x')
  edist_right_le x y y' := hS y y' ▸ edist_comm (T x) (S y) ▸ edist_triangle (S y) (T x) (S y')

/-- The distance of {lean}`X` is a metric coupling of {lean}`X` with itself. -/
theorem isMetricCoupling_edist : IsMetricCoupling fun x x' : X ↦ edist x x' :=
  IsMetricCoupling.of_isometry isometry_id isometry_id

/-- A constant cross distance {lean}`c` is a metric coupling as soon as both diameters are at most
$`2 \cdot c`: every point of {lean}`X` is placed at distance {lean}`c` from every point of
{lean}`Y`. -/
theorem isMetricCoupling_const {c : ℝ≥0∞} (hX : Metric.ediam (Set.univ : Set X) ≤ 2 * c)
    (hY : Metric.ediam (Set.univ : Set Y) ≤ 2 * c) :
    IsMetricCoupling fun (_ : X) (_ : Y) ↦ c where
  le_edist_add_left _ _ _ := le_add_self
  le_add_edist_right _ _ _ := le_self_add
  edist_left_le x x' _ := (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ x')).trans
    (hX.trans_eq (two_mul c))
  edist_right_le _ y y' := (Metric.edist_le_ediam_of_mem (Set.mem_univ y) (Set.mem_univ y')).trans
    (hY.trans_eq (two_mul c))

/-- The constant cross distance $`\infty` is a metric coupling: it places {lean}`X` and {lean}`Y`
infinitely far apart. -/
theorem isMetricCoupling_top : IsMetricCoupling fun (_ : X) (_ : Y) ↦ (∞ : ℝ≥0∞) :=
  isMetricCoupling_const (by simp) (by simp)

/-- *Gluing at a point.* Identifying $`x_0 \in X` with $`y_0 \in Y` gives the metric coupling whose
cross distance is the length $`\operatorname{edist}(x_0, x) + \operatorname{edist}(y_0, y)` of the
path through the glued point. -/
theorem isMetricCoupling_edist_add_edist (x₀ : X) (y₀ : Y) :
    IsMetricCoupling fun x y ↦ edist x₀ x + edist y₀ y where
  le_edist_add_left x x' y := by
    rw [← add_assoc]
    gcongr
    rw [add_comm, edist_comm x x']
    exact edist_triangle x₀ x' x
  le_add_edist_right x y y' := by
    rw [add_assoc]
    gcongr
    exact edist_triangle y₀ y' y
  edist_left_le x x' y :=
    calc edist x x' ≤ edist x₀ x + edist x₀ x' := edist_comm x x₀ ▸ edist_triangle x x₀ x'
      _ ≤ edist x₀ x + edist y₀ y + (edist x₀ x' + edist y₀ y) := by
        gcongr <;> exact le_self_add
  edist_right_le x y y' :=
    calc edist y y' ≤ edist y₀ y + edist y₀ y' := edist_comm y y₀ ▸ edist_triangle y y₀ y'
      _ ≤ edist x₀ x + edist y₀ y + (edist x₀ x + edist y₀ y') := by
        gcongr <;> exact le_add_self

namespace IsMetricCoupling

variable {f : X → Y → ℝ≥0∞} {g : Y → Z → ℝ≥0∞}

/-- Exchanging the roles of the two spaces. -/
theorem swap (hf : IsMetricCoupling f) : IsMetricCoupling fun y x ↦ f x y where
  le_edist_add_left y y' x := by
    rw [edist_comm, add_comm]
    exact hf.le_add_edist_right x y y'
  le_add_edist_right y x x' := by
    rw [edist_comm, add_comm]
    exact hf.le_edist_add_left x x' y
  edist_left_le y y' x := hf.edist_right_le x y y'
  edist_right_le y x x' := hf.edist_left_le x x' y

/-- Moving both points changes a cross distance by at most the two distances moved. -/
theorem le_edist_add_add_edist (hf : IsMetricCoupling f) (x x' : X) (y y' : Y) :
    f x y ≤ edist x x' + f x' y' + edist y' y :=
  calc f x y ≤ edist x x' + f x' y := hf.le_edist_add_left x x' y
    _ ≤ edist x x' + (f x' y' + edist y' y) := by gcongr; exact hf.le_add_edist_right x' y y'
    _ = edist x x' + f x' y' + edist y' y := (add_assoc _ _ _).symm

/-- Changing both endpoints of a distance changes it by at most their two cross distances. -/
theorem edist_edist_le_add (hf : IsMetricCoupling f)
    (x x' : X) (y y' : Y) : edist (edist x x') (edist y y') ≤ f x y + f x' y' := by
  rw [ENNReal.edist_le_iff_le_add_right]
  constructor
  · have h := (hf.edist_left_le x x' y).trans
      (add_le_add_right (hf.le_add_edist_right x' y y') _)
    simpa [edist_comm y' y, add_comm, add_left_comm, add_assoc] using h
  · have h := (hf.edist_right_le x y y').trans
      (add_le_add_right (hf.le_edist_add_left x x' y') _)
    simpa [add_comm, add_left_comm, add_assoc] using h

/-- Whether a cross distance of a metric coupling is finite depends only on the finite-distance
components of the two points: if {lean}`x` is at finite distance from {lean}`x₀` and {lean}`y` from
{lean}`y₀`, then {lean}`f x y` is finite exactly when {lean}`f x₀ y₀` is. In particular, on ordinary
pseudometric spaces a metric coupling is either finite everywhere or identically $`\infty`. -/
theorem ne_top_iff (hf : IsMetricCoupling f) {x₀ x : X} {y₀ y : Y} (hx : edist x₀ x ≠ ∞)
    (hy : edist y₀ y ≠ ∞) : f x y ≠ ∞ ↔ f x₀ y₀ ≠ ∞ := by
  refine ⟨fun h ↦ ne_top_of_le_ne_top ?_ (hf.le_edist_add_add_edist x₀ x y₀ y),
    fun h ↦ ne_top_of_le_ne_top ?_ (hf.le_edist_add_add_edist x x₀ y y₀)⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hx, h⟩, by rwa [edist_comm]⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by rwa [edist_comm], h⟩, hy⟩

/-- The cross distances of a metric coupling are jointly continuous: by
{name}`TauCeti.IsMetricCoupling.le_edist_add_add_edist` they are $`2`-Lipschitz for the product
distance, which is the maximum of the two distances. -/
theorem continuous (hf : IsMetricCoupling f) : Continuous fun z : X × Y ↦ f z.1 z.2 := by
  refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun z z' ↦ ?_
  have h₁ : edist z.1 z'.1 ≤ edist z z' := by
    rw [Prod.edist_eq]
    exact le_max_left _ _
  have h₂ : edist z'.2 z.2 ≤ edist z z' := by
    rw [edist_comm, Prod.edist_eq]
    exact le_max_right _ _
  calc f z.1 z.2 ≤ edist z.1 z'.1 + f z'.1 z'.2 + edist z'.2 z.2 :=
        hf.le_edist_add_add_edist _ _ _ _
    _ ≤ edist z z' + f z'.1 z'.2 + edist z z' := by gcongr
    _ = f z'.1 z'.2 + 2 * edist z z' := by ring

/-- The points of {lean}`Y` at cross distance less than {lean}`a` from some point of a set
$`A \subseteq X` form an open set: it is the trace on {lean}`Y` of the open {lean}`a`-thickening of
{lean}`A` in the glued space. -/
theorem isOpen_setOf_exists_lt (hf : IsMetricCoupling f) (A : Set X) (a : ℝ≥0∞) :
    IsOpen {y | ∃ x ∈ A, f x y < a} := by
  have : {y | ∃ x ∈ A, f x y < a} = ⋃ x ∈ A, {y | f x y < a} := by ext; simp
  rw [this]
  exact isOpen_biUnion fun x _ ↦
    isOpen_lt (hf.continuous.comp (Continuous.prodMk_right x)) continuous_const

/-- *Gluing metric couplings.* Metric couplings of {lean}`X` with {lean}`Y` and of {lean}`Y` with
{lean}`Z` glue along {lean}`Y` to a metric coupling of {lean}`X` with {lean}`Z`, whose cross
distance from $`x` to $`z` is the length of the shortest path through a point of {lean}`Y`. -/
theorem comp (hf : IsMetricCoupling f) (hg : IsMetricCoupling g) :
    IsMetricCoupling fun x z ↦ ⨅ y, f x y + g y z where
  le_edist_add_left x x' z := by
    rw [ENNReal.add_iInf]
    refine iInf_mono fun y ↦ ?_
    rw [← add_assoc]
    gcongr
    exact hf.le_edist_add_left x x' y
  le_add_edist_right x z z' := by
    rw [ENNReal.iInf_add]
    refine iInf_mono fun y ↦ ?_
    rw [add_assoc]
    gcongr
    exact hg.le_add_edist_right y z z'
  edist_left_le x x' z := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun y ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun y' ↦ ?_
    calc edist x x' ≤ f x y + f x' y := hf.edist_left_le x x' y
      _ ≤ f x y + (f x' y' + edist y' y) := by gcongr; exact hf.le_add_edist_right x' y y'
      _ ≤ f x y + (f x' y' + (g y' z + g y z)) := by gcongr; exact hg.edist_left_le y' y z
      _ = f x y + g y z + (f x' y' + g y' z) := by ring
  edist_right_le x z z' := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun y ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun y' ↦ ?_
    calc edist z z' ≤ g y z + g y z' := hg.edist_right_le y z z'
      _ ≤ g y z + (edist y y' + g y' z') := by gcongr; exact hg.le_edist_add_left y y' z'
      _ ≤ g y z + ((f x y + f x y') + g y' z') := by gcongr; exact hf.edist_right_le x y y'
      _ = f x y + g y z + (f x y' + g y' z') := by ring

open Metric Set in
/-- *The Hausdorff term of a metric coupling.* In $`X \oplus Y` glued by {lean}`f`, the Hausdorff
edistance between the two carriers is {lean}`max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y)`. -/
theorem hausdorffEDist_range_inl_inr (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) =
      max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) := by
  let := hf.pseudoEMetricSpace
  rw [hausdorffEDist_range_eq_max]
  simp only [hf.pseudoEMetricSpace_edist_inl_inr]

open Metric Set in
/-- The Hausdorff edistance between the carriers for a composite coupling is at most the sum of
those for the two couplings. This is the Hausdorff part of the proof of
Abraham–Delmas–Hoscheit, Lemma 4.2 (arXiv:1202.5464v1, p. 7), through
{name}`ENNReal.max_iSup_iInf_comp_le`. -/
theorem hausdorffEDist_comp_le (hf : IsMetricCoupling f) (hg : IsMetricCoupling g) :
    letI := (hf.comp hg).pseudoEMetricSpace
    hausdorffEDist (range (Sum.inl : X → X ⊕ Z)) (range Sum.inr) ≤
      (letI := hf.pseudoEMetricSpace
       hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr)) +
      (letI := hg.pseudoEMetricSpace
       hausdorffEDist (range (Sum.inl : Y → Y ⊕ Z)) (range Sum.inr)) := by
  let := (hf.comp hg).pseudoEMetricSpace
  simp only [hausdorffEDist_range_inl_inr]
  exact ENNReal.max_iSup_iInf_comp_le

end IsMetricCoupling

end TauCeti
