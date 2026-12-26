/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.Circle.Arc
import scripts.DocRoles

set_option doc.verso true

/-!
# Two points cut a Jordan curve into two arcs

Removing one point from a Jordan curve leaves a path-connected set; removing two leaves exactly two
pieces. This file proves both, first for the model curve {name}`Circle` and then for an arbitrary
Jordan curve by transport along the homeomorphism that {name}`TauCeti.IsJordanCurve` provides.

## The argument on the circle

Both circle statements come straight out of Mathlib's arc API. For one point,
{name}`Circle.isPathConnected_compl_singleton` is exactly the statement, and is used directly. For
two distinct points $`z` and $`w`, Mathlib parametrizes the two arcs they determine by the paths
{forward_lean}`Circle.path z w` and {forward_lean}`Circle.path w z`, and records that the two ranges
meet exactly in $`\{z, w\}` ({name}`Circle.range_path_inter_range_path`) and that each open arc is
the complement of the opposite closed one ({name}`Circle.compl_range_path`). So the two open arcs
are complements of compact sets, hence _open_, and they are path connected as continuous images of
the interval {lean}`Set.Ioo 0 1`; openness is what makes the pair a genuine separation rather than
merely a partition.

## Use in the Carathéodory boundary correspondence

In Carathéodory's boundary correspondence, the injectivity half of the hard direction argues by
contradiction: if the continuous extension of a Riemann map identified two distinct points of the
bounding circle, those two points would cut the circle into two arcs, and the geometry of the image
would force the extension to be constant on one of them — which
{name (scope := "TauCeti.Analysis.Complex.Conformal.ArcConstancy")}`TauCeti.not_eqOn_const_inter_sphere_of_injOn`
in {module -checked}`TauCeti.Analysis.Complex.Conformal.ArcConstancy` rules out. The cutting step,
"two identified boundary points cut the curve into two arcs", is a statement about the curve, not
about the map. Mathlib cuts the _circle_; what this file adds is the same cutting for an arbitrary
Jordan curve, which is the generality the argument needs, since it applies the cutting to
$`\operatorname{frontier}(\Omega)` — a Jordan curve, not a circle — on the image side.

## Generality

The Jordan-curve statements are for a subset of an arbitrary topological space, as in
{module}`TauCeti.Topology.JordanCurve.Basic`; no separation axiom is needed, because the curve
carries the subspace topology of a space homeomorphic to the circle and every hypothesis is checked
there. The corollaries for a circle {forward_lean}`Metric.sphere (c : ℂ) r` of $`\mathbb{C}` are the
case the conformal layers consume.

## Main results

* {forward}`TauCeti.IsJordanCurve.isPathConnected_sdiff_singleton` — a Jordan curve minus a point is
  path connected; for a point of the curve it is an _open_ arc — homeomorphic to a punctured circle,
  not to a closed interval — and in particular one point never separates the curve.
* {forward}`TauCeti.exists_isOpen_isPathConnected_union_eq_compl_pair_circle` — two distinct points
  cut the circle into two disjoint nonempty open path-connected arcs.
* {forward}`TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair` — the same for an
  arbitrary Jordan curve, together with the statement that the two arcs are its connected
  components: every preconnected subset of the cut curve lies in one of them.
* {forward}`TauCeti.IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair` — a Jordan
  curve is the union of two closed arcs meeting exactly in two given points.
* {forward}`TauCeti.IsJordanCurve.not_isPreconnected_sdiff_pair` — consequently two points always
  separate a Jordan curve.
* {forward}`TauCeti.isPathConnected_sphere_sdiff_singleton`,
  {forward}`TauCeti.exists_isPathConnected_union_eq_sphere_sdiff_pair` and
  {forward}`TauCeti.not_isPreconnected_sphere_sdiff_pair` — the three statements for a circle of
  $`\mathbb{C}`, the form in which the bounding circle of a disc is cut.

## References

* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, Ch. 2.
* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
-/

public section

namespace TauCeti

open Metric Set Topology

variable {X : Type*} [TopologicalSpace X] {C : Set X} {p q : X} {r : ℝ}

/-! ## Cutting the circle -/

/-- *Two distinct points cut the circle into two arcs.* The complement of $`\{z, w\}` is the union
of two disjoint nonempty open path-connected sets, namely the two open arcs
{lean}`Circle.path z w '' Ioo 0 1` and {lean}`Circle.path w z '' Ioo 0 1` that Mathlib cuts the
circle into.

Openness is the substantive part: it says the two arcs are a _separation_ of
{lean}`({z, w} : Set Circle)ᶜ`, so that no connected subset of the cut circle can meet both, which
is how the pair is used. Each open arc is the complement of the opposite closed arc by
{name}`Circle.compl_range_path`, hence open because a range of a path is compact; and the two closed
arcs meet in $`\{z, w\}` by {name}`Circle.range_path_inter_range_path`, which is the union
statement. -/
theorem exists_isOpen_isPathConnected_union_eq_compl_pair_circle {z w : Circle} (hzw : z ≠ w) :
    ∃ A B : Set Circle, IsOpen A ∧ IsOpen B ∧ IsPathConnected A ∧ IsPathConnected B ∧
      Disjoint A B ∧ A ∪ B = ({z, w} : Set Circle)ᶜ :=
  ⟨_, _, Circle.isOpen_path_image_Ioo hzw, Circle.isOpen_path_image_Ioo hzw.symm,
    Circle.isPathConnected_path_image_Ioo z w, Circle.isPathConnected_path_image_Ioo w z,
    Circle.disjoint_path_image_Ioo hzw, Circle.path_image_Ioo_union hzw⟩

/-! ## Cutting a Jordan curve

The statements below are the circle statements carried across the parametrization
{name}`TauCeti.jordanParam` of $`e` of a Jordan curve by the circle, whose properties — continuity,
injectivity, range, and that it is inducing — are in
{module}`TauCeti.Topology.JordanCurve.Basic`. -/

/-- *A Jordan curve minus a point is path connected*, being homeomorphic to the circle minus a point
({name}`Circle.isPathConnected_compl_singleton`). So a Jordan curve is _not_ separated by any one of
its points; it takes two, by {forward}`TauCeti.IsJordanCurve.not_isPreconnected_sdiff_pair`. The
point need not lie on the curve: removing one that does not leaves the curve itself. -/
theorem IsJordanCurve.isPathConnected_sdiff_singleton (h : IsJordanCurve C) (p : X) :
    IsPathConnected (C \ {p}) := by
  by_cases hp : p ∈ C
  · obtain ⟨e⟩ := isJordanCurve_iff.mp h
    have himg : jordanParam e '' ({e ⟨p, hp⟩}ᶜ) = C \ {p} := by
      rw [compl_eq_univ_sdiff, image_sdiff (jordanParam_injective e), image_univ, image_singleton,
        range_jordanParam, jordanParam_apply_apply]
    exact himg ▸ (Circle.isPathConnected_compl_singleton _).image'
      (continuous_jordanParam e).continuousOn
  · rw [sdiff_singleton_eq_self hp]
    exact h.isPathConnected

/-- *Two distinct points cut a Jordan curve into two arcs.* For $`p \ne q` on a Jordan curve
{lean}`C` there are two disjoint path-connected sets $`A` and $`B` with
{forward_lean}`(A : Set X) ∪ B = C \ {p, q}`, and they are the connected components of the cut
curve: every preconnected subset of {lean}`C \ {p, q}` lies inside one of them.

The last clause is what makes the pair canonical, and is the form the Carathéodory boundary argument
uses: a connected set that avoids {lean}`p` and {lean}`q` cannot get from one arc to the other. It
comes from openness of the two arcs of the circle in
{name}`TauCeti.exists_isOpen_isPathConnected_union_eq_compl_pair_circle`, transported along the
parametrization, which is an inducing map, so preconnectedness may be tested upstairs. -/
theorem IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair (h : IsJordanCurve C) (hp : p ∈ C)
    (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ A B : Set X, IsPathConnected A ∧ IsPathConnected B ∧ Disjoint A B ∧ A ∪ B = C \ {p, q} ∧
      ∀ ⦃S : Set X⦄, S ⊆ C \ {p, q} → IsPreconnected S → S ⊆ A ∨ S ⊆ B := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  set g := jordanParam e with hg
  have hinj : Function.Injective g := jordanParam_injective e
  have hrange : range g = C := range_jordanParam e
  have hzw : e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun hh => hpq (congrArg Subtype.val (e.injective hh))
  obtain ⟨A₀, B₀, hA₀o, hB₀o, hA₀c, hB₀c, hdisj, hunion⟩ :=
    exists_isOpen_isPathConnected_union_eq_compl_pair_circle hzw
  have himg : g '' (A₀ ∪ B₀) = C \ {p, q} := by
    rw [hunion, compl_eq_univ_sdiff, image_sdiff hinj, image_univ, hrange]
    congr 1
    rw [image_insert_eq, image_singleton, hg, jordanParam_apply_apply, jordanParam_apply_apply]
  refine ⟨g '' A₀, g '' B₀, hA₀c.image' (continuous_jordanParam e).continuousOn,
    hB₀c.image' (continuous_jordanParam e).continuousOn,
    Set.disjoint_image_of_injective hinj hdisj, by rwa [← image_union], fun S hS hSc => ?_⟩
  have hSr : S ⊆ range g := hrange ▸ hS.trans sdiff_subset
  have hpre : IsPreconnected (g ⁻¹' S) := by
    rw [← (isInducing_jordanParam e).isPreconnected_image, image_preimage_eq_of_subset hSr]
    exact hSc
  have hsub : g ⁻¹' S ⊆ A₀ ∪ B₀ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : g x ∈ g '' (A₀ ∪ B₀) := himg ▸ hS hx
    exact hinj hxy ▸ hy
  rcases hpre.subset_or_subset hA₀o hB₀o hdisj hsub with hc | hc
  · exact Or.inl (by rw [← image_preimage_eq_of_subset hSr]; exact image_mono hc)
  · exact Or.inr (by rw [← image_preimage_eq_of_subset hSr]; exact image_mono hc)

/-- *Two points separate a Jordan curve.* Removing two distinct points from a Jordan curve leaves a
set that is not preconnected: it splits into the two arcs of
{name}`TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair`, each of which is nonempty,
and a preconnected set lying in one of them cannot contain the other. -/
theorem IsJordanCurve.not_isPreconnected_sdiff_pair (h : IsJordanCurve C) (hp : p ∈ C) (hq : q ∈ C)
    (hpq : p ≠ q) : ¬ IsPreconnected (C \ {p, q}) := by
  obtain ⟨A, B, hAc, hBc, hdisj, hunion, hdich⟩ :=
    h.exists_isPathConnected_union_eq_sdiff_pair hp hq hpq
  intro hcon
  obtain ⟨x, hx⟩ := hAc.nonempty
  obtain ⟨y, hy⟩ := hBc.nonempty
  rcases hdich subset_rfl hcon with hc | hc
  · exact Set.disjoint_left.mp hdisj (hc (hunion ▸ mem_union_right _ hy)) hy
  · exact Set.disjoint_left.mp hdisj hx (hc (hunion ▸ mem_union_left _ hx))

/-- *A Jordan curve is the union of two closed arcs meeting in two given points.* For $`p \ne q` on
a Jordan curve {lean}`C` there are compact connected sets $`A` and $`B` with $`A \cup B = C` and
{forward_lean}`(A : Set X) ∩ B = {p, q}`: the images of the closed arcs
{forward_lean}`Circle.path z w` and {forward_lean}`Circle.path w z` of the circle, where $`z` and
$`w` correspond to {lean}`p` and {lean}`q`. For $`p = q` take $`A = C` and $`B = \{p\}`. -/
theorem IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair (h : IsJordanCurve C)
    (hp : p ∈ C) (hq : q ∈ C) :
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ IsConnected A ∧ IsConnected B ∧
      A ∪ B = C ∧ A ∩ B = {p, q} := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨C, {p}, h.isCompact, isCompact_singleton, h.isConnected, isConnected_singleton,
      union_eq_self_of_subset_right (singleton_subset_iff.2 hp),
      by simpa using inter_eq_right.2 (singleton_subset_iff.2 hp)⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  have hzw : e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun hh => hpq (congrArg Subtype.val (e.injective hh))
  set z := e ⟨p, hp⟩
  set w := e ⟨q, hq⟩
  have hg := continuous_jordanParam e
  refine ⟨jordanParam e '' range (Circle.path z w), jordanParam e '' range (Circle.path w z),
    (isCompact_range (Circle.path z w).continuous).image hg,
    (isCompact_range (Circle.path w z).continuous).image hg,
    (isConnected_range (Circle.path z w).continuous).image _ hg.continuousOn,
    (isConnected_range (Circle.path w z).continuous).image _ hg.continuousOn, ?_, ?_⟩
  · rw [← image_union, Circle.range_path_union_range_path hzw, image_univ, range_jordanParam]
  · rw [← image_inter (jordanParam_injective e), Circle.range_path_inter_range_path hzw,
      image_pair, jordanParam_apply_apply, jordanParam_apply_apply]

/-! ## The circles of $`\mathbb{C}` -/

/-- Two distinct points on a sphere force the radius to be positive: a sphere of nonpositive radius
has at most one point, by {name}`Metric.subsingleton_sphere`. -/
private lemma radius_pos_of_mem_sphere_of_ne {γ : Type*} [MetricSpace γ] {x y c : γ}
    (hx : x ∈ sphere c r) (hy : y ∈ sphere c r) (hxy : x ≠ y) : 0 < r :=
  not_le.mp fun hr => hxy (subsingleton_sphere c hr hx hy)

/-- *A circle of $`\mathbb{C}` minus a point is path connected*, being a Jordan curve
({name}`TauCeti.isJordanCurve_sphere`). This is the boundary circle of a disc with one boundary
point removed, the set the Carathéodory boundary argument works on; the removed point need not lie
on the circle. -/
theorem isPathConnected_sphere_sdiff_singleton (c : ℂ) (hr : 0 < r) (z : ℂ) :
    IsPathConnected (sphere c r \ {z}) :=
  (isJordanCurve_sphere c hr).isPathConnected_sdiff_singleton z

/-- *Two points cut a circle of $`\mathbb{C}` into two arcs.* This is
{name}`TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair` for the bounding circle of
a disc, which is the curve the Carathéodory boundary argument cuts: a connected set of boundary
points avoiding {lean}`z` and {lean}`w` lies in one of the two arcs they determine.

No positivity hypothesis on {lean}`r` is needed: two distinct points of {lean}`Metric.sphere c r`
already force $`0 < r`. -/
theorem exists_isPathConnected_union_eq_sphere_sdiff_pair (c : ℂ) {z w : ℂ}
    (hz : z ∈ sphere c r) (hw : w ∈ sphere c r) (hzw : z ≠ w) :
    ∃ A B : Set ℂ, IsPathConnected A ∧ IsPathConnected B ∧ Disjoint A B ∧
      A ∪ B = sphere c r \ {z, w} ∧
      ∀ ⦃S : Set ℂ⦄, S ⊆ sphere c r \ {z, w} → IsPreconnected S → S ⊆ A ∨ S ⊆ B :=
  have hr : 0 < r := radius_pos_of_mem_sphere_of_ne hz hw hzw
  (isJordanCurve_sphere c hr).exists_isPathConnected_union_eq_sdiff_pair hz hw hzw

/-- *Two points separate a circle of $`\mathbb{C}`*: removing two distinct points of
{lean}`Metric.sphere c r` leaves a set that is not preconnected. As above, $`0 < r` follows from the
two points being distinct. -/
theorem not_isPreconnected_sphere_sdiff_pair (c : ℂ) {z w : ℂ} (hz : z ∈ sphere c r)
    (hw : w ∈ sphere c r) (hzw : z ≠ w) : ¬ IsPreconnected (sphere c r \ {z, w}) :=
  have hr : 0 < r := radius_pos_of_mem_sphere_of_ne hz hw hzw
  (isJordanCurve_sphere c hr).not_isPreconnected_sdiff_pair hz hw hzw

end TauCeti
