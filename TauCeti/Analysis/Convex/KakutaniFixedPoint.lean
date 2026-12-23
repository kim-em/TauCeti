/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.Semicontinuity.ClosedGraph
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Kakutani's fixed-point theorem

A correspondence $`\varphi : E \to \operatorname{Set}(E)` on a set $`K` has the graph over $`K`
$`\{p \in E \times E \mid p_1 \in K \land p_2 \in \varphi(p_1)\}`. *Kakutani's fixed-point theorem*
({forward}`TauCeti.kakutani_fixedPoint`): if $`K` is a nonempty compact convex subset of a real
normed space and $`\varphi` assigns to each point of $`K` a nonempty convex subset of $`K`, with
closed graph over $`K`, then $`x \in \varphi x` for some $`x \in K`. Kakutani stated it for compact
convex subsets of $`\mathbb{R}^n`; the proof below needs no finite dimension, because its
fixed-point input is Schauder's theorem for compact convex sets
({name}`TauCeti.schauderFixedPoint_compactConvex`), itself derived from Brouwer's.

The proof is by approximate selections. For $`\varepsilon > 0`, a partition of unity on $`K` glues
local constant choices into a continuous map $`g` of $`K` into $`K` such that $`g(x)` is a convex
combination of points of values $`\varphi x'` at points $`x' \in K` within $`\varepsilon` of $`x`
({name}`exists_continuous_forall_mem_convex_of_local_const`). A fixed point of $`g` is then an
approximate fixed point of $`\varphi` ({forward}`TauCeti.exists_mem_convexHull_biUnion_ball_inter`).
Along $`\varepsilon = 1 / (n + 1)` the approximate fixed points have a limit point $`z \in K`. A
closed graph into the compact set $`K` makes $`\varphi` upper hemicontinuous at $`z`
({name}`TauCeti.upperHemicontinuousAt_of_isClosed_graph`), so for $`x'` near $`z` the value
$`\varphi x'` lies in the convex open $`\delta`-thickening of $`\varphi z`. The approximate fixed
points near $`z` lie in convex hulls of such values, hence in that thickening, and so $`z` lies in
the closure of $`\varphi z`, which is $`\varphi z` since the graph is closed.

Each hypothesis is needed. On $`[0, 1]`, $`\varphi(x) = \{1\}` for $`x < 1 / 2`,
$`\varphi(1 / 2) = \{0, 1\}`, $`\varphi(x) = \{0\}` for $`x > 1 / 2` has a closed graph and no fixed
point, so convex values are needed; replacing $`\varphi (1 / 2)` by $`\{1\}` gives convex values and
no fixed point, so the closed graph is needed. On the unit circle of $`\mathbb{R}^2`,
$`x \mapsto \{-x\}` shows that convexity of $`K` is needed.

## Main results

* {forward}`TauCeti.exists_mem_convexHull_biUnion_ball_inter`: approximate fixed points of a
  correspondence with nonempty values in a compact convex set.
* {forward}`TauCeti.kakutani_fixedPoint`: Kakutani's fixed-point theorem.
* {forward}`IsCompact.exists_mem_apply_self_eq`: let $`K` be a nonempty compact convex subset of a
  real normed space, let $`L(x)` be linear maps into a module over $`\mathbb{R}` with a Hausdorff
  topology, such that $`(x, y) \mapsto L x y` is continuous on $`K \times K`, and let $`b` be
  continuous on $`K`. If $`L(x)(y) = b(x)` has a solution $`y \in K` for every $`x \in K`, then
  $`L(x)(x) = b(x)` for some $`x \in K`.

## References

* S. Kakutani, _A generalization of Brouwer's fixed point theorem_, Duke Math. J. 8 (1941),
  457–459.
* Asu Ozdaglar, _6.254 Game Theory with Engineering Applications_, MIT OpenCourseWare, Spring
  2010, Lecture 5, slide 14.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {φ : E → Set E}

/-- *Approximate fixed points of a correspondence*: if {lean}`φ` assigns to each point of a nonempty
compact convex set {lean}`K` in a real normed space a nonempty subset of {lean}`K`, then for every
$`\varepsilon > 0` some $`x \in K` lies in the convex hull of the values $`\varphi x'` at the points
$`x' \in K` within {lean}`ε` of $`x`. -/
theorem exists_mem_convexHull_biUnion_ball_inter (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hφ : ∀ x ∈ K, (φ x).Nonempty) (hφK : ∀ x ∈ K, φ x ⊆ K) {ε : ℝ}
    (hε : 0 < ε) : ∃ x ∈ K, x ∈ convexHull ℝ (⋃ x' ∈ ball x ε ∩ K, φ x') := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- Near a point `x ∈ K`, any point of `φ x` is an admissible constant choice, so a partition of
  -- unity glues these choices into a continuous selection `g`.
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : K ↦ K ∩ convexHull ℝ (⋃ x' ∈ ball (x : E) ε ∩ K, φ x'))
    (fun _ ↦ hconv.inter (convex_convexHull ℝ _)) fun x ↦ by
      obtain ⟨c, hc⟩ := hφ x x.property
      refine ⟨c, ?_⟩
      filter_upwards [ball_mem_nhds x hε] with y hy
      exact ⟨hφK x x.property hc, subset_convexHull ℝ _ <|
        mem_biUnion ⟨by rw [mem_ball, ← Subtype.dist_eq]; exact mem_ball'.1 hy, x.property⟩ hc⟩
  obtain ⟨x, hx⟩ := schauderFixedPoint_compactConvex hK hconv hne
    ⟨fun x ↦ ⟨g x, (hg x).1⟩, by fun_prop⟩
  exact ⟨x, x.property, congrArg Subtype.val hx ▸ (hg x).2⟩

/-- *Kakutani's fixed-point theorem*: let {lean}`K` be a nonempty compact convex subset of a real
normed space, and let {lean}`φ` assign to each point of {lean}`K` a nonempty convex subset of
{lean}`K`, in such a way that the graph {lean}`{p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1}` of {lean}`φ`
over {lean}`K` is closed. Then $`x \in \varphi x` for some $`x \in K`. The space may be
infinite-dimensional; in particular the theorem holds in every finite-dimensional real normed space.
-/
theorem kakutani_fixedPoint (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (hφ : ∀ x ∈ K, (φ x).Nonempty) (hφK : ∀ x ∈ K, φ x ⊆ K)
    (hφconv : ∀ x ∈ K, Convex ℝ (φ x)) (hgraph : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1}) :
    ∃ x ∈ K, x ∈ φ x := by
  choose x hxK hx using fun n : ℕ ↦ exists_mem_convexHull_biUnion_ball_inter hK hconv hne hφ hφK
    (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨z, hzK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hxK
  refine ⟨z, hzK, ?_⟩
  -- The value `φ z` is closed, as a slice of the closed graph.
  have hcl : IsClosed (φ z) := by
    simpa [hzK] using hgraph.preimage (Continuous.prodMk_right z)
  -- The correspondence `φ` cut down to `K` has the closed graph `hgraph` and values in the compact
  -- set `K`, so it is upper hemicontinuous at `z`.
  have huhc : UpperHemicontinuousAt (fun x ↦ {y | x ∈ K ∧ y ∈ φ x}) z :=
    upperHemicontinuousAt_of_isClosed_graph hgraph hK (.of_forall fun x y hy ↦ hφK x hy.1 hy.2)
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨η, hη, hηG⟩ := Metric.eventually_nhds_iff.1 <| huhc.forall_isOpen _ isOpen_thickening
    fun y hy ↦ self_subset_thickening (half_pos hδ) _ hy.2
  -- Pick an approximate fixed point within `min (η / 2) (δ / 2)` of `z` whose radius `ε` is
  -- below `η / 2`.
  obtain ⟨n, hnz, hnε⟩ := ((hlim.eventually (ball_mem_nhds z (lt_min (half_pos hη)
    (half_pos hδ)))).and ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
      hψ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hη)))).exists
  simp only [Function.comp_apply, lt_min_iff] at hnz hnε
  obtain ⟨hnη, hnδ⟩ := hnz
  -- The values `φ x'` at points `x' ∈ K` within `ε` of `x (ψ n)` lie in the convex thickening.
  have hmem : x (ψ n) ∈ thickening (δ / 2) (φ z) := by
    refine convexHull_min ?_ ((hφconv z hzK).thickening _) (hx (ψ n))
    refine iUnion₂_subset fun x' hx' y hy ↦ hηG ?_ ⟨hx'.2, hy⟩
    calc dist x' z ≤ dist x' (x (ψ n)) + dist (x (ψ n)) z := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add ((mem_ball.1 hx'.1).trans hnε) hnη
      _ = η := add_halves η
  obtain ⟨b, hb, hdist⟩ := mem_thickening_iff.1 hmem
  refine ⟨b, hb, ?_⟩
  calc dist z b ≤ dist z (x (ψ n)) + dist (x (ψ n)) b := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (dist_comm z _ ▸ hnδ) hdist
    _ = δ := add_halves δ

/-- *Kakutani's fixed-point theorem for linear equations*: let {lean}`K` be a nonempty compact
convex subset of a real normed space {lean}`E`, let {lean}`F` be a module over $`\mathbb{R}` with a
Hausdorff topology, let $`L x : E \to F` be a linear map for every $`x : E`, with
$`(x, y) \mapsto L x y` continuous on $`K \times K`, and let $`b : E \to F` be continuous on
{lean}`K`. If for every $`x \in K` the equation $`L(x)(y) = b(x)` has a solution $`y \in K`, then
$`L(x)(x) = b(x)` for some $`x \in K`. -/
theorem _root_.IsCompact.exists_mem_apply_self_eq {F : Type*} [AddCommMonoid F] [Module ℝ F]
    [TopologicalSpace F] [T2Space F] (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {L : E → E →ₗ[ℝ] F} {b : E → F} (hL : ContinuousOn (fun p : E × E ↦ L p.1 p.2) (K ×ˢ K))
    (hb : ContinuousOn b K) (h : ∀ x ∈ K, ∃ y ∈ K, L x y = b x) : ∃ x ∈ K, L x x = b x := by
  -- The solution sets `K ∩ L x ⁻¹' {b x}` form a correspondence on `K` with nonempty values and
  -- closed graph.
  have hφ (x : E) (hx : x ∈ K) : (K ∩ L x ⁻¹' {b x}).Nonempty := by
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact ⟨y, (mem_inter_iff y K _).mpr ⟨hy, mem_preimage.mpr (mem_singleton_iff.mpr hxy)⟩⟩
  have hgraph : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ K ∩ L p.1 ⁻¹' {b p.1}} := by
    have hcl := (hK.isClosed.prod hK.isClosed).isClosed_eq hL
      (hb.comp continuousOn_fst mapsTo_fst_prod)
    convert hcl using 1
    ext p
    simp only [mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff, mem_ofPred_eq, and_assoc,
      Function.comp_apply]
  obtain ⟨x, hx, hfix⟩ := kakutani_fixedPoint (φ := fun x ↦ K ∩ L x ⁻¹' {b x}) hK hconv hne hφ
    (fun _ _ ↦ inter_subset_left)
    (fun x _ ↦ hconv.inter ((convex_singleton (b x)).linear_preimage (L x))) hgraph
  exact ⟨x, hx, mem_singleton_iff.mp (mem_preimage.mp ((mem_inter_iff x K _).mp hfix).2)⟩

end TauCeti
