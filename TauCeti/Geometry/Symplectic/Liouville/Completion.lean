/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Symplectic.Liouville.Domain
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Geometry.Symplectic.Manifold.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Completions of Liouville domains

The *completion* of a Liouville domain $`(W, \alpha)` attaches to $`W` the positive half of the
symplectization of its boundary: it is $`W \cup (\partial W \times [1, \infty))`, glued along
$`\partial W = \partial W \times \{1\}`, with the primitive $`r \alpha|\partial W` on the
cylindrical end. Symplectic homology, Hamiltonians linear at infinity and the Viterbo transfer maps
are defined on completions.

A Liouville domain here is a compact sublevel set $`W = \{f \le c\}` inside an ambient manifold $`M`
({name}`TauCeti.IsLiouvilleDomain`), and the completion is likewise realized inside $`M`
({forward}`TauCeti.IsLiouvilleCompletion`): $`M` is a completion of $`W` when the Liouville field
$`Z` of $`\alpha`, the vector field with $`\iota_Z \omega = \alpha`, is complete, and its flow
carries every point of $`M` into $`W`. For instance, the cotangent bundle $`T\cdot M` of a compact
Riemannian manifold without boundary is the completion of its unit codisc bundle
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain")}`TauCeti.CotangentBundle.isLiouvilleCompletion_codiscBundle`).

The Liouville field is unique, because the form is nondegenerate, and it points strictly out of $`W`
along the boundary. So a trajectory of $`Z` crosses $`\partial W` only outwards: a point that is not
in the interior of $`W` never returns to $`W` under the forward flow
({forward}`TauCeti.IsLiouvilleDomain.flowOf_notMem`), and when $`Z` is complete the trajectories
through distinct boundary points are disjoint, each meeting the boundary only once
({forward}`TauCeti.IsLiouvilleDomain.injOn_flowOf`). For a completion this gives the cylindrical end
in coordinates: every point $`x` outside $`W` is $`\psi_t(y)` for exactly one point $`y` of the
boundary $`\partial W` and one time $`t > 0`, where $`\psi` is the Liouville flow
({forward}`TauCeti.IsLiouvilleCompletion.existsUnique_flowOf_eq`). So $`M` is the disjoint union of
$`W` and the flow-out $`(y, t) \mapsto \psi_t(y)` of $`\partial W \times (0, \infty)`, which is the
end $`\partial W \times (1, \infty)` of the completion in the coordinate $`r = e^t`: the map
$`(t, y) \mapsto \psi_t(y)` is a bijection from $`(0, \infty) \times \partial W` onto
$`M \setminus W` ({forward}`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_Ioi_prod_frontier`). This
file proves this point-set description of the end; the identification of the primitive on it with
$`r \alpha|\partial W` is in
{module -checked}`TauCeti.Geometry.Symplectic.Liouville.Symplectization`.

## Main definitions

* {forward}`TauCeti.IsLiouvilleCompletion`: $`M` is a completion of the Liouville domain $`W`.

## Main results

* {forward}`TauCeti.IsLiouvilleDomain.flowOf_notMem`: the forward Liouville flow of a point outside
  the interior of a Liouville domain stays outside the domain.
* {forward}`TauCeti.IsLiouvilleDomain.injOn_flowOf`: for a complete Liouville field, the
  trajectories through the boundary are disjoint.
* {forward}`TauCeti.IsLiouvilleDomain.flowOf_mem_interior_of_mem_flowDomain`,
  {forward}`TauCeti.IsLiouvilleDomain.flowOf_neg_mem_interior`: the backward Liouville flow carries
  the Liouville domain into its interior, wherever it is defined.
* {forward}`TauCeti.IsLiouvilleDomain.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain`,
  {forward}`TauCeti.IsLiouvilleDomain.flowOf_mem_interior_iff_of_mem_frontier_of_mem_flowDomain`,
  {forward}`TauCeti.IsLiouvilleDomain.flowOf_mem_iff_of_mem_frontier`: the trajectory of a boundary
  point lies in the domain exactly at nonpositive times, and in its interior exactly at negative
  times, wherever it is defined.
* {forward}`TauCeti.IsLiouvilleDomain.preimage_flowOf`: for a complete Liouville field, the images
  of a Liouville domain under the Liouville flow are Liouville domains.
* {forward}`TauCeti.IsLiouvilleCompletion.existsUnique_flowOf_eq`: the cylindrical end of a
  completion, each point outside $`W` lies on exactly one outgoing Liouville trajectory from
  $`\partial W`.
* {forward}`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_Ioi_prod_frontier`,
  {forward}`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_Ici_prod_frontier`: the Liouville flow map of
  a completion is a bijection from $`(0, \infty) \times \partial W` onto $`M \setminus W`, and from
  $`[0, \infty) \times \partial W` onto $`M \setminus \operatorname{int} W`.
* {forward}`TauCeti.IsLiouvilleCompletion.flowOf_flowOf`: the Liouville flow of a completion is a
  global flow, satisfying the group law.
* {forward}`TauCeti.IsLiouvilleCompletion.flowOf_eq_globalFlowDiffeomorph`: its time-$`t` map is a
  diffeomorphism.
* {forward}`TauCeti.IsLiouvilleCompletion.mpullback_globalFlowDiffeomorph_eq_exp_smul`: this
  diffeomorphism $`\psi_t` is conformally symplectic, $`\psi_t^* \omega = e^t \omega`.

## References

* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Section 3 (Liouville domains and their completions).
* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1.
-/

public section

open Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}

namespace IsLiouvilleDomain

variable [T2Space M] [BoundarylessManifold I M]

/-- *The Liouville flow never enters a Liouville domain.* Let {lean}`Z` be the Liouville field,
$`\iota_Z \omega = \alpha`. If {lean}`x` is not an interior point of the Liouville domain {lean}`W`,
then its trajectory under the flow of {lean}`Z` lies outside {lean}`W` at every positive time
{lean}`t` at which it is defined. -/
theorem flowOf_notMem (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    {x : M}
    (hx : x ∉ interior W) {t : ℝ} (ht : 0 < t) (htx : (t, x) ∈ flowDomain Z) :
    flowOf Z t x ∉ W := by
  have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  obtain ⟨f, c, hf, rfl, hfc⟩ := h.exists_sublevel_of_interior_eq hZ
  -- The open set `{f < c}` lies in the interior of `W = {f ≤ c}`, so `c ≤ f x`.
  have hcx : c ≤ f x := not_lt.1 fun hlt ↦ hx <|
    interior_maximal (fun _ hy ↦ le_of_lt hy) (isOpen_lt hf continuous_const) hlt
  -- The trajectory crosses the level `f⁻¹(c)` only upwards.
  exact not_le.2 <| lt_apply_flowOf_of_le_apply hZs hf
    (fun y hy ↦ ⟨(hfc y hy).1.mdifferentiableAt (by simp), (hfc y hy).2⟩) hcx ht htx

/-- *The Liouville trajectories through the boundary are disjoint.* If the Liouville field {lean}`Z`
of a Liouville domain {lean}`W` is complete, then $`(y, t) \mapsto \psi_t(y)` is injective on
$`\partial W \times \mathbb{R}`, where $`\psi` is the flow of {lean}`Z`. -/
theorem injOn_flowOf (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hc : IsCompleteVectorField Z) :
    InjOn (fun p : M × ℝ ↦ flowOf Z p.2 p.1) (frontier W ×ˢ univ) := by
  have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  -- On a complete field, the maximal flow satisfies the group law.
  have hgrp (s t : ℝ) (x : M) : flowOf Z (s + t) x = flowOf Z s (flowOf Z t x) := by
    rw [add_comm]
    exact (flowOf_add hZs (hc.mem_flowDomain t x) (hc.mem_flowDomain s _)).2.symm
  -- If the times differ, the boundary point with the earlier time is the other one flowed forward
  -- for a positive time, which leaves `W`; so the times agree, and then so do the points.
  have hlt : ∀ ⦃p q : M × ℝ⦄, p.1 ∈ frontier W → q.1 ∈ frontier W →
      flowOf Z p.2 p.1 = flowOf Z q.2 q.1 → ¬p.2 < q.2 := fun p q hp hq hpq hpq₂ ↦ by
    have hp₁ : p.1 = flowOf Z (q.2 - p.2) q.1 := by
      rw [← flowOf_zero Z p.1, ← neg_add_cancel p.2, hgrp, hpq, ← hgrp, neg_add_eq_sub]
    refine h.flowOf_notMem hZ hq.2 (sub_pos.2 hpq₂) (hc.mem_flowDomain _ _) ?_
    rw [← hp₁]
    exact h.isClosed.frontier_subset hp
  rintro p ⟨hp, -⟩ q ⟨hq, -⟩ hpq
  have hpq' : flowOf Z p.2 p.1 = flowOf Z q.2 q.1 := hpq
  have h₂ : p.2 = q.2 :=
    le_antisymm (not_lt.1 (hlt hq hp hpq'.symm)) (not_lt.1 (hlt hp hq hpq'))
  refine Prod.ext ?_ h₂
  rw [← flowOf_zero Z p.1, ← flowOf_zero Z q.1, ← neg_add_cancel p.2, hgrp, hgrp, hpq', h₂]

/-- *The backward Liouville flow carries a Liouville domain into its interior, wherever it is
defined.* If $`x \in W` and the trajectory of {lean}`x` under the Liouville field {lean}`Z` of the
Liouville domain {lean}`W` is defined at the negative time {lean}`t`, then $`\psi_t(x)` lies in the
interior of {lean}`W`, where $`\psi` is the flow of {lean}`Z`. No completeness of {lean}`Z` is
needed. -/
theorem flowOf_mem_interior_of_mem_flowDomain (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {x : M} (hx : x ∈ W) {t : ℝ} (ht : t < 0)
    (htx : (t, x) ∈ flowDomain Z) : flowOf Z t x ∈ interior W := by
  have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  by_contra hn
  -- Flowing for the positive time `-t` from a point outside the interior returns to `x ∈ W`.
  refine h.flowOf_notMem hZ hn (neg_pos.2 ht) (neg_mem_flowDomain_flowOf hZs htx) ?_
  rwa [flowOf_neg_flowOf hZs htx]

/-- *The backward Liouville flow carries a Liouville domain into its interior.* If the Liouville
field {lean}`Z` of a Liouville domain {lean}`W` is complete, with flow $`\psi`, then $`\psi_{-t}(x)`
lies in the interior of {lean}`W` for every $`x \in W` and every time $`t > 0`. -/
theorem flowOf_neg_mem_interior (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hc : IsCompleteVectorField Z) {x : M} (hx : x ∈ W)
    {t : ℝ} (ht : 0 < t) : flowOf Z (-t) x ∈ interior W :=
  h.flowOf_mem_interior_of_mem_flowDomain hZ hx (neg_lt_zero.2 ht) (hc.mem_flowDomain _ _)

/-- *The backward Liouville flow preserves a Liouville domain.* If the Liouville field {lean}`Z` of
a Liouville domain {lean}`W` is complete, with flow $`\psi`, then $`\psi_{-t}(x) \in W` for every
$`x \in W` and every time $`t \ge 0`. -/
theorem flowOf_neg_mem (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hc : IsCompleteVectorField Z) {x : M} (hx : x ∈ W) {t : ℝ} (ht : 0 ≤ t) :
    flowOf Z (-t) x ∈ W := by
  rcases ht.lt_or_eq with ht | rfl
  · exact interior_subset (h.flowOf_neg_mem_interior hZ hc hx ht)
  · rwa [neg_zero, flowOf_zero Z]

/-- *The Liouville trajectory of a boundary point lies in the domain exactly at nonpositive times,
wherever it is defined.* If {lean}`y` is a boundary point of the Liouville domain {lean}`W` and the
trajectory of {lean}`y` under the Liouville field {lean}`Z` is defined at the time {lean}`t`, then
$`\psi_t(y) \in W` exactly when $`t \le 0`, where $`\psi` is the flow of {lean}`Z`. No completeness
of {lean}`Z` is needed. -/
theorem flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {y : M} (hy : y ∈ frontier W) {t : ℝ}
    (hty : (t, y) ∈ flowDomain Z) : flowOf Z t y ∈ W ↔ t ≤ 0 := by
  refine ⟨fun ht ↦ not_lt.1 fun ht' ↦ h.flowOf_notMem hZ hy.2 ht' hty ht, fun ht ↦ ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact interior_subset
      (h.flowOf_mem_interior_of_mem_flowDomain hZ (h.isClosed.frontier_subset hy) ht hty)
  · rw [flowOf_zero Z]
    exact h.isClosed.frontier_subset hy

/-- *The Liouville trajectory of a boundary point lies in the interior of the domain exactly at
negative times, wherever it is defined.* If {lean}`y` is a boundary point of the Liouville domain
{lean}`W` and the trajectory of {lean}`y` under the Liouville field {lean}`Z` is defined at the time
{lean}`t`, then $`\psi_t(y)` lies in the interior of {lean}`W` exactly when $`t < 0`, where $`\psi`
is the flow of {lean}`Z`. -/
theorem flowOf_mem_interior_iff_of_mem_frontier_of_mem_flowDomain (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {y : M} (hy : y ∈ frontier W) {t : ℝ}
    (hty : (t, y) ∈ flowDomain Z) : flowOf Z t y ∈ interior W ↔ t < 0 := by
  refine ⟨fun ht ↦ lt_of_le_of_ne
      ((h.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain hZ hy hty).1 (interior_subset ht))
      ?_, fun ht ↦
    h.flowOf_mem_interior_of_mem_flowDomain hZ (h.isClosed.frontier_subset hy) ht hty⟩
  rintro rfl
  rw [flowOf_zero Z] at ht
  exact hy.2 ht

/-- *The Liouville trajectory of a boundary point lies in the domain exactly at nonpositive times.*
If the Liouville field {lean}`Z` of a Liouville domain {lean}`W` is complete, with flow $`\psi`, and
{lean}`y` is a boundary point of {lean}`W`, then $`\psi_t(y) \in W` exactly when $`t \le 0`. -/
theorem flowOf_mem_iff_of_mem_frontier (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hc : IsCompleteVectorField Z) {y : M}
    (hy : y ∈ frontier W) {t : ℝ} : flowOf Z t y ∈ W ↔ t ≤ 0 :=
  h.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain hZ hy (hc.mem_flowDomain _ _)

/-- *The Liouville flow carries Liouville domains to Liouville domains.* If the Liouville field
{lean}`Z` of a Liouville domain {lean}`W` is complete, then for every time {lean}`t` the preimage of
{lean}`W` under the time-{lean}`t` Liouville flow $`\psi_t`, which is the image $`\psi_{-t}(W)`, is
again a Liouville domain for the same form and primitive: $`\psi_{-t}(W) = \{f \circ \psi_t \le c\}`
when $`W = \{f \le c\}`, and since $`\psi_t` preserves {lean}`Z`, the field {lean}`Z` crosses the
level of $`f \circ \psi_t` outwards. -/
theorem preimage_flowOf [FiniteDimensional ℝ E] (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hc : IsCompleteVectorField Z) (t : ℝ) :
    IsLiouvilleDomain ω α (flowOf Z t ⁻¹' W) := by
  have hZs : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) := h.contMDiff_of_interior_eq hZ
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZs.of_le (by simp)
  set ψ := globalFlow Z hZ1 hc
  have hψ : flowOf Z t = ψ t := congrFun (flowOf_eq_globalFlow hZ1 hc) t
  have hψs : ContMDiff I I (⊤ : ℕ∞) (ψ t) := contMDiff_globalFlow_apply hc le_top hZs t
  obtain ⟨f, c, hf, rfl, hfc⟩ := h.exists_sublevel_of_interior_eq hZ
  rw [hψ]
  refine ⟨h.isNondegenerate, h.mextDeriv_eq, ?_, by simp [ModelWithCorners.interior_eq_univ],
    Z, hZs, hZ, f ∘ ψ t, c, hf.comp (ψ.continuous_toFun t), rfl, fun x hx ↦ ?_⟩
  · -- The preimage under `ψ_t` is the image under `ψ_{-t}` of the compact set `W`.
    rw [← neg_neg t, ← ψ.image_eq_preimage_symm]
    exact h.isCompact.image (ψ.continuous continuous_const continuous_id)
  · -- `d(f ∘ ψ_t)_x (Z x) = df_{ψ_t x} (dψ_t (Z x)) = df_{ψ_t x} (Z (ψ_t x)) > 0`.
    obtain ⟨hfs, hpos⟩ := hfc _ hx
    refine ⟨hfs.comp x hψs.contMDiffAt, ?_⟩
    rw [mvfderiv_comp_apply x (hfs.mdifferentiableAt (by simp)) (hψs.mdifferentiableAt (by simp)),
      mfderiv_globalFlow_apply_self hZ1 hc]
    exact hpos

end IsLiouvilleDomain

/-- A manifold {lean}`M` is a *completion* of the Liouville domain $`W \subseteq M`, for the form
{lean}`ω` with primitive {lean}`α`, when the Liouville field $`Z` of {lean}`α`, the vector field
with $`\iota_Z \omega = \alpha`, is complete and its flow carries every point of {lean}`M` into
{lean}`W` in some time. Then {lean}`M` is the union of {lean}`W` and of the forward flow-out of its
boundary, a cylindrical end ({forward}`TauCeti.IsLiouvilleCompletion.existsUnique_flowOf_eq`). -/
structure IsLiouvilleCompletion (ω : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (W : Set M) :
    Prop extends IsLiouvilleDomain ω α W where
  /-- The Liouville field of a completion is complete, and its flow carries every point into the
  Liouville domain. -/
  exists_isCompleteVectorField : ∃ Z : (x : M) → TangentSpace I x,
    RoughForm.interior Z ω.val = α.val ∧ IsCompleteVectorField Z ∧ ∀ x, ∃ t, flowOf Z t x ∈ W

namespace IsLiouvilleCompletion

/-- The Liouville field of a completion is complete. -/
theorem isCompleteVectorField (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    IsCompleteVectorField Z := by
  obtain ⟨Z', hZ', hc, -⟩ := h.exists_isCompleteVectorField
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- The Liouville flow of a completion carries every point into the Liouville domain. -/
theorem exists_flowOf_mem (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val =
    α.val)
    (x : M) : ∃ t, flowOf Z t x ∈ W := by
  obtain ⟨Z', hZ', -, hW⟩ := h.exists_isCompleteVectorField
  rw [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]
  exact hW x

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]

/-- Every point outside the Liouville domain of a completion lies on an outgoing Liouville
trajectory from the boundary, at a positive time. -/
private theorem exists_flowOf_eq (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val)
    {x : M} (hx : x ∉ W) : ∃ y ∈ frontier W, ∃ t, 0 < t ∧ flowOf Z t y = x := by
  have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have hc := h.isCompleteVectorField hZ
  set ψ := globalFlow Z hZs hc
  have hψ : ∀ t y, flowOf Z t y = ψ t y := fun t y ↦ congrFun₂ (flowOf_eq_globalFlow hZs hc) t y
  obtain ⟨t₀, ht₀⟩ := h.exists_flowOf_mem hZ x
  -- The time `t₀` is negative: the forward flow of `x ∉ W` stays outside `W`.
  have ht₀neg : t₀ < 0 := by
    refine lt_of_not_ge fun ht₀pos ↦ ?_
    rcases ht₀pos.lt_or_eq with ht₀pos | rfl
    · exact h.flowOf_notMem hZ (fun hxi ↦ hx (interior_subset hxi)) ht₀pos
        (hc.mem_flowDomain t₀ x) ht₀
    · exact hx (by rwa [hψ, Flow.map_zero_apply] at ht₀)
  obtain ⟨f, c, hf, rfl, hfc⟩ := h.exists_sublevel_of_interior_eq hZ
  have hcx : c < f x := not_le.1 hx
  rw [hψ] at ht₀
  -- By the intermediate value theorem, the trajectory meets the level `f⁻¹(c)`, the boundary,
  -- at some time `τ ∈ [t₀, 0]`, which is negative since `f x > c`.
  have hcont : ContinuousOn (fun τ ↦ f (ψ τ x)) (Icc t₀ 0) :=
    (hf.comp (ψ.continuous continuous_id continuous_const)).continuousOn
  obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc ht₀neg.le hcont
    ⟨ht₀, by simpa only [Flow.map_zero_apply] using hcx.le⟩
  have hτ0 : τ < 0 := hτ.2.lt_of_ne fun h0 ↦ by
    simp only [h0, Flow.map_zero_apply] at hfτ
    exact hcx.ne' hfτ
  refine ⟨ψ τ x, ?_, -τ, neg_pos.2 hτ0, ?_⟩
  · rw [frontier_setOf_le_eq_of_mvfderiv_pos hf fun y hy ↦ (hfc y hy).2]
    exact hfτ
  · rw [hψ, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- *The cylindrical end of a completion.* Let {lean}`M` be a completion of the Liouville domain
{lean}`W`, with Liouville flow $`\psi`. Every point {lean}`x` outside {lean}`W` is $`\psi_t(y)` for
exactly one point $`y` of the boundary of {lean}`W` and one time $`t > 0`. -/
theorem existsUnique_flowOf_eq (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val)
    {x : M} (hx : x ∉ W) : ∃! p : M × ℝ, p.1 ∈ frontier W ∧ 0 < p.2 ∧ flowOf Z p.2 p.1 = x := by
  obtain ⟨y, hy, t, ht, hyx⟩ := h.exists_flowOf_eq hZ hx
  exact ⟨(y, t), ⟨hy, ht, hyx⟩, fun q ⟨hq, _, hqx⟩ ↦
    h.injOn_flowOf hZ (h.isCompleteVectorField hZ) ⟨hq, mem_univ _⟩ ⟨hy, mem_univ _⟩
      (hqx.trans hyx.symm)⟩

/-- On a completion, the maximal Liouville flow is a global flow. -/
theorem exists_flow_eq (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : ∃ ψ : Flow ℝ M, ∀ t x, flowOf Z t x = ψ t x := by
  have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  exact ⟨globalFlow Z hZs (h.isCompleteVectorField hZ), fun t x ↦
    congrFun₂ (flowOf_eq_globalFlow hZs (h.isCompleteVectorField hZ)) t x⟩

/-- On a completion, the time-{lean}`t` map of the Liouville flow is the diffeomorphism
{name}`TauCeti.globalFlowDiffeomorph` of the complete smooth Liouville field. -/
theorem flowOf_eq_globalFlowDiffeomorph (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (t : ℝ) :
    flowOf Z t =
      globalFlowDiffeomorph (h.isCompleteVectorField hZ) le_top (h.contMDiff_of_interior_eq hZ) t :=
  funext fun y ↦ by
    rw [globalFlowDiffeomorph_apply, flowOf_eq_globalFlow
      ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) (h.isCompleteVectorField hZ)]

/-- *The Liouville flow of a completion is conformally symplectic*: its time-{lean}`t` map
$`\psi_t`, a diffeomorphism, satisfies $`\psi_t^* \omega = e^t \omega`. -/
theorem mpullback_globalFlowDiffeomorph_eq_exp_smul (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (t : ℝ) :
    SmoothForm.mpullback
        (globalFlowDiffeomorph (h.isCompleteVectorField hZ) le_top
          (h.contMDiff_of_interior_eq hZ) t)
        (globalFlowDiffeomorph (h.isCompleteVectorField hZ) le_top
          (h.contMDiff_of_interior_eq hZ) t).contMDiff ω =
      Real.exp t • ω := Subtype.ext <| by
  have hZs := h.contMDiff_of_interior_eq hZ
  rw [SmoothForm.coe_mpullback, ← h.flowOf_eq_globalFlowDiffeomorph hZ,
    flowOf_eq_globalFlow (hZs.of_le (by simp)) (h.isCompleteVectorField hZ)]
  exact (h.isLiouvilleVectorField hZ).mpullback_globalFlow_eq_exp_smul
    (h.isCompleteVectorField hZ) (hZs.of_le (by simp)) ω.mdifferentiable t

omit [FiniteDimensional ℝ E] in
/-- *The group law for the Liouville flow of a completion*: $`\psi_s(\psi_t(x)) = \psi_{s + t}(x)`.
-/
theorem flowOf_flowOf (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (s t : ℝ) (x : M) : flowOf Z s (flowOf Z t x) = flowOf Z (s + t) x := by
  have hc := h.isCompleteVectorField hZ
  rw [add_comm, (flowOf_add ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
    (hc.mem_flowDomain t x) (hc.mem_flowDomain s _)).2]

omit [FiniteDimensional ℝ E] in
/-- On a completion, the Liouville trajectory of a boundary point lies in the Liouville domain
exactly at nonpositive times. -/
theorem flowOf_mem_iff_of_mem_frontier (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {y : M} (hy : y ∈ frontier W) {t : ℝ} :
    flowOf Z t y ∈ W ↔ t ≤ 0 :=
  h.toIsLiouvilleDomain.flowOf_mem_iff_of_mem_frontier hZ (h.isCompleteVectorField hZ) hy

/-- Every point of a completion outside the interior of the Liouville domain is reached from the
boundary by the forward Liouville flow, at a nonnegative time. -/
theorem exists_mem_frontier_flowOf_eq (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {x : M} (hx : x ∉ interior W) :
    ∃ y ∈ frontier W, ∃ s, 0 ≤ s ∧ flowOf Z s y = x := by
  by_cases hxW : x ∈ W
  · refine ⟨x, ?_, 0, le_rfl, flowOf_zero Z x⟩
    rw [h.isClosed.frontier_eq]
    exact ⟨hxW, hx⟩
  · obtain ⟨⟨y, s⟩, ⟨hy, hs, hyx⟩, -⟩ := h.existsUnique_flowOf_eq hZ hxW
    exact ⟨y, hy, s, hs.le, hyx⟩

omit [FiniteDimensional ℝ E] in
/-- The Liouville flow map of a completion is injective on $`\mathbb{R} \times \partial W`. -/
private theorem injOn_flowOf_prod_frontier (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {s : Set ℝ} :
    InjOn (fun p : ℝ × M ↦ flowOf Z p.1 p.2) (s ×ˢ frontier W) := by
  intro p hp q hq hpq
  have := h.injOn_flowOf hZ (h.isCompleteVectorField hZ) (x₁ := p.swap) (x₂ := q.swap)
    ⟨hp.2, mem_univ _⟩ ⟨hq.2, mem_univ _⟩ hpq
  exact Prod.swap_injective this

/-- *The cylindrical end of a completion.* Let {lean}`M` be a completion of the Liouville domain
{lean}`W`, with Liouville flow $`\psi`. The map $`(t, y) \mapsto \psi_t(y)` is a bijection from
$`(0, \infty) \times \partial W` onto the complement of {lean}`W`. -/
theorem bijOn_flowOf_Ioi_prod_frontier (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    BijOn (fun p : ℝ × M ↦ flowOf Z p.1 p.2) (Ioi 0 ×ˢ frontier W) Wᶜ := by
  refine ⟨fun p hp ↦ ?_, h.injOn_flowOf_prod_frontier hZ, fun x hx ↦ ?_⟩
  · exact fun hW ↦ (not_le.2 hp.1) ((h.flowOf_mem_iff_of_mem_frontier hZ hp.2).1 hW)
  · obtain ⟨⟨y, t⟩, ⟨hy, ht, hyx⟩, -⟩ := h.existsUnique_flowOf_eq hZ hx
    exact ⟨(t, y), ⟨ht, hy⟩, hyx⟩

/-- *The closed cylindrical end of a completion.* Let {lean}`M` be a completion of the Liouville
domain {lean}`W`, with Liouville flow $`\psi`. The map $`(t, y) \mapsto \psi_t(y)` is a bijection
from $`[0, \infty) \times \partial W` onto the complement of the interior of {lean}`W`. -/
theorem bijOn_flowOf_Ici_prod_frontier (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    BijOn (fun p : ℝ × M ↦ flowOf Z p.1 p.2) (Ici 0 ×ˢ frontier W) (interior W)ᶜ := by
  refine ⟨fun p hp ↦ ?_, h.injOn_flowOf_prod_frontier hZ, fun x hx ↦ ?_⟩
  · rcases hp.1.eq_or_lt' with h0 | hpos
    · simpa only [h0, flowOf_zero Z, mem_compl_iff] using hp.2.2
    · exact fun hW ↦ (not_le.2 hpos)
        ((h.flowOf_mem_iff_of_mem_frontier hZ hp.2).1 (interior_subset hW))
  · obtain ⟨y, hy, t, ht, hyx⟩ := h.exists_mem_frontier_flowOf_eq hZ hx
    exact ⟨(t, y), ⟨ht, hy⟩, hyx⟩

end IsLiouvilleCompletion

end TauCeti
