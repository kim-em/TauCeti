/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.CoordinateBall
public import TauCeti.Geometry.Manifold.PontryaginThom.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# The Pontryagin–Thom collapse of a point

A point $`x` of a space $`M` charted on a real normed space $`E` of dimension $`k` is a framed
submanifold of codimension $`k`: a coordinate ball around $`x`, read on $`\mathbb{R}^k`, is a framed
tube $`\tau : \operatorname{Unit} \times \mathbb{R}^k \to M` around the constant map at $`x`
({forward}`TauCeti.exists_isFramedTube_point`). Its Pontryagin–Thom collapse $`c : M \to S^k` sends
the open ball $`\tau(\mathbb{R}^k)` homeomorphically onto the complement of a point of the sphere
and collapses everything outside it to that point. For $`M = T^2` and $`k = 2` this is the collapse
$`T^2 \to S^2` of the complement of a disc.

Along a tube around a point, the collapse is a local homeomorphism on the whole tube
({forward}`TauCeti.IsFramedTube.isLocalHomeomorphOn_pontryaginThomCollapse_point`): there it is the
normal coordinate $`\tau(v) \mapsto v`, followed by the inclusion of $`\mathbb{R}^k` into its
one-point compactification. The point $`x` is the only preimage of the image of the origin, so when
$`M` is a compact oriented $`k`-manifold, $`k \ge 1`, the collapse onto the sphere has degree
$`\pm1` ({forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`).
In particular every nonempty closed oriented manifold of positive dimension $`k` has a map of degree
$`\pm1` onto $`S^k` ({forward}`TauCeti.exists_degree_eq_one_or_eq_neg_one_sphere`).

The sign is that of the framing relative to the chart of the sphere. Fix an orientation of
$`\mathbb{R}^k`. Along the framing $`v \mapsto \tau ((), v)` ({name}`TauCeti.IsFramedTube.framing`)
the collapse is the chart $`\mathbb{R}^k \to S^k` of the complement of the basepoint
({name}`TauCeti.IsFramedTube.pontryaginThomSphereMap_comp_framing`), so by the chain rule for local
indices the local index of the collapse at $`x` is the sign of this chart times the sign of the
framing, both read against the chosen orientation of $`\mathbb{R}^k`
({name}`TauCeti.IsFramedTube.localIndex_pontryaginThomSphereMap_eq_localIndex_mul_localIndex`,
proved for an isolated point of any framed core). Hence the degree is that product
({forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex`),
and it is $`1` exactly when the two signs agree: when $`S^k` is oriented by the chart, exactly when
the framing agrees with the orientation of $`M`
({forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`).

## Main results

* {forward}`TauCeti.exists_isFramedTube_point`: a framed tube with fibre $`\mathbb{R}^k` around a
  point.
* {forward}`TauCeti.IsFramedTube.isLocalHomeomorphOn_pontryaginThomCollapse_point`: the collapse
  along a tube around a point is a local homeomorphism on the tube.
* {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`: the
  collapse of a point of a compact oriented manifold onto the sphere has degree $`\pm1`.
* {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex`: this degree is
  the local index of the collapse at the point.
* {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex`,
  {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`: the degree of the
  collapse of a framed point is the sign of the chart of the sphere times the sign of the framing,
  and is $`1` exactly when the two signs agree.
* {forward}`TauCeti.exists_degree_eq_one_or_eq_neg_one_sphere`: a nonempty compact oriented
  $`k`-manifold, $`k \ge 1`, has a map of degree $`\pm1` onto $`S^k`.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia,
  1965, §7 (the Pontryagin construction).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.2 (the quotient
  map collapsing the complement of an open ball has degree $`\pm1`).
-/

public section

open Function Metric Module Set Topology

namespace TauCeti

/-- *A framed tube around a point.* In a space {lean}`M` charted on a real normed space {lean}`E` of
dimension {lean}`k`, every point {lean}`x` is the core of a framed tube
$`\operatorname{Unit} \times \mathbb{R}^k \to M`: a coordinate ball around {lean}`x`, parametrized
by $`\mathbb{R}^k` with the origin at {lean}`x`. -/
theorem exists_isFramedTube_point {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (hE : finrank ℝ E = k) (x : M) :
    ∃ τ : Unit × (Fin k → ℝ) → M, IsFramedTube (fun _ : Unit ↦ x) τ := by
  obtain ⟨κ, hκ, hκ₀⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq (E := E) (mem_univ x)
  let ℓ : (Fin k → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun, hE])
  refine ⟨fun p ↦ (κ (ℓ p.2) : M), ⟨?_, fun _ ↦ by simp [hκ₀]⟩⟩
  exact isOpen_univ.isOpenEmbedding_subtypeVal.comp
    (hκ.comp (ℓ.toHomeomorph.isOpenEmbedding.comp (Homeomorph.punitProd _).isOpenEmbedding))

namespace IsFramedTube

variable {M V : Type*} [TopologicalSpace M] [TopologicalSpace V] [Zero V] {x : M}
  {τ : Unit × V → M}

/-- *The collapse along a tube around a point is a local homeomorphism on the tube.* On the image of
a framed tube {lean}`τ : Unit × V → M` around a point, the Pontryagin–Thom collapse is the normal
coordinate $`\tau(v) \mapsto v`, followed by the inclusion of {lean}`V` into {lean}`OnePoint V`. -/
theorem isLocalHomeomorphOn_pontryaginThomCollapse_point (h : IsFramedTube (fun _ : Unit ↦ x) τ) :
    IsLocalHomeomorphOn (pontryaginThomCollapse τ) (range τ) := by
  let e := h.isOpenEmbedding.toOpenPartialHomeomorph τ
  -- The normal coordinate `snd ∘ τ⁻¹` is a local homeomorphism on its source, the tube.
  let ν := e.symm.trans (Homeomorph.punitProd V).toOpenPartialHomeomorph
  have hν : IsLocalHomeomorphOn (Prod.snd ∘ e.symm) (range τ) := by
    have hs : ν.source = range τ := by
      simp [ν, e]
    have := hs ▸ IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn ν
    simpa [ν, OpenPartialHomeomorph.coe_trans, Homeomorph.coe_punitProd] using this
  exact isLocalHomeomorphOn_pontryaginThomCollapse_comp (σ := id) h.isOpenEmbedding.injective
    (fun m hm ↦ Filter.eventually_of_mem (h.isOpenEmbedding.isOpen_range.mem_nhds hm)
      fun y hy ↦ h.isOpenEmbedding.toOpenPartialHomeomorph_right_inv τ hy) hν

section Degree

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}
  (o : HomologicalOrientation M E k)
  (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)
  (hE : finrank ℝ E = k)

/-- *The collapse of a point has degree $`\pm1`.* For a framed tube
$`\tau : \operatorname{Unit} \times \mathbb{R}^k \to M` around a point of a compact oriented
{lean}`k`-manifold, $`k \ge 1`, the Pontryagin–Thom collapse $`M \to S^k` has degree $`1` or $`-1`:
the point is the only preimage of the image of the origin, and the collapse is a local homeomorphism
there. -/
theorem degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one {x : M}
    {τ : Unit × (Fin k → ℝ) → M} (h : IsFramedTube (fun _ : Unit ↦ x) τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) = 1 ∨
      o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) = -1 := by
  have hx : x ∈ range τ := ⟨((), 0), h.apply_zero ()⟩
  have hloc : IsLocalHomeomorphOn (pontryaginThomSphereMap h.isOpenEmbedding s₀) {x} := by
    rw [coe_pontryaginThomSphereMap]
    exact ((onePointHomeomorphSphere k s₀).isLocalHomeomorph.isLocalHomeomorphOn.comp
      h.isLocalHomeomorphOn_pontryaginThomCollapse_point (mapsTo_univ _ _)).mono
        (singleton_subset_iff.2 hx)
  simpa using h.degree_pontryaginThomSphereMap_comp_eq_one_or_eq_neg_one o o' hE s₀ hk
    (ContinuousMap.id M) (x := x) (by simp) (by simpa using hloc)

/-- *The degree of the collapse of a framed point is its local index.* For a framed tube around a
single point {lean}`x` of a compact oriented {lean}`k`-manifold, $`k \ge 1`, the degree of the
collapse $`M \to S^k` is its local index at {lean}`x`. -/
theorem degree_pontryaginThomSphereMap_point_eq_localIndex {x : M} {τ : Unit × (Fin k → ℝ) → M}
    (h : IsFramedTube (fun _ : Unit ↦ x) τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      o.localIndex o' (pontryaginThomSphereMap h.isOpenEmbedding s₀) x := by
  have hfin : (ContinuousMap.id M ⁻¹' range fun _ : Unit ↦ x).Finite := by simp
  have hset : hfin.toFinset = {x} := by simp
  simpa [hset] using h.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex o o' hE s₀ hk
    (ContinuousMap.id M) hfin

variable (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k)

/-- *The degree of the collapse of a framed point is the sign of the chart times the sign of its
framing.* For a framed tube $`\tau : \operatorname{Unit} \times \mathbb{R}^k \to M` around a point
of a compact oriented {lean}`k`-manifold, $`k \ge 1`, and an orientation {lean}`oV` of
$`\mathbb{R}^k`, the degree of the collapse $`M \to S^k` is the sign of the chart
$`\mathbb{R}^k \to S^k` of the complement of the basepoint times the sign of the framing
$`v \mapsto \tau ((), v)`, both read against {lean}`oV`. -/
theorem degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex {x : M}
    {τ : Unit × (Fin k → ℝ) → M} (h : IsFramedTube (fun _ : Unit ↦ x) τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      oV.localIndex o' (onePointSphereChart k s₀) 0 * oV.localIndex o (h.framing ()) 0 := by
  rw [h.degree_pontryaginThomSphereMap_point_eq_localIndex o o' hE s₀ hk]
  exact h.localIndex_pontryaginThomSphereMap_eq_localIndex_mul_localIndex oV o o' hE s₀
    (isOpen_discrete _)

/-- *The collapse of a framed point has degree $`1` exactly when the framing and the chart of the
sphere have the same sign.* For a framed tube
$`\tau : \operatorname{Unit} \times \mathbb{R}^k \to M` around a point of a compact oriented
{lean}`k`-manifold, $`k \ge 1`, the collapse $`M \to S^k` has degree $`1` exactly when the framing
$`v \mapsto \tau ((), v)` and the chart $`\mathbb{R}^k \to S^k` of the complement of the basepoint
carry one orientation {lean}`oV` of $`\mathbb{R}^k` to orientations of the same sign: the framing
agrees with the orientation of {lean}`M` exactly when the chart agrees with that of $`S^k`.
-/
theorem degree_pontryaginThomSphereMap_point_eq_one_iff {x : M} {τ : Unit × (Fin k → ℝ) → M}
    (h : IsFramedTube (fun _ : Unit ↦ x) τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) = 1 ↔
      oV.localIndex o (h.framing ()) 0 = oV.localIndex o' (onePointSphereChart k s₀) 0 := by
  rw [h.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex o o' hE oV s₀ hk]
  -- Both the framing and the chart of the sphere have local index `±1`.
  rcases h.localIndex_framing_eq_one_or_eq_neg_one oV o hE (isOpen_discrete {()}) with h₁ | h₁ <;>
    rcases oV.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' finrank_euclideanSpace_fin
      (isOpenEmbedding_onePointSphereChart k s₀).isLocalHomeomorph.isLocalHomeomorphOn
      (mem_univ 0) with h₂ | h₂ <;>
    simp [h₁, h₂]

end Degree

end IsFramedTube

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}

/-- *A map of degree $`\pm1` onto the sphere.* A nonempty compact oriented {lean}`k`-manifold,
$`k \ge 1`, has a map of degree $`1` or $`-1` onto $`S^k`; for instance, the Pontryagin–Thom
collapse of a point
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). -/
theorem exists_degree_eq_one_or_eq_neg_one_sphere [Nonempty M] (o : HomologicalOrientation M E k)
    (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (EuclideanSpace ℝ (Fin k)) k)
    (hE : finrank ℝ E = k) (hk : 1 ≤ k) :
    ∃ c : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
      o.degree o' hE c = 1 ∨ o.degree o' hE c = -1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨τ, h⟩ := exists_isFramedTube_point hE x
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨_, h.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one o o' hE s₀ hk⟩

end TauCeti
