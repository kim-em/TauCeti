/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Approximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.VertexSlide
public import TauCeti.Topology.Homotopy.Homotopic.PathComponent
public import TauCeti.Topology.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximating the components of the free loop space by broken geodesics

Let $`M` be a Riemannian manifold whose distance is the Riemannian distance, $`r > 0` a radius such
that the tangent ball of radius $`r` at every point is a normal domain, and $`S` a union of path
components of the free Moore loop space $`\mathcal{L}M`: for instance the component
$`\mathcal{L}_0M` of the contractible loops, or the free loops in a given free homotopy class. The
free loop space is approximated by the distance cuts
$`\mathcal{L}^nM = \{q \in M^{n+1} \mid d(q_i, q_{i-1}) \le \delta_i\}` through the closed broken
geodesic maps $`\operatorname{geo}^n : \mathcal{L}^nM \to \mathcal{L}M`
({name}`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic`). The part of $`\mathcal{L}^nM`
approximating $`S` is the preimage $`(\operatorname{geo}^n)^{-1}(S)`, mapped to $`S` by the
restriction of $`\operatorname{geo}^n` ({name}`ContinuousMap.restrictPreimage`).

The two properties of the approximation of $`\mathcal{L}M` hold for these restrictions, so that they
approximate $`S` in the same way.

* *Compact families.* For a compact family $`K \subseteq S`, every sufficiently fine sampling
  $`ev_n` maps $`K` into $`(\operatorname{geo}^n)^{-1}(S)`, and
  $`\operatorname{geo}^n \circ \operatorname{ev}_n` is homotopic to the inclusion of $`K` as maps
  $`K \to S`
  ({forward}`TauCeti.Manifold.exists_restrictPreimage_cyclicDistanceCutBrokenGeodesic_comp_homotopic`).
* *The vertex slide.* Repeating the first vertex $`k` more times,
  $`\iota^{n+k-1} \circ \cdots \circ \iota^n`, and the composite
  $`\operatorname{ev}_{n+k+1} \circ \operatorname{geo}^n` both map $`(\operatorname{geo}^n)^{-1}(S)`
  into $`(\operatorname{geo}^{n+k})^{-1}(S)`
  ({forward}`TauCeti.Manifold.mapsTo_cyclicDistanceCutRepeatFirstIterate_preimage`,
  {forward}`TauCeti.Manifold.mapsTo_cyclicDistanceCutSampleBrokenGeodesic_preimage`), and they are
  homotopic as such maps
  ({forward (full := TauCeti.Manifold.homotopic_mapsToRestrict_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic)}`homotopic_mapsToRestrict_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic`).

Both follow from the statements for all free loops
({name}`TauCeti.Manifold.exists_cyclicDistanceCutBrokenGeodesic_comp_homotopic`,
{name}`TauCeti.Manifold.homotopic_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic`),
because a homotopy moves each point inside its path component
({name}`ContinuousMap.Homotopic.codRestrict`). For the vertex slide the relevant union of path
components is $`(\operatorname{geo}^{n+k})^{-1}(S)`, which is one since $`\operatorname{geo}^{n+k}`
is continuous, and
$`\operatorname{geo}^{n+k} \circ (\iota^{n+k-1} \circ \cdots \circ \iota^n) = \operatorname{geo}^n`
({name}`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate`).

## Main results

* {forward}`TauCeti.Manifold.exists_restrictPreimage_cyclicDistanceCutBrokenGeodesic_comp_homotopic`:
  on a compact family of free loops in $`S`, every sufficiently fine
  $`\operatorname{geo}^n \circ \operatorname{ev}_n` is homotopic to the inclusion through loops in
  $`S`.
* {forward (full := TauCeti.Manifold.homotopic_mapsToRestrict_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic)}`homotopic_mapsToRestrict_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic`:
  $`\iota^{n+k-1} \circ \cdots \circ \iota^n \simeq \operatorname{ev}_{n+k+1} \circ \operatorname{geo}^n`
  as maps $`(\operatorname{geo}^n)^{-1}(S) \to (\operatorname{geo}^{n+k})^{-1}(S)`.

## References

* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {S : Set (MooreFreeLoopSpace M)}

include hr

/-! ### Compact families -/

/-- *The compact-family approximation of a union of components of the free loop space.* Let
{lean}`S` be a union of path components of the free loop space, $`K \subseteq S` a compact family
and $`\varepsilon > 0`. There is $`N` such that for every $`n \ge N` and all cut-offs
$`\varepsilon \le \delta i < r`, the sampling $`ev_n` at $`n + 1` times maps {lean}`K` into the part
$`(\operatorname{geo}^n)^{-1}(S)` of the distance cut whose broken geodesics lie in {lean}`S`, and
$`\operatorname{geo}^n \circ \operatorname{ev}_n` is homotopic to the inclusion of {lean}`K` as maps
$`K \to S`. -/
theorem exists_restrictPreimage_cyclicDistanceCutBrokenGeodesic_comp_homotopic
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) {K : Set (MooreFreeLoopSpace M)} (hK : IsCompact K)
    (hKS : K ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ δ : Fin (n + 1) → ℝ, (∀ i, ε ≤ δ i) → ∀ hδ : ∀ i, δ i < r,
      ∃ e : C(K, cyclicDistanceCutBrokenGeodesic hr hδ ⁻¹' S),
        (∀ γ, ((e γ : cyclicDistanceCut (X := M) δ) : Fin (n + 1) → M) =
          (γ : MooreFreeLoopSpace M).toMoorePath.sample (n + 1)) ∧
        (((cyclicDistanceCutBrokenGeodesic hr hδ).restrictPreimage S).comp e).Homotopic
          (ContinuousMap.inclusion hKS) := by
  obtain ⟨N, hN⟩ := exists_cyclicDistanceCutBrokenGeodesic_comp_homotopic hr hK hε
  refine ⟨N, fun n hn δ hεδ hδ ↦ ?_⟩
  obtain ⟨e, G, he, -⟩ := hN n hn δ hεδ hδ
  -- `geoⁿ ∘ evₙ` is homotopic to the inclusion of `K ⊆ S`, so it takes its values in `S`.
  have hmem (γ : K) : cyclicDistanceCutBrokenGeodesic hr hδ (e γ) ∈ S :=
    (ContinuousMap.Homotopic.symm ⟨G⟩).apply_mem hS (hKS γ.property)
  refine ⟨⟨fun γ ↦ ⟨e γ, hmem γ⟩, (map_continuous e).subtype_mk _⟩, he, ?_⟩
  -- The free homotopy never leaves `S`. Both sides are the corestrictions to `S` of the maps of
  -- the free homotopy, by definition of `restrictPreimage` and `inclusion`.
  exact ContinuousMap.Homotopic.codRestrict hS ⟨G⟩

/-! ### The vertex slide -/

section Slide

variable {n k : ℕ} {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + k + 1) → ℝ}

/-- Repeating the first vertex {lean}`k` more times maps the part of a distance cut whose broken
geodesics lie in a set {lean}`S` of free loops into the corresponding part of the larger distance
cut, since it does not change the broken geodesics. -/
theorem mapsTo_cyclicDistanceCutRepeatFirstIterate_preimage (hδ : ∀ i, δ i < r)
    (hδ' : ∀ j, δ' j < r) (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (S : Set (MooreFreeLoopSpace M)) :
    MapsTo (cyclicDistanceCutRepeatFirstIterate (X := M) k hδδ')
      (cyclicDistanceCutBrokenGeodesic hr hδ ⁻¹' S)
      (cyclicDistanceCutBrokenGeodesic hr hδ' ⁻¹' S) := fun _ hq ↦ by
  rwa [mem_preimage, cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate]

/-- Sampling the broken geodesics at $`n + k + 1` equally spaced times maps the part of a distance
cut whose broken geodesics lie in a union {lean}`S` of path components of the free loop space into
the corresponding part of the larger distance cut. -/
theorem mapsTo_cyclicDistanceCutSampleBrokenGeodesic_preimage
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hδ : ∀ i, δ i < r) (hδ' : ∀ j, δ' j < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j) :
    MapsTo (cyclicDistanceCutSampleBrokenGeodesic hr hδ (n + k) hm)
      (cyclicDistanceCutBrokenGeodesic hr hδ ⁻¹' S)
      (cyclicDistanceCutBrokenGeodesic hr hδ' ⁻¹' S) := fun _ hq ↦
  -- Composed with `geoⁿ⁺ᵏ`, the vertex slide is a free homotopy starting at `geoⁿ q ∈ S`.
  ((ContinuousMap.Homotopic.refl (cyclicDistanceCutBrokenGeodesic hr hδ')).comp
    (homotopic_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic hr hδ hδδ' hm)).apply_mem
      hS (mapsTo_cyclicDistanceCutRepeatFirstIterate_preimage hr hδ hδ' hδδ' S hq)

/-- *$`\iota^{n+k-1} \circ \cdots \circ \iota^n \simeq \mathrm{ev}_{n+k+1} \circ \mathrm{geo}^n`
over a union of components of the free loop space.* For a union {lean}`S` of path components of the
free loop space and cut-offs as in
{name}`TauCeti.Manifold.homotopic_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic`, below
{lean}`r`, repeating the first vertex {lean}`k` more times and sampling the broken geodesics at
$`n + k + 1` equally spaced times are homotopic maps from the part $`(\operatorname{geo}^n)^{-1}(S)`
of the distance cut with cut-offs {lean}`δ` to the part $`(\operatorname{geo}^{n+k})^{-1}(S)` of the
one with cut-offs {lean}`δ'`. -/
theorem homotopic_mapsToRestrict_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hδ : ∀ i, δ i < r) (hδ' : ∀ j, δ' j < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j) :
    (⟨(mapsTo_cyclicDistanceCutRepeatFirstIterate_preimage hr hδ hδ' hδδ' S).restrict,
        (map_continuous _).restrict _⟩ :
        C(cyclicDistanceCutBrokenGeodesic hr hδ ⁻¹' S,
          cyclicDistanceCutBrokenGeodesic hr hδ' ⁻¹' S)).Homotopic
      ⟨(mapsTo_cyclicDistanceCutSampleBrokenGeodesic_preimage hr hS hδ hδ' hδδ' hm).restrict,
        (map_continuous _).restrict _⟩ :=
  -- The vertex slide on `(geoⁿ)⁻¹(S)` never leaves `(geoⁿ⁺ᵏ)⁻¹(S)`, a union of path components of
  -- the larger cut since `geoⁿ⁺ᵏ` is continuous. Both sides are the corestrictions of the
  -- restrictions to `(geoⁿ)⁻¹(S)` of the two maps, by definition of `MapsTo.restrict`.
  ContinuousMap.Homotopic.codRestrict
    (fun _ hq ↦ (map_continuous _).pathComponent_subset_preimage hS hq)
    ((homotopic_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic hr hδ hδδ' hm).comp
      (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal _)))

end Slide

end TauCeti.Manifold
