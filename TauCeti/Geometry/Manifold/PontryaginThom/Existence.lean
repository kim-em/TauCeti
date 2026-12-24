/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.PontryaginThom.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Framed tubes around framed submanifolds

Let $`f : M \to N` be a smooth embedding of finite-dimensional boundaryless manifolds, with $`N`
Hausdorff and second countable. A *framing* of $`f` is a global trivialization
$`\varphi : \nu \cong M \times P` of its intrinsic normal bundle $`\nu`, linear on fibres, with
model fibre $`P` of the codimension. Composing the inverse of the framing with the tubular
neighbourhood $`\nu \cong W \subseteq N` of
{name}`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset` gives a framed tube
$`M \times P \to N` around $`f` ({forward}`TauCeti.SmoothEmbedding.exists_isFramedTube`), inside any
prescribed open neighbourhood of the image of $`f`. When the framing is smooth, with smooth inverse,
so that it is a diffeomorphism $`\nu \cong M \times P`, the tube is a smooth local diffeomorphism
({forward}`TauCeti.SmoothEmbedding.exists_isFramedTube_isLocalDiffeomorph`): this is the input of
the transversality computations in
{module -checked}`TauCeti.Geometry.Manifold.PontryaginThom.Transverse`.

So every framed embedding of a compact manifold $`M` has a Pontryagin–Thom collapse
{forward_lean}`N → OnePoint P` ({name}`TauCeti.pontryaginThomCollapse`), continuous because $`M` is
compact and $`N` is Hausdorff, with $`M` the preimage of the origin. For a closed ambient manifold
$`N` this is the collapse of a framed submanifold onto the sphere
$`S^k = \operatorname{OnePoint}(\mathbb{R}^k)`. Isotopic tubes and homotopic framings give homotopic
collapses ({name}`TauCeti.pontryaginThomCollapseMap_homotopic`,
{name}`TauCeti.pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopic`).

## Main results

* {forward}`TauCeti.SmoothEmbedding.exists_isFramedTube`: a framed smooth embedding admits a framed
  tube inside any open neighbourhood of its image.
* {forward}`TauCeti.SmoothEmbedding.exists_isFramedTube_isLocalDiffeomorph`: for a smooth framing,
  the tube is moreover a smooth local diffeomorphism.
* {forward}`TauCeti.SmoothEmbedding.exists_pontryaginThomCollapse`: a framed smooth embedding of a
  compact manifold has a continuous collapse onto {forward_lean}`OnePoint P` with the image as the
  preimage of the origin.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia,
  1965, §7.
* M. Hirsch, _Differential Topology_, Chapter 4, Theorem 6.3 (tubular neighbourhoods).
-/

public section

open Bundle Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]

/-- The tube of a framing: the inverse of the framing {lean}`φ` followed by a tubular neighbourhood
$`\Phi : \nu \simeq W` of {lean}`f` inside {lean}`O` is a framed tube around {lean}`f`. -/
private theorem exists_isFramedTube_diffeomorph (f : SmoothEmbedding I J ∞ M N)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (φ : Trivialization P (π P fun x ↦ f.isImmersion.NormalSpace x hn)) [φ.IsLinear ℝ]
    (hφ : φ.baseSet = univ) {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ W : TopologicalSpace.Opens N, (W : Set N) ⊆ O ∧
      ∃ Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W,
        IsFramedTube f fun p ↦ (Φ (φ.toOpenPartialHomeomorph.symm p) : N) := by
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨W, hWO, Φ, hΦ, -⟩ := f.exists_diffeomorph_normalBundle_subset (P := P) hdim hO hfO
  have hbase (x : M) : x ∈ φ.baseSet := hφ ▸ mem_univ x
  have hψ (x : M) :
      φ.toOpenPartialHomeomorph.symm (x, 0) = zeroSection P
          (fun x ↦ f.isImmersion.NormalSpace x hn) x := by
    have h0 : φ.symm x 0 = 0 := by
      rw [← φ.symmₗ_apply (R := ℝ) (hbase x)]
      exact map_zero _
    rw [← φ.mk_symm (hbase x), h0, zeroSection]
  refine ⟨W, hWO, Φ, ⟨?_, fun x ↦ ?_⟩⟩
  · -- With base set `univ`, the framing is a homeomorphism of the whole total space onto `M × P`.
    rw [← φ.coe_toHomeomorphOfBaseSetEqUniv_symm hφ]
    exact W.isOpen.isOpenEmbedding_subtypeVal.comp
      (Φ.toHomeomorph.isOpenEmbedding.comp (φ.toHomeomorphOfBaseSetEqUniv hφ).symm.isOpenEmbedding)
  · simp only [hψ]
    exact hΦ x

/-- *Framed tubes exist.* A smooth embedding $`f : M \to N` whose intrinsic normal bundle is framed
by a global fibrewise linear trivialization {lean}`φ` with fibre {lean}`P` admits a framed tube
$`\tau : M \times P \to N` around {lean}`f` with image inside any prescribed open neighbourhood
{lean}`O` of the image of {lean}`f`. The tube is the inverse of the framing followed by a tubular
neighbourhood of {lean}`f`. -/
theorem exists_isFramedTube (f : SmoothEmbedding I J ∞ M N) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (φ : Trivialization P (π P fun x ↦ f.isImmersion.NormalSpace x hn)) [φ.IsLinear ℝ]
    (hφ : φ.baseSet = univ) {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ range τ ⊆ O := by
  obtain ⟨W, hWO, Φ, hτ⟩ := f.exists_isFramedTube_diffeomorph hn hdim φ hφ hO hfO
  refine ⟨_, hτ, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hWO (Φ _).property

/-- *Smoothly framed tubes are local diffeomorphisms.* If the framing {lean}`φ` of the intrinsic
normal bundle of a smooth embedding $`f : M \to N` is smooth, with smooth inverse, then {lean}`f`
admits a framed tube $`\tau : M \times P \to N` inside any prescribed open neighbourhood {lean}`O`
of the image of {lean}`f` which is moreover a smooth local diffeomorphism. This is the smoothness of
the tube that the transversality computations of the Pontryagin–Thom collapse use. -/
theorem exists_isFramedTube_isLocalDiffeomorph (f : SmoothEmbedding I J ∞ M N)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (φ : Trivialization P (π P fun x ↦ f.isImmersion.NormalSpace x hn)) [φ.IsLinear ℝ]
    (hφ : φ.baseSet = univ)
    (hφs : letI := f.normalSpaceFiberBundle hn hdim
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) ∞ φ)
    (hφs' : letI := f.normalSpaceFiberBundle hn hdim
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) ∞ φ.toOpenPartialHomeomorph.symm)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ τ ∧
      range τ ⊆ O := by
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨W, hWO, Φ, hτ⟩ := f.exists_isFramedTube_diffeomorph hn hdim φ hφ hO hfO
  refine ⟨_, hτ, fun p ↦ ?_, ?_⟩
  · -- With base set `univ`, the smooth framing is a diffeomorphism of the total space onto `M × P`.
    rw [← φ.coe_toDiffeomorphOfBaseSetEqUniv_symm hφ hφs hφs']
    exact (((φ.toDiffeomorphOfBaseSetEqUniv hφ hφs hφs').symm.isLocalDiffeomorph p).comp
      (hg := Φ.isLocalDiffeomorph _)).comp (hg := isLocalDiffeomorph_subtype_val _)
  · rintro _ ⟨p, rfl⟩
    exact hWO (Φ _).property

/-- *The Pontryagin–Thom collapse of a framed submanifold.* A framed smooth embedding {lean}`f` of a
compact manifold has a continuous map $`c` of type {lean}`N → OnePoint P` that sends exactly the
image of {lean}`f` to the origin and every point outside a prescribed open neighbourhood {lean}`O`
of that image to $`\infty`. The statement records only these two properties; the map constructed is
the Pontryagin–Thom collapse of the framed tube given by
{name}`TauCeti.SmoothEmbedding.exists_isFramedTube`, which is the way to access the tube itself. -/
theorem exists_pontryaginThomCollapse [CompactSpace M] (f : SmoothEmbedding I J ∞ M N)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (φ : Trivialization P (π P fun x ↦ f.isImmersion.NormalSpace x hn)) [φ.IsLinear ℝ]
    (hφ : φ.baseSet = univ) {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ c : C(N, OnePoint P), (∀ y, c y = (0 : P) ↔ y ∈ range f) ∧ ∀ y ∉ O, c y = OnePoint.infty := by
  obtain ⟨τ, hτ, hτO⟩ := f.exists_isFramedTube hn hdim φ hφ hO hfO
  refine ⟨pontryaginThomCollapseMap hτ.isOpenEmbedding, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [coe_pontryaginThomCollapseMap]
    exact hτ.pontryaginThomCollapse_eq_zero_iff
  · rw [coe_pontryaginThomCollapseMap]
    exact pontryaginThomCollapse_of_notMem_range fun h ↦ hy (hτO h)

end TauCeti.SmoothEmbedding
