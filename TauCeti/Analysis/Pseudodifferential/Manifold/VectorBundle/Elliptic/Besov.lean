/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalHolder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
import scripts.DocRoles

set_option doc.verso true

/-!
# Besov and Schauder elliptic regularity for pseudodifferential operators between bundles

Let $`M` be a σ-compact manifold modelled on $`\mathbb{R}^n`, for instance a compact one, let $`E`,
$`F` be smooth complex vector bundles over $`M` with finite-dimensional model fibres, and let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order $`m`
({name}`TauCeti.IsSectionClassicalElliptic`), properly supported like every operator of this class.
Its transpose $`T \mapsto T \circ P` ({name}`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`)
acts on the real functionals on the bundle tests of $`F`, for instance on distributional sections of
$`F`. Every such transpose loses at most $`m` orders of local Besov regularity
({name}`TauCeti.BundleTest.IsLocallyMemBesovAt.sectionPseudodifferentialDualCLM`). This file proves
that an elliptic $`P` loses exactly $`m` orders, near every point, for every real $`s` and all
$`1 \le p, q \le \infty`:

* {forward}`TauCeti.IsSectionClassicalElliptic.isLocallyMemBesovAt_of_sectionPseudodifferentialDualCLM`:
  *local Besov elliptic regularity*, if $`T \circ P` is $`B^{s - m}_{p,q}` near $`x`, then $`T` is
  $`B^s_{p,q}` near $`x`. For $`p = q = \infty` this is elliptic regularity on the local
  Hölder–Zygmund spaces $`\mathcal{C}^s`, including negative orders.
* {forward (full := TauCeti.IsSectionClassicalElliptic.isLocallyCkHolderAt_of_sectionPseudodifferentialDualCLM)}`isLocallyCkHolderAt_of_sectionPseudodifferentialDualCLM`,
  in the same namespace: the *local Schauder theorem*, for an integer order $`m = j - k` and
  $`0 < \alpha < 1`, if $`T \circ P` is $`C^{k,\alpha}` near $`x`
  ({name}`TauCeti.BundleTest.IsLocallyCkHolderAt`), then $`T` is $`C^{j,\alpha}` near $`x`. In a
  chart and frames this reads on the components of $`T \circ P` and $`T`
  ({name}`TauCeti.BundleTest.isLocallyCkHolderAt_iff`). With the mapping property, $`T \circ P` is
  $`C^{k,\alpha}` near $`x` exactly when $`T` is $`C^{j,\alpha}` near $`x`
  ({forward (full := TauCeti.IsSectionClassicalElliptic.isLocallyCkHolderAt_sectionPseudodifferentialDualCLM_iff)}`isLocallyCkHolderAt_sectionPseudodifferentialDualCLM_iff`).
* {forward}`TauCeti.SquareChartPartition.memBesov_sectionPseudodifferentialDualCLM_iff`: the global
  form, $`T \circ P \in B^{s - m}_{p,q}(E)` exactly when $`T \in B^s_{p,q}(F)`, for the Besov spaces
  of square chart partitions ({name}`TauCeti.SquareChartPartition.MemBesov`).

No a priori regularity of $`T` is assumed.

## The argument

On a σ-compact manifold $`P` has a parametrix $`Q : \Gamma(F) \to \Gamma(E)` of order $`-m`, with
$`R = P \circ Q - 1` of order $`-\infty`
({name (full := TauCeti.IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators)}`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`).
Transposing $`P \circ Q = 1 + R` gives

$`T = (T \circ P) \circ Q - T \circ R`.

If $`T \circ P` is $`B^{s - m}_{p,q}` near $`x`, then $`(T \circ P) \circ Q` is $`B^s_{p,q}` near
$`x`, since $`Q` has order $`-m`. The transpose $`T \circ R` by an operator of order $`-\infty` is
smooth ({name}`TauCeti.BundleTest.singularSupport_sectionPseudodifferentialDualCLM_eq_empty`), hence
$`B^s_{p,q}` near every point
({name}`TauCeti.BundleTest.isLocallyMemBesovAt_of_notMem_singularSupport`). The Schauder theorem
follows by identifying $`B^{k+\alpha}_{\infty,\infty}` with $`C^{k,\alpha}` near a point
({name}`TauCeti.BundleTest.isLocallyCkHolderAt_iff_isLocallyMemBesovAt`).

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (3.32)–(3.34)
  (the Zygmund spaces and their Hölder identification) and §4 (elliptic regularity from a
  parametrix).
* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §3.2.2 (Besov spaces on manifolds).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM ENNReal NNReal

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

open BundleTest

namespace IsSectionClassicalElliptic

variable {φ : ContDiffBump (0 : CoordinateSpace n)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- *Local Besov elliptic regularity between bundles.* On a σ-compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. If the transpose $`T \circ P` of a functional {lean}`T` on the bundle tests of {lean}`F`
is $`B^{s - m}_{p,q}` near {lean}`x`, then {lean}`T` is $`B^s_{p,q}` near {lean}`x`, for every real
{lean}`s` and $`1 \le p, q \le \infty`. For $`p = q = \infty` this is elliptic regularity on the
local Hölder–Zygmund spaces: $`T \circ P \in \mathcal{C}^{s - m}` near {lean}`x` implies
$`T \in \mathcal{C}^s` near {lean}`x`. -/
theorem isLocallyMemBesovAt_of_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallyMemBesovAt φ (s - m) p q (sectionPseudodifferentialDualCLM P hP T) x) :
    IsLocallyMemBesovAt φ s p q T x := by
  obtain ⟨Q, hQ, hRs, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hRs
  -- Transposing `P ∘ Q = 1 + (P ∘ Q - 1)`.
  rw [eq_sectionPseudodifferentialDualCLM_comp_sub hP hQ hR T]
  refine .sub ?_ (isLocallyMemBesovAt_of_notMem_singularSupport ?_)
  · -- `Q` has order `-m`, so `(T ∘ P) ∘ Q` gains back the `m` orders.
    simpa using h.sectionPseudodifferentialDualCLM hQ
  · -- `P ∘ Q - 1` has order `-∞`, so `T ∘ (P ∘ Q - 1)` is smooth.
    rw [singularSupport_sectionPseudodifferentialDualCLM_eq_empty hR hRs T]
    exact notMem_empty x

/-- *Elliptic operators between bundles shift local Besov regularity exactly.* On a σ-compact
manifold, for an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of
order {lean}`m`, the transpose $`T \circ P` of a functional {lean}`T` on the bundle tests of
{lean}`F` is $`B^{s - m}_{p,q}` near {lean}`x` exactly when {lean}`T` is $`B^s_{p,q}` near
{lean}`x`. -/
theorem isLocallyMemBesovAt_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M} :
    IsLocallyMemBesovAt φ (s - m) p q (sectionPseudodifferentialDualCLM P hP T) x ↔
      IsLocallyMemBesovAt φ s p q T x :=
  ⟨hPe.isLocallyMemBesovAt_of_sectionPseudodifferentialDualCLM hP,
    fun h ↦ h.sectionPseudodifferentialDualCLM hP⟩

/-- *The local Schauder theorem between bundles.* On a σ-compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of integer order
$`m = j - k`, properly supported like every operator of this class. For $`0 < \alpha < 1`, if the
transpose $`T \circ P` of a functional {lean}`T` on the bundle tests of {lean}`F` is $`C^{k,\alpha}`
near {lean}`x`, then {lean}`T` is $`C^{j,\alpha}` near {lean}`x`. In a chart and frames this reads
on the components of $`T \circ P` and {lean}`T`
({name}`TauCeti.BundleTest.isLocallyCkHolderAt_iff`). -/
theorem isLocallyCkHolderAt_of_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {k j : ℕ} (hkj : (k : ℝ) + m = j) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallyCkHolderAt k α (sectionPseudodifferentialDualCLM P hP T) x) :
    IsLocallyCkHolderAt j α T x := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  rw [isLocallyCkHolderAt_iff_isLocallyMemBesovAt φ hα0 hα1] at h ⊢
  refine hPe.isLocallyMemBesovAt_of_sectionPseudodifferentialDualCLM hP ?_
  rwa [show (j + α : ℝ) - m = k + α by linarith]

/-- *Elliptic operators between bundles shift local Hölder regularity exactly.* On a σ-compact
manifold, for an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of
integer order $`m = j - k` and $`0 < \alpha < 1`, the transpose $`T \circ P` of a functional
{lean}`T` on the bundle tests of {lean}`F` is $`C^{k,\alpha}` near {lean}`x` exactly when {lean}`T`
is $`C^{j,\alpha}` near {lean}`x`. -/
theorem isLocallyCkHolderAt_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {k j : ℕ} (hkj : (k : ℝ) + m = j) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M} :
    IsLocallyCkHolderAt k α (sectionPseudodifferentialDualCLM P hP T) x ↔
      IsLocallyCkHolderAt j α T x := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  rw [isLocallyCkHolderAt_iff_isLocallyMemBesovAt φ hα0 hα1,
    isLocallyCkHolderAt_iff_isLocallyMemBesovAt φ hα0 hα1,
    ← hPe.isLocallyMemBesovAt_sectionPseudodifferentialDualCLM_iff hP,
    show (j + α : ℝ) - m = k + α by linarith]

end IsSectionClassicalElliptic

namespace SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  (φ : ContDiffBump (0 : CoordinateSpace n)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Besov elliptic regularity between bundles.* On a σ-compact manifold, let {lean}`A` and
{lean}`B` be square chart partitions of {lean}`F` and {lean}`E`, and let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. The transpose $`T \circ P` of a functional {lean}`T` on the bundle tests of {lean}`F` is
$`B^{s - m}_{p,q}` with respect to {lean}`B` exactly when {lean}`T` is $`B^s_{p,q}` with respect to
{lean}`A`, for every real {lean}`s` and $`1 \le p, q \le \infty`. For $`p = q = \infty` this is
elliptic regularity on the Hölder–Zygmund spaces $`\mathcal{C}^s` of distributional sections. -/
theorem memBesov_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} :
    B.MemBesov φ (s - m) p q (sectionPseudodifferentialDualCLM P hP T) ↔
      A.MemBesov φ s p q T := by
  rw [B.memBesov_iff_forall_isLocallyMemBesovAt φ, A.memBesov_iff_forall_isLocallyMemBesovAt φ]
  exact forall_congr' fun _ ↦ hPe.isLocallyMemBesovAt_sectionPseudodifferentialDualCLM_iff hP

end SquareChartPartition

end TauCeti
