/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrum of an elliptic operator on a vector bundle over a compact manifold

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`E` a smooth complex vector
bundle with finite-dimensional model fibre whose fibres carry Hermitian inner products with
continuous norms. Let $`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of
order $`m > 0`, with realization $`A` in $`L^2(E, \mu)` of domain $`H^m(M; E)`
({name}`TauCeti.sectionChartSobolevRealization`). If the Hermitian metric of $`E` is smooth and $`P`
is elliptic and formally self-adjoint, $`A` is self-adjoint with compact resolvent
({name}`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`).
This file shows that $`L^2(E, \mu)` then has a Hilbert basis of *smooth eigensections* of $`P` with
real eigenvalues, only finitely many of which lie in any bounded set. This is the eigensection
expansion through which functions of such an operator, its powers and its Green operator among them,
act on sections of $`E`.

* *Eigensections are smooth.* If $`P` is elliptic of order $`m > 0` and $`x \in H^s(M; E)` satisfies
  $`P(x) = z x` in $`H^r(M; E)` for some $`z \in \mathbb{C}`, in any Sobolev orders with
  $`r + m \le s`, then $`x` is a smooth section
  ({forward (full := TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul)}`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`). Elliptic regularity on the Sobolev
  scale ({name}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`) turns
  $`x \in H^t(M; E)` into $`P(x) = z x \in H^t(M; E)`, hence $`x \in H^{t + m}(M; E)`; starting from
  $`t = s` this puts $`x` in every $`H^{s + k m}(M; E)`, and an element of every Sobolev space is
  smooth ({name}`TauCeti.mem_range_toSectionChartSobolevSpace_iff`). The operator $`P - z` is not
  used: for a non-integer $`m` it is not a classical operator of order $`m` in general. In
  particular the eigenvectors of $`A` are the classes of smooth eigensections
  ({forward}`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`).
  The same bootstrap applies to a pair of elliptic operators $`P : \Gamma(E) \to \Gamma(F)` and
  $`Q : \Gamma(F) \to \Gamma(E)` of order $`m > 0`: if $`Q(y) = z x` and $`P(x) = z y`, then $`x`
  and $`y` are smooth
  ({forward (full := TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul)}`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`), which gives the single-operator
  statement for $`F = E`, $`Q = P` and $`y = x`. This needs no Hermitian metrics on $`E` and $`F`.
* *The kernel is smooth.* For an elliptic $`Q : \Gamma(E) \to \Gamma(F)` of order $`m \ge 0` between
  two bundles, the kernel of its realization lies in every $`H^s(M; E)`
  ({name (full := TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection)}`ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`), so it consists of smooth sections
  ({forward}`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization`):
  it is the image of the smooth kernel of $`Q`, of the same dimension
  ({forward}`TauCeti.IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevRealization`).
* *The eigenbasis.* A self-adjoint operator with compact resolvent has a Hilbert basis of
  eigenvectors with real eigenvalues
  ({name}`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`). For a
  formally self-adjoint elliptic $`P` of positive order and a smooth Hermitian metric, these
  eigenvectors are smooth eigensections of $`P`
  ({forward}`TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`). For any orthonormal
  family of eigensections, the eigenvalues in a bounded set are finitely many
  ({forward}`TauCeti.northcott_norm_of_orthonormal_contMDiffSection_toLp`), since the compact
  resolvent at a point $`\zeta` multiplies the eigensection for $`\lambda` by
  $`(\zeta - \lambda)^{-1}` and sends an orthonormal family to a relatively compact set. So each
  eigenvalue has finite multiplicity, and the eigenvalues of $`P` form a discrete subset of
  $`\mathbb{C}`
  ({forward}`TauCeti.IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`).

The proofs of {forward}`TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq` and
{forward}`TauCeti.IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul` choose chart
and frame data internally ({name}`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`). For
{forward}`TauCeti.northcott_norm_of_orthonormal_contMDiffSection_toLp`, the caller supplies the data
and assumes that the corresponding realization has compact resolvent. This is the bundle form of
{module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum`, for operators on
functions.

## Main results

* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul)}`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul`
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`, and
  {forward}`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`:
  eigensections of an elliptic operator of positive order in any Sobolev space, and in $`L^2`, are
  smooth.
* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul)}`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul`
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: solutions of $`Q(y) = z x` and
  $`P(x) = z y` for elliptic operators $`P : \Gamma(E) \to \Gamma(F)` and
  $`Q : \Gamma(F) \to \Gamma(E)` of positive order are smooth.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization`:
  the kernel of the realization of an elliptic operator between bundles consists of smooth sections.
* {forward}`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_eq_map`,
  {forward}`TauCeti.IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevRealization`: it is
  the image of the smooth kernel, so it has the dimension of the smooth kernel.
* {forward}`TauCeti.northcott_norm_of_orthonormal_contMDiffSection_toLp`: if the realization has
  compact resolvent, the eigenvalues of an orthonormal family of smooth eigensections lie in a
  bounded set only finitely often.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`: $`L^2(E, \mu)` has a
  Hilbert basis of smooth eigensections of a formally self-adjoint elliptic operator of positive
  order, with real eigenvalues, when the Hermitian metric is smooth.
* {forward}`TauCeti.IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`: a
  formally self-adjoint elliptic operator of positive order on a bundle with smooth Hermitian metric
  has only finitely many eigenvalues in a bounded set.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter I, §8 (the spectrum of an elliptic operator on a compact manifold, Theorem 8.3, and the
  eigenbasis of a self-adjoint elliptic operator, Theorem 8.4).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter III, Theorem 5.8 (the spectral decomposition of a self-adjoint elliptic operator on a
  vector bundle).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

/-! ### Sobolev solutions of coupled eigenvalue equations are smooth -/

section Coupled

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {m : ℝ}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

namespace IsSectionClassicalElliptic

include hψ hρψ hφ hχφ in
/-- If $`x \in H^s(M; E)` and $`y \in H^s(M; F)` satisfy $`P(x) = z y` and $`Q(y) = z x` in
$`H^{s - m}`, for elliptic {lean}`P` and {lean}`Q` of order $`m > 0`, then {lean}`x` and {lean}`y`
lie in every $`H^{s + k m}`. -/
private theorem exists_sectionChartSobolevInclusion_eq_and_eq_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 < m) {s : ℝ} {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s} {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_self s hm.le) y)
    (hy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s (s - m) y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (sub_le_self s hm.le) x) (k : ℕ) :
    ∃ (x' : sectionChartSobolevSpace he ψ t ρ hρ b (s + k * m))
      (y' : sectionChartSobolevSpace he' φ t' χ hχ b' (s + k * m)),
      sectionChartSobolevInclusion he ψ t ρ hρ b
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)) x' = x ∧
        sectionChartSobolevInclusion he' φ t' χ hχ b'
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)) y' = y := by
  induction k with
  | zero =>
    exact ⟨sectionChartSobolevInclusion he ψ t ρ hρ b (by simp) x,
      sectionChartSobolevInclusion he' φ t' χ hχ b' (by simp) y, by simp, by simp⟩
  | succ k ih =>
    -- If `x, y ∈ H^{s + k m}`, then `P x = z y` and `Q y = z x` lie in `H^{s + k m}`, so
    -- `x, y ∈ H^{s + (k + 1) m}` by elliptic regularity for `P` and for `Q`.
    obtain ⟨x', y', hx', hy'⟩ := ih
    have hk : s + (k + 1 : ℕ) * m - m ≤ s + k * m := by push_cast; linarith
    have hsk : s ≤ s + (k + 1 : ℕ) * m :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)
    obtain ⟨x'', hx''⟩ := hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hsk
      (y := sectionChartSobolevInclusion he' φ t' χ hχ b' hk (z • y')) (by rw [hx, ← hy']; simp)
    obtain ⟨y'', hy''⟩ := hQe.exists_sectionChartSobolevInclusion_eq hQ hφ hχφ hψ hρψ hsk
      (y := sectionChartSobolevInclusion he ψ t ρ hρ b hk (z • x')) (by rw [hy, ← hx']; simp)
    exact ⟨x'', y'', hx'', hy''⟩

include hψ hρψ hφ hχφ in
/-- *Coupled eigensections of elliptic operators are smooth.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(F) \to \Gamma(E)` be elliptic classical
pseudodifferential operators of the same order $`m > 0`, and let $`r + m \le s`. If
$`x \in H^s(M; E)` and $`y \in H^s(M; F)` satisfy $`Q(y) = z x` in $`H^r(M; E)` and $`P(x) = z y` in
$`H^r(M; F)` for some $`z \in \mathbb{C}`, then {lean}`x` and {lean}`y` are smooth sections $`u` and
$`v` with $`Q(v) = z u` and $`P(u) = z v`. No Hermitian metrics on {lean}`E` and {lean}`F` are
needed. For $`F = E`, $`Q = P` and $`y = x` these are the eigensections of {lean}`P`
({forward}`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul`). -/
theorem exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s} {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hQy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s r y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith) x)
    (hPx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s r x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith) y) :
    ∃ u v, Q v = z • u ∧ P u = z • v ∧ toSectionChartSobolevSpace he ψ t ρ hρ b s u = x ∧
      toSectionChartSobolevSpace he' φ t' χ hχ b' s v = y := by
  -- Both equations already hold in Sobolev order `s - m`.
  have hx := sectionChartSobolevExtension_sub_eq_smul_of_eq_smul hP hψ hρψ hm.le hrs hPx
  have hy := sectionChartSobolevExtension_sub_eq_smul_of_eq_smul hQ hφ hχφ hm.le hrs hQy
  -- `x` and `y` lie in every `H^{s + k m}`.
  have hxyk := exists_sectionChartSobolevInclusion_eq_and_eq_of_eq_smul he ψ t ρ hρ b hψ hρψ he' φ
    t' χ hχ b' hφ hχφ hP hPe hQ hQe hm hx hy
  -- So `x` and `y` lie in every Sobolev space, hence are smooth.
  have hka {a : ℝ} : ∃ k : ℕ, a ≤ s + k * m := by
    obtain ⟨k, hk⟩ := exists_nat_ge ((a - s) / m)
    exact ⟨k, by rw [div_le_iff₀ hm] at hk; linarith⟩
  obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 fun a _ ↦ by
    obtain ⟨k, hk⟩ := hka (a := a)
    obtain ⟨x', -, rfl, -⟩ := hxyk k
    exact ⟨sectionChartSobolevInclusion he ψ t ρ hρ b hk x',
      sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply ..⟩
  obtain ⟨v, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hφ hχφ y).2 fun a _ ↦ by
    obtain ⟨k, hk⟩ := hka (a := a)
    obtain ⟨-, y', -, rfl⟩ := hxyk k
    exact ⟨sectionChartSobolevInclusion he' φ t' χ hχ b' hk y',
      sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply ..⟩
  refine ⟨u, v, toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ (s - m) ?_,
    toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m) ?_, rfl, rfl⟩
  · rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t') (hρ := hχ)
      (b := b') (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) hQ hφ hχφ le_rfl, hy,
      map_smul]
    simp
  · rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t) (hρ := hρ)
      (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ le_rfl, hx,
      map_smul]
    simp

end IsSectionClassicalElliptic

end Coupled

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-! ### Smoothness of eigensections -/

namespace IsSectionClassicalElliptic

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E] in
include hψ hρψ in
/-- *Eigensections of an elliptic operator are smooth.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(E)` be an elliptic classical pseudodifferential operator of order
$`m > 0`, and let $`r + m \le s`. If $`x \in H^s(M; E)` satisfies $`P(x) = z x` in $`H^r(M; E)` for
some $`z \in \mathbb{C}`, then {lean}`x` is a smooth section $`u` with $`P(u) = z u`. -/
theorem exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P s r x =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith) x) :
    ∃ u, P u = z • u ∧ toSectionChartSobolevSpace he ψ t ρ hρ b s u = x := by
  obtain ⟨u, v, -, hPu, hu, hv⟩ :=
    hPe.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul he
      ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hP hP hPe hm hrs hx hx
  obtain rfl := toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ s (hv.trans hu.symm)
  exact ⟨v, hPu, hu⟩

end IsSectionClassicalElliptic

/-- *Eigenvectors of the realization are smooth eigensections.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(E)` be an elliptic classical pseudodifferential operator of order
$`m > 0`. If an element {lean}`f` of the domain of its realization in $`L^2(E, \mu)` satisfies
$`P(f) = z f`, then {lean}`f` is the class of a smooth section $`u` with $`P(u) = z u`. -/
theorem IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {z : ℂ}
    {f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).domain}
    (hf : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le f =
      z • (f : LpSection ℂ V E 2 μ)) :
    ∃ u, P u = z • u ∧ ContMDiffSection.toLp 2 μ u = f := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ P hm.le).1 f.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le hx,
    ← hx, sectionChartSobolevToLpSection_apply, ← map_smul] at hf
  obtain ⟨u, hPu, rfl⟩ :=
    hPe.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul he ψ t ρ hρ b
      hψ hρψ hP hm (zero_add m).le
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective hf)
  exact ⟨u, hPu, by rw [← hx, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]⟩

/-! ### Smoothness of the kernel -/

section Kernel

/-- *The kernel of the realization consists of smooth sections.* On a compact manifold, let
$`Q : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
$`m \ge 0`. Every element of the kernel of its realization from $`L^2(E, \mu)` to $`L^2(F, \mu)` is
the class of a smooth section of {lean}`E`. -/
theorem IsSectionClassicalElliptic.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) {f : LpSection ℂ V E 2 μ}
    (hf : f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q
      hm).ker) :
    ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f :=
  (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ
    f).2 fun _ hs ↦
      hQe.ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection hμ he ψ t
        ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hQ hs hf

/-- *The kernel of the realization is the smooth kernel.* On a compact manifold, let
$`Q : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
$`m \ge 0`. The kernel of its realization from $`L^2(E, \mu)` to $`L^2(F, \mu)` is the image in
$`L^2(E, \mu)` of the space of smooth solutions of $`Q(u) = 0`. -/
theorem IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_eq_map
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm).ker =
      (LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  ext f
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hQe.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization hμ he ψ t ρ
      hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hQ hm hf
    obtain ⟨y, hy, hTy⟩ := LinearPMap.mem_ker_iff.1 hf
    refine ⟨u, ContMDiffSection.toLp_injective (p := 2) (μ := μ) ?_, rfl⟩
    rw [map_zero, ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
      hχφ Q hm hQ u, ← hTy]
    exact congrArg _ (Subtype.ext hy)
  · rintro ⟨u, hu, rfl⟩
    refine LinearPMap.mem_ker_iff.2 ⟨⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ
      t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm u⟩, rfl, ?_⟩
    rw [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm hQ
      u, LinearMap.mem_ker.1 hu, map_zero]

/-- *The kernel of the realization has the dimension of the smooth kernel.* On a compact manifold,
the kernel of the realization in $`L^2` of an elliptic classical pseudodifferential operator
$`Q : \Gamma(E) \to \Gamma(F)` of order $`m \ge 0` has the dimension of the space of smooth
solutions of $`Q(u) = 0`. -/
theorem IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevRealization
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) :
    Module.finrank ℂ
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm).ker =
      Module.finrank ℂ (LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [hQe.ker_sectionChartSobolevRealization_eq_map hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
    hQ hm]
  exact (Submodule.equivMapOfInjective _ (ContMDiffSection.toLp_injective 2 μ) _).finrank_eq.symm

end Kernel

/-! ### The eigenbasis -/

/-- *The eigenvalues of orthonormal eigensections are discrete.* If the realization in
$`L^2(E, \mu)` of a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(E)` of order
$`m \ge 0` has compact resolvent, for instance if the Hermitian metric of {lean}`E` is smooth and
{lean}`P` is formally self-adjoint and elliptic of positive order
({name}`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`),
then for any smooth sections $`u_k` orthonormal in $`L^2(E, \mu)` with $`P(u_k) = \lambda_k u_k`,
only finitely many of the $`\lambda_k` lie in any bounded set. -/
theorem northcott_norm_of_orthonormal_contMDiffSection_toLp (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent) {κ' : Type*}
    {u : κ' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : Orthonormal ℂ fun k ↦ ContMDiffSection.toLp 2 μ (u k)) {lam : κ' → ℂ}
    (hPu : ∀ k, P (u k) = lam k • u k) :
    Northcott fun k ↦ ‖lam k‖ :=
  h.northcott_norm_of_orthonormal hu
    (exists_mem_domain_sectionChartSobolevRealization_eq_smul (u := u)
      (fun k ↦ ⟨rfl, hPu k⟩) hP)

include hμ in
/-- Chart and frame data of {lean}`E` in which the realization of a formally self-adjoint elliptic
operator of positive order is self-adjoint with compact resolvent. -/
private theorem IsSectionClassicalElliptic.exists_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∃ (N : ℕ) (c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
      (t : Fin N → Trivialization V (π V E)) (_ : ∀ i, MemTrivializationAtlas (t i))
      (ρ : Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
      (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
      (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((c i).symm y) = 1),
      let b := Module.finBasis ℂ V
      IsSelfAdjoint (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ P
          hm.le) ∧
        (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ P
          hm.le).HasCompactResolvent := by
  obtain ⟨N, x, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  exact ⟨N, _, hc, ψ, fun i ↦ trivializationAt V E (x i), fun _ ↦ inferInstance, ρ, hρ, hψ, hρψ,
    hPe.isSelfAdjoint_sectionChartSobolevRealization hμ hc ψ _ ρ hρ _ hψ hρψ hm.le hE hP hPP,
    hPe.hasCompactResolvent_sectionChartSobolevRealization hμ hc ψ _ ρ hρ _ hψ hρψ hE hP hm hPP⟩

include hμ in
/-- *The eigensection basis of a self-adjoint elliptic operator.* On a compact manifold modelled on
$`\mathbb{R}^n`, with a finite measure {lean}`μ` that has a smooth positive density, let {lean}`E`
be a bundle with a smooth Hermitian metric and $`P : \Gamma(E) \to \Gamma(E)` a formally
self-adjoint elliptic classical pseudodifferential operator of order $`m > 0`. Then $`L^2(E, \mu)`
has a Hilbert basis consisting of the classes of smooth sections $`u_k` with
$`P(u_k) = \lambda_k u_k` for real numbers $`\lambda_k`, and only finitely many of the $`\lambda_k`
lie in any bounded set. -/
theorem IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∃ (κ : Type) (B : HilbertBasis κ ℂ (LpSection ℂ V E 2 μ))
      (u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (lam : κ → ℝ),
      (∀ k, B k = ContMDiffSection.toLp 2 μ (u k) ∧ P (u k) = (lam k : ℂ) • u k) ∧
        Northcott fun k ↦ |lam k| := by
  -- Chart and frame data of `E`, defining the realization of `P` in `L²(E, μ)`.
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, hA, hK⟩ :=
    hPe.exists_sectionChartSobolevRealization hμ hE hP hm hPP
  -- Its eigenbasis consists of smooth eigensections.
  obtain ⟨κ, B, lam, hB⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hK
  choose hBk hBP using hB
  choose u hPu hu using fun k ↦
    hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul hμ hc ψ t ρ hρ _ hψ hρψ hP hm
      (f := ⟨B k, hBk k⟩) (hBP k)
  have huB : (fun k ↦ ContMDiffSection.toLp 2 μ (u k)) = B := funext hu
  refine ⟨κ, B, u, lam, fun k ↦ ⟨(hu k).symm, hPu k⟩, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    northcott_norm_of_orthonormal_contMDiffSection_toLp hμ hc ψ t ρ hρ _ hψ hρψ hm.le hP hK
      (huB ▸ B.orthonormal) hPu

include hμ in
/-- *The eigenvalues of a self-adjoint elliptic operator are discrete.* On a compact manifold
modelled on $`\mathbb{R}^n`, with a finite measure {lean}`μ` that has a smooth positive density, let
{lean}`E` be a bundle with a smooth Hermitian metric and $`P : \Gamma(E) \to \Gamma(E)` a formally
self-adjoint elliptic classical pseudodifferential operator of order $`m > 0`. Then a bounded set
$`s \subseteq \mathbb{C}` contains only finitely many eigenvalues of {lean}`P`, the $`z` with
$`P(u) = z u` for some nonzero smooth section $`u`. -/
theorem IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) {s : Set ℂ}
    (hs : Bornology.IsBounded s) :
    (s ∩ {z | ∃ u, u ≠ 0 ∧ P u = z • u}).Finite := by
  -- Chart and frame data of `E`, defining the realization of `P` in `L²(E, μ)`.
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, hA, -⟩ :=
    hPe.exists_sectionChartSobolevRealization hμ hE hP hm hPP
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Its spectrum is discrete, and contains every eigenvalue of `P`.
  refine (finite_inter_spectrum_sectionChartSobolevRealization hμ hc ψ t ρ hρ _ hψ hρψ P hm
    ⟨_, hA.I_mem_continuousResolventSet⟩ hs).subset ?_
  rintro z ⟨hzs, u, hu, hPu⟩
  refine ⟨hzs, (LinearPMap.mem_spectrum_iff _ z).2 fun hz ↦
    hu (ContMDiffSection.toLp_injective (p := 2) (μ := μ) ?_)⟩
  have h := LinearPMap.eq_zero_of_apply_eq_smul hz
    ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ hc ψ t ρ hρ _ hψ hρψ hc ψ t ρ hρ _ hψ hρψ
      P hm.le u⟩
    (sectionChartSobolevRealization_toLp_of_eq_smul hμ hc ψ t ρ hρ _ hψ hρψ hm.le hP hPu)
  rw [map_zero]
  simpa using congrArg Subtype.val h

end TauCeti
