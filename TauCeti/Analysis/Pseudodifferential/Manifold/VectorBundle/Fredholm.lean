/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Regularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Fredholm.OrthogonalSplitting
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic operators between vector bundles on a compact manifold are Fredholm

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector
bundles over $`M` with finite-dimensional model fibres $`V` and $`W`, and let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`) that is elliptic
({name}`TauCeti.IsSectionClassicalElliptic`): its principal symbol
$`\sigma_m(P)(x, \xi) : E_x \to F_x` is bijective at every nonzero covector. Read the Sobolev spaces
$`H^s(M; E)` and $`H^s(M; F)` through chart and frame data whose chart cutoffs add up to $`1`
({name}`TauCeti.sectionChartSobolevSpace`). This file proves that for every real $`s` the extension
of $`P` to a bounded operator $`H^s(M; E) \to H^{s - m}(M; F)`
({name}`TauCeti.sectionChartSobolevExtension`) is a *Fredholm operator*
({forward}`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`): its kernel
is finite-dimensional, its range is closed and of finite codimension. This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm")}`TauCeti.IsClassicalElliptic.isFredholm_chartSobolevExtension`;
the integer index of $`P` it defines does not depend on $`s` nor on the chart and frame data.

*Fredholm property.* By Atkinson's criterion
({name}`ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one`) it suffices to invert the
extension of $`P` up to compact operators on both sides. An elliptic $`P` has a parametrix: an
operator $`Q : \Gamma(F) \to \Gamma(E)` of order $`-m` with $`P \circ Q - 1` and $`Q \circ P - 1` of
every negative order
({name (full := TauCeti.IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators)}`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`).
The extension of $`Q` to $`H^{s - m}(M; F) \to H^s(M; E)` inverts that of $`P` up to the extensions
of these remainders, which gain orders and are therefore compact by Rellich's theorem
({forward}`TauCeti.isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem`).

*The estimate on the kernel-orthogonal complement.* For any injective continuous linear map $`\iota`
from $`H^s(M; E)` into a Hilbert space, such as the identity, there is $`C > 0` with
$`\|u\|_{H^s} \le C \|P u\|_{H^{s - m}}` for every $`u` such that $`\iota u` is orthogonal to the
image under $`\iota` of the kernel
({forward}`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension`).
This holds for every operator with closed range and finite-dimensional kernel
({name}`ContinuousLinearMap.exists_norm_le_mul_norm_of_forall_inner_eq_zero`).

*Independence of the Sobolev order.* Let $`s \le u`. The same parametrix, now inverting $`P` modulo
an operator $`R = Q \circ P - 1` of order $`-N` with $`u \le s + N`, gives elliptic regularity on
the Sobolev scale: if $`x \in H^s(M; E)` and $`P x \in H^{u - m}(M; F)`, then $`x = Q(P x) - R x`
lies in $`H^u(M; E)`
({forward}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`). The
inclusions $`H^u \subseteq H^s` are injective with dense range and intertwine the two extensions of
$`P`, so the abstract comparison {name}`ContinuousLinearMap.IsFredholm.index_eq_of_regularity`
applies: the inclusion identifies the kernels, the ranges correspond, and the index does not depend
on $`s`. A solution $`x \in H^s(M; E)` of $`P x = f` for a smooth section $`f` lies in every
$`H^u(M; E)`, so it is a smooth section ({name}`TauCeti.mem_range_toSectionChartSobolevSpace_iff`,
{forward}`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq`).

*Independence of the chart and frame data.* The Sobolev spaces of two families of data are
isomorphic through {name}`TauCeti.sectionChartSobolevSpaceCongr`, which transports one extension of
$`P` to the other, so the index does not depend on the data either.

*The index on smooth sections.* The same comparison applies to $`P` acting on the smooth sections
themselves, included in $`H^s(M; E)` and $`H^{s - m}(M; F)` with dense range: the inclusion of the
smooth sections of $`F` identifies the cokernel $`\Gamma(F) / P \Gamma(E)` of $`P` on smooth
sections with the cokernel of its extension
({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv`), which is therefore
finite-dimensional ({forward}`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker`), and the
index of the extension is the index $`\dim \ker P - \dim (\Gamma(F) / P \Gamma(E))` of $`P` on
smooth sections
({forward}`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index`), which
involves neither $`s` nor the chart and frame data. In particular the extension is bijective exactly
when $`P` is bijective on smooth sections
({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_iff`).

## Main results

* {forward}`TauCeti.isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem`: a
  parametrix inverts the extension of an operator up to a compact operator.
* {forward}`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`: an elliptic
  classical pseudodifferential operator of order $`m` between bundles on a compact manifold is
  Fredholm from $`H^s(M; E)` to $`H^{s - m}(M; F)`, for every real $`s`.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension`:
  the elliptic estimate without lower-order term on the complement of the kernel.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add`:
  the elliptic estimate $`\|x\|_{H^s} \le C (\|P x\|_{H^{s - m}} + \|x\|_{H^r})` for $`r \le s`.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`: elliptic
  regularity, if $`x \in H^s(M; E)` and $`P x \in H^{u - m}(M; F)` for $`s \le u`, then
  $`x \in H^u(M; E)`.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq`: if
  $`x \in H^s(M; E)` and $`P x` is a smooth section $`f`, then $`x` is a smooth solution of
  $`P u = f`.
* {forward}`TauCeti.IsSectionClassicalElliptic.map_ker_sectionChartSobolevExtension`,
  {forward}`TauCeti.IsSectionClassicalElliptic.comap_range_sectionChartSobolevExtension`: the kernel
  and the range of $`P` do not depend on the Sobolev order.
* {forward}`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq`: the index of
  $`P : H^s(M; E) \to H^{s - m}(M; F)` does not depend on $`s`.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_of_bijective`:
  if $`P : H^s(M; E) \to H^{s - m}(M; F)` is bijective for one $`s`, it is bijective for every $`s`,
  and then so is every power of an operator $`\Gamma(E) \to \Gamma(E)`
  ({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective_of_bijective`).
* {forward}`TauCeti.index_sectionChartSobolevExtension_congr_eq_of_mem`: the index of the extension
  of a classical pseudodifferential operator does not depend on the chart and frame data.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv`: the cokernel of $`P`
  on smooth sections is the cokernel of its extension.
* {forward}`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker`: the cokernel of $`P` on
  smooth sections is finite-dimensional.
* {forward}`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index`: the
  index of the extension of $`P` is the index of $`P` on smooth sections.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_iff`: the
  extension of $`P` is bijective exactly when $`P` is bijective on smooth sections.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the Fredholm property from a two-sided parametrix, and the
  independence of the index from the Sobolev order).
* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §§4 and 8.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  Theorem 19.2.1.
-/

public section

noncomputable section

open Bundle TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- *A parametrix inverts the extension up to a compact operator.* Let
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(F) \to \Gamma(E)` be classical pseudodifferential
operators of orders {lean}`m` and {lean}`m'` with $`Q \circ P - 1` of negative order {lean}`r`. If
{lean}`P` extends to $`H^s(M; E) \to H^q(M; F)` and {lean}`Q` to $`H^q(M; F) \to H^s(M; E)`, that is
$`q \le s - m` and $`s \le q - m'`, then the composite of the extensions differs from the identity
of $`H^s(M; E)` by a compact operator: it is the extension of $`Q \circ P - 1`, which gains
$`-r > 0` orders. -/
theorem isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem {m' r : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators r) (hr : r < 0)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m)
    (hs : s ≤ q - m') :
    IsCompactOperator (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q q s ∘L
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - 1 :
        sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s) :=
    by
  rw [← sectionChartSobolevExtension_comp_sub_id_of_mem hP hQ hψ hρψ hφ hχφ hq hs]
  exact isCompactOperator_sectionChartSobolevExtension_of_mem hQP hψ hρψ (by linarith)

/-- *Elliptic operators between bundles are Fredholm.* On a compact manifold, an elliptic classical
pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` extends, for every
real {lean}`s`, to a Fredholm operator $`H^s(M; E) \to H^{s - m}(M; F)` between the Sobolev spaces
of any chart and frame data for {lean}`E` and {lean}`F` whose chart cutoffs add up to $`1`. -/
theorem IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).IsFredholm := by
  -- A parametrix `Q` of order `-m`, inverting `P` modulo operators of order `-1`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have h1 : -((1 : ℕ) : ℝ) < 0 := by norm_num
  exact .of_isCompactOperator_comp_sub_one
    (isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem hP hQ (hN 1).2 h1 hψ hρψ
      hφ hχφ le_rfl (by linarith))
    (isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem hQ hP (hN 1).1 h1 hφ hχφ
      hψ hρψ (by linarith) le_rfl)

/-- *The elliptic estimate on the kernel-orthogonal complement.* Let $`P : \Gamma(E) \to \Gamma(F)`
be an elliptic classical pseudodifferential operator of order {lean}`m` on a compact manifold,
$`L : H^s(M; E) \to H^{s - m}(M; F)` its extension, and {lean}`ι` an injective continuous linear map
from $`H^s(M; E)` into a Hilbert space, such as the identity. There is $`C > 0` with
$`\|u\|_{H^s} \le C \|L u\|_{H^{s - m}}` for every $`u \in H^s(M; E)` such that $`\iota u` is
orthogonal to $`\iota k` for every $`k` in the kernel of $`L`. -/
theorem IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension
    [CompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] H} (hι : Function.Injective ι) :
    ∃ C > 0, ∀ u, (∀ k ∈ (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
        (s - m)).ker, ⟪ι u, ι k⟫_ℂ = 0) →
      ‖u‖ ≤ C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) u‖ :=
  have hL := hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  have := hL.finite_ker
  ContinuousLinearMap.exists_norm_le_mul_norm_of_forall_inner_eq_zero hι hL.isClosed_range

/-- *The elliptic estimate.* On a compact manifold, let $`P : \Gamma(E) \to \Gamma(F)` be an
elliptic classical pseudodifferential operator of order {lean}`m` and $`r \le s`. There is a
constant $`C` with $`\|x\|_{H^s} \le C (\|P x\|_{H^{s - m}} + \|x\|_{H^r})` for every
$`x \in H^s(M; E)`. -/
theorem IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add
    [CompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s r : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b s, ‖x‖ ≤
      C * (‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x‖ +
        ‖sectionChartSobolevInclusion he ψ t ρ hρ b hrs x‖) := by
  -- A parametrix `Q` of order `-m` with `R = Q ∘ P - 1` of order `-N`, where `s ≤ r + N`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hR := (hN ⌈s - r⌉₊).2
  have hNs : s ≤ r - -(⌈s - r⌉₊ : ℝ) := by linarith [Nat.le_ceil (s - r)]
  set A := sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q (s - m) s
  set B := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (Q ∘ₗ P - LinearMap.id) r s
  -- `x = Q (P x) - R x`, where `R x` only depends on the image of `x` in `H^r(M; E)`.
  have hx (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
      x = A (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x) -
        B (sectionChartSobolevInclusion he ψ t ρ hρ b hrs x) := by
    have hB := sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he)
      (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (t := t) (hρ := hρ) (b := b) hR hψ hρψ hrs
      (le_refl s) hNs (by linarith)
    rw [sectionChartSobolevInclusion_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      sectionChartSobolevExtension_comp_sub_id_of_mem (t := t) (hρ := hρ) (b := b) (t' := t')
        (hχ := hχ) (b' := b') hP hQ hψ hρψ hφ hχφ le_rfl (by linarith)] at hB
    have := DFunLike.congr_fun hB x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] at this
    rw [this, sub_sub_cancel]
  refine ⟨max ‖A‖ ‖B‖, fun x ↦ ?_⟩
  conv_lhs => rw [hx x]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add]
  gcongr
  · exact (A.le_opNorm _).trans (by gcongr; exact le_max_left _ _)
  · exact (B.le_opNorm _).trans (by gcongr; exact le_max_right _ _)

/-! ### Independence of the Sobolev order and of the chart and frame data -/

/-- *Elliptic regularity on the Sobolev scale.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, and let $`s \le u`. If $`x \in H^s(M; E)` and the extension of {lean}`P` maps {lean}`x`
into $`H^{u - m}(M; F) \subseteq H^{s - m}(M; F)`, then {lean}`x` lies in
$`H^u(M; E) \subseteq H^s(M; E)`. -/
theorem IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u)
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    {y : sectionChartSobolevSpace he' φ t' χ hχ b' (u - m)}
    (hxy : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x =
      sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith : s - m ≤ u - m) y) :
    ∃ x', sectionChartSobolevInclusion he ψ t ρ hρ b hsu x' = x := by
  -- A parametrix `Q` of order `-m` with `R = Q ∘ P - 1` of order `-N`, where `u ≤ s + N`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hR := (hN ⌈u - s⌉₊).2
  have hNu : u ≤ s - -(⌈u - s⌉₊ : ℝ) := by linarith [Nat.le_ceil (u - s)]
  -- Then `x = Q (P x) - R x`, where `Q (P x) = Q y` and `R x` both lie in `H^u(M; E)`.
  refine ⟨sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q (u - m) u y -
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (Q ∘ₗ P - LinearMap.id) s u x, ?_⟩
  -- Included into `H^s(M; E)`, `Q y` is `Q (P x)` and `R x` is the extension of `R` to `H^s`.
  have hQy : sectionChartSobolevInclusion he ψ t ρ hρ b hsu
      (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q (u - m) u y) =
        sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q (s - m) s
          (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x) := by
    rw [hxy, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hQ hφ hχφ
        (by linarith) hsu (by linarith) (by linarith)]
  have hRx : sectionChartSobolevInclusion he ψ t ρ hρ b hsu
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (Q ∘ₗ P - LinearMap.id) s u x) =
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (Q ∘ₗ P - LinearMap.id) s s x := by
    have h := sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he)
      (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (t := t) (hρ := hρ) (b := b) hR hψ hρψ (le_refl s)
      hsu (by linarith) hNu
    simpa using (DFunLike.congr_fun h x).symm
  rw [map_sub, hQy, hRx, sectionChartSobolevExtension_comp_sub_id_of_mem (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hP hQ hψ hρψ hφ hχφ le_rfl (by linarith)]
  simp

/-- *Elliptic regularity on the Sobolev scale, with the orders given by equations.* On a compact
manifold, let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of
order {lean}`m`. If the extension of {lean}`P` maps $`x \in H^s(M; E)` into
$`H^q(M; F) \subseteq H^r(M; F)`, where $`r + m = s` and $`q + m = u`, then {lean}`x` lies in
$`H^u(M; E)`. This is
{name}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq` for orders
{lean}`r` and {lean}`q` that are equal to $`s - m` and $`u - m` but not definitionally so. -/
theorem IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq_of_add_eq
    [CompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {r s q u : ℝ} (hrs : r + m = s)
    (hqu : q + m = u) (hrq : r ≤ q) {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    {z : sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hxz : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s r x =
      sectionChartSobolevInclusion he' φ t' χ hχ b' hrq z) :
    ∃ x' : sectionChartSobolevSpace he ψ t ρ hρ b u,
      sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith) x' = x := by
  obtain rfl : r = s - m := by linarith
  obtain rfl : q = u - m := by linarith
  exact hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ _ hxz

/-- *The kernel of an elliptic operator does not depend on the Sobolev order.* On a compact
manifold, let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of
order {lean}`m`, and let $`s \le u`. The inclusion $`H^u(M; E) \subseteq H^s(M; E)` maps the kernel
of the extension $`H^u(M; E) \to H^{u - m}(M; F)` of {lean}`P` onto the kernel of its extension
$`H^s(M; E) \to H^{s - m}(M; F)`. -/
theorem IsSectionClassicalElliptic.map_ker_sectionChartSobolevExtension [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u) :
    (LinearMap.ker (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P u
        (u - m)).toLinearMap).map (sectionChartSobolevInclusion he ψ t ρ hρ b hsu).toLinearMap =
      LinearMap.ker
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hP hψ
      hρψ hsu (by linarith : s - m ≤ u - m) le_rfl le_rfl))
    (sectionChartSobolevInclusion_injective he' φ t' χ hχ b' _)
    fun _ _ h ↦ hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hsu h

/-- *Sobolev solutions of $`P u = f` are smooth for smooth {lean}`f`.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. If $`x \in H^s(M; E)` and $`P x` is a smooth section {lean}`f` of {lean}`F`, then
{lean}`x` is a smooth section $`u` of {lean}`E` with $`P u = f`. -/
theorem IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s : ℝ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s} {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) f) :
    ∃ u, toSectionChartSobolevSpace he ψ t ρ hρ b s u = x ∧ P u = f := by
  have hT := sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ (le_refl (s - m))
  -- `P x = f` lies in every `H^{a - m}(M; F)`, so `x` lies in every `H^a(M; E)` and is smooth.
  obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 fun a ha ↦
    hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ ha
      (y := toSectionChartSobolevSpace he' φ t' χ hχ b' (a - m) f)
      (by rw [LinearMap.rangeClosureMap_toRangeClosure]; exact hx)
  exact ⟨u, rfl, toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m)
    ((hT u).symm.trans hx)⟩

/-- *Solvability does not depend on the Sobolev order.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, and let $`s \le u`. An element $`y` of $`H^{u - m}(M; F)` is $`P x` for some
$`x \in H^u(M; E)` exactly when it is $`P x` for some $`x \in H^s(M; E)`. -/
theorem IsSectionClassicalElliptic.comap_range_sectionChartSobolevExtension [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u) :
    (LinearMap.range (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
        (s - m)).toLinearMap).comap
        (sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith : s - m ≤ u - m)).toLinearMap =
      LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P u (u - m)).toLinearMap :=
  LinearMap.comap_range_eq_range_of_regularity
    (DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hP hψ
      hρψ hsu (by linarith : s - m ≤ u - m) le_rfl le_rfl))
    (sectionChartSobolevInclusion_injective he' φ t' χ hχ b' _)
    fun _ _ h ↦ hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hsu h

/-- *The index of an elliptic operator between bundles does not depend on the Sobolev order.* On a
compact manifold, the extensions $`H^s(M; E) \to H^{s - m}(M; F)` and
$`H^u(M; E) \to H^{u - m}(M; F)` of an elliptic classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` have the same index, for all real {lean}`s` and
{lean}`u`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s u : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P u (u - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  wlog hsu : s ≤ u generalizing s u
  · exact (this u s (le_of_not_ge hsu)).symm
  exact (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).index_eq_of_regularity
    (DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hP hψ
      hρψ hsu (by linarith : s - m ≤ u - m) le_rfl le_rfl))
    (sectionChartSobolevInclusion_injective he ψ t ρ hρ b hsu)
    (sectionChartSobolevInclusion_injective he' φ t' χ hχ b' _)
    (LinearMap.denseRange_rangeClosureMap (piMap_inclusion_sectionChartReading he' φ t' χ hχ b' _))
    fun _ _ h ↦ hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hsu h

/-- *Invertibility does not depend on the Sobolev order.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. If its extension $`H^s(M; E) \to H^{s - m}(M; F)` is bijective for one real {lean}`s`,
then so is its extension $`H^u(M; E) \to H^{u - m}(M; F)` for every real {lean}`u`: the kernels at
the two orders correspond through an inclusion, and the two extensions have the same index. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_of_bijective
    [CompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s : ℝ}
    (hb : Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m))) (u : ℝ) :
    Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P u (u - m)) := by
  have := (hPe.isFredholm_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ u).finite_coker
  refine ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _ ?_ ?_
  · have hs : LinearMap.ker
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap =
          ⊥ :=
      LinearMap.ker_eq_bot.2 hb.1
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]
    rcases le_total s u with hsu | hus
    · rw [← hPe.map_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ hsu] at hs
      exact Submodule.map_injective_of_injective
        (sectionChartSobolevInclusion_injective he ψ t ρ hρ b hsu)
        (hs.trans (Submodule.map_bot _).symm)
    · rw [← hPe.map_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ hus, hs, Submodule.map_bot]
  · rw [hPe.index_sectionChartSobolevExtension_eq hP hψ hρψ hφ hχφ s u]
    exact ContinuousLinearMap.index_eq_zero_of_bijective _ hb

/-- *Powers of an invertible elliptic operator are invertible on the Sobolev scale.* On a compact
manifold, let $`T : \Gamma(E) \to \Gamma(E)` be an elliptic classical pseudodifferential operator of
order {lean}`m` whose extension $`H^s(M; E) \to H^{s - m}(M; E)` is bijective for one real
{lean}`s`. Then for every $`k : \mathbb{N}` and every real {lean}`u` the extension of $`T^k` to
$`H^u(M; E) \to H^{u - k m}(M; E)` is bijective: it is the composite of the extensions of {lean}`T`
to $`H^{u - j m}(M; E) \to H^{u - (j + 1) m}(M; E)` for $`j < k`, each bijective
({name}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_of_bijective`). -/
theorem IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective_of_bijective
    [CompactSpace M]
    {T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : T ∈ sectionClassicalPseudodifferentialOperators m) (hTe : IsSectionClassicalElliptic m T)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s : ℝ}
    (hTb : Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b T s (s - m)))
    (k : ℕ) (u : ℝ) :
    Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (T ^ k) u (u - k * m)) := by
  -- The target order is a variable so that it can be matched after each step.
  suffices key : ∀ (k : ℕ) (u r : ℝ), r = u - k * m → Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (T ^ k) u r) from key k u _ rfl
  intro k
  induction k with
  | zero =>
    rintro u r hr
    obtain rfl : r = u := by simpa using hr
    have h1 : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (T ^ 0) r r = 1 := by
      rw [pow_zero, Module.End.one_eq_id]
      exact sectionChartSobolevExtension_id_self
    rw [h1]
    exact Function.bijective_id
  | succ k ih =>
    rintro u r hr
    -- `T^{k + 1} = T^k ∘ T`, extended through `H^{u - m}(M; E)`.
    rw [pow_succ T k, Module.End.mul_eq_comp, ← sectionChartSobolevExtension_comp_of_mem
      (t' := t) (hχ := hρ) (b' := b) (t'' := t) (hσ := hρ) (b'' := b) hT
      (pow_mem_sectionClassicalPseudodifferentialOperators hT k) hψ hρψ hψ hρψ le_rfl
      (by rw [hr]; push_cast; linarith)]
    exact (ih (u - m) r (by rw [hr]; push_cast; ring)).comp
      (hTe.sectionChartSobolevExtension_bijective_of_bijective (t' := t) (hχ := hρ) (b' := b) hT
        hψ hρψ hψ hρψ hTb u)

/-! ### The cokernel and the index on smooth sections -/

/-- *The cokernel of an elliptic operator on smooth sections.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. The inclusion of the smooth sections of {lean}`F` into $`H^{s - m}(M; F)` induces a
linear equivalence from the cokernel $`\Gamma(F) / P \Gamma(E)` of {lean}`P` acting on smooth
sections onto the cokernel of the extension $`H^s(M; E) \to H^{s - m}(M; F)` of {lean}`P`, for every
real {lean}`s`.
-/
noncomputable def IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) ≃ₗ[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ⧸ LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap :=
  LinearMap.cokerEquivOfRegularity
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl)
    (toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m))
    (fun _ _ h ↦ (hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ h).imp fun _ h ↦ h.1)
    ((hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).range_sup_range_eq_top
      (LinearMap.denseRange_toRangeClosure _))

/-- The equivalence {name}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv` sends
the class of a smooth section {lean}`f` of {lean}`F` to the class of {lean}`f` in
$`H^{s - m}(M; F)`.
-/
@[simp]
theorem IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv_mk [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    hPe.sectionChartSobolevCokerEquiv (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b')
        hP hψ hρψ hφ hχφ s (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) f) := by
  simp only [sectionChartSobolevCokerEquiv, LinearMap.cokerEquivOfRegularity_mk]

/-- *The cokernel of an elliptic operator is finite-dimensional.* On a compact manifold, the
cokernel $`\Gamma(F) / P \Gamma(E)` of an elliptic classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` acting on smooth sections is finite-dimensional: it is the cokernel
of a Fredholm extension of {lean}`P` for chart and frame data that exist on every compact manifold.
-/
theorem IsSectionClassicalElliptic.finiteDimensional_coker [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) := by
  -- Chart and frame data of `E` and `F` whose chart cutoffs add up to `1`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have := (hPe.isFredholm_sectionChartSobolevExtension
    (t := fun i ↦ trivializationAt V E (c i)) (hρ := hρ) (b := Module.finBasis ℂ V)
    (t' := fun j ↦ trivializationAt W F (c' j)) (hχ := hχ) (b' := Module.finBasis ℂ W) hP hψ hρψ
    hφ hχφ 0).finite_coker
  exact (hPe.sectionChartSobolevCokerEquiv (t := fun i ↦ trivializationAt V E (c i)) (hρ := hρ)
    (b := Module.finBasis ℂ V) (t' := fun j ↦ trivializationAt W F (c' j)) (hχ := hχ)
    (b' := Module.finBasis ℂ W) hP hψ hρψ hφ hχφ 0).symm.finiteDimensional

/-- *The index of an elliptic operator is its index on smooth sections.* On a compact manifold, the
index of the extension $`H^s(M; E) \to H^{s - m}(M; F)` of an elliptic classical pseudodifferential
operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` is the index
$`\dim \ker P - \dim (\Gamma(F) / P \Gamma(E))` of {lean}`P` acting on smooth sections, for every
real {lean}`s` and all chart and frame data. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index = P.index := by
  rw [ContinuousLinearMap.index_def]
  exact (LinearMap.index_eq_of_regularity
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl)
    (toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ s)
    (toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m))
    (fun _ _ h ↦ (hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ h).imp fun _ h ↦ h.1)
    ((hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).range_sup_range_eq_top
      (LinearMap.denseRange_toRangeClosure _))).symm

/-- *Invertibility on smooth sections.* On a compact manifold, the extension
$`H^s(M; E) \to H^{s - m}(M; F)` of an elliptic classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` is bijective exactly when {lean}`P` is bijective
on smooth sections, for every real {lean}`s`. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevExtension_bijective_iff [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    Function.Bijective (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)) ↔
      Function.Bijective P := by
  have hT := sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ (le_refl (s - m))
  have hi := toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ s
  refine ⟨fun hb ↦ ⟨fun u v huv ↦ hi (hb.1 ?_), fun f ↦ ?_⟩, fun hb ↦ ?_⟩
  · rw [hT, hT, huv]
  · obtain ⟨x, hx⟩ := hb.2 (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) f)
    obtain ⟨u, -, hu⟩ := hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ hx
    exact ⟨u, hu⟩
  -- The kernel of the extension consists of smooth solutions of `P u = 0`, so it is trivial, and
  -- the index of the extension is that of `P`, which is `0`.
  have := (hPe.isFredholm_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s).finite_coker
  refine ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _
    ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_) ?_
  · obtain ⟨u, rfl, hu⟩ := hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ
      (hx.trans (map_zero (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m))).symm)
    rw [hb.1 (hu.trans (map_zero P).symm), map_zero]
  · rw [hPe.index_sectionChartSobolevExtension_eq_index hP hψ hρψ hφ hχφ s,
      LinearMap.index_of_bijective hb]

/-- *The index does not depend on the chart and frame data.* Let $`P : \Gamma(E) \to \Gamma(F)` be a
classical pseudodifferential operator of order {lean}`m` and $`q \le s - m`. The extensions
$`H^s(M; E) \to H^q(M; F)` of {lean}`P` between the Sobolev spaces of two choices of chart and frame
data for {lean}`E` and {lean}`F` have the same index. -/
theorem index_sectionChartSobolevExtension_congr_eq_of_mem {κ₂ ι₂ ν₂ μ₂ : Type*} [Fintype κ₂]
    [Fintype ι₂] [Fintype ν₂] [Fintype μ₂]
    {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ V}
    {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ν₂ → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis μ₂ ℂ W}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1) {s q : ℝ}
    (hq : q ≤ s - m) :
    (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' P s q).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q).index := by
  rw [sectionChartSobolevExtension_eq_sectionChartSobolevSpaceCongr_comp hψ hρψ hψ₂ hρψ₂ hφ hχφ
    hφ₂ hχφ₂ (exists_norm_sectionChartReading_apply_le (he' := he') (φ := φ) (t' := t') (hχ := hχ)
      (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ hq)]
  simp

end TauCeti
