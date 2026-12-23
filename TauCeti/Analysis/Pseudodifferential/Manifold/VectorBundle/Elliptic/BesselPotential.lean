/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic estimate between bundles on $`H^{s,p}` without lower-order term

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`E`, $`F` smooth complex
vector bundles over $`M` with finite-dimensional model fibres, the fibres of $`E` carrying a
Hermitian metric $`\langle v, u\rangle_{\mathbb{C}} = \langle v, u\rangle - i \langle v, i u\rangle`
({name}`ContMDiffSection.complexInnerSection`) whose real part is smooth. Let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order $`m`
({name}`TauCeti.IsSectionClassicalElliptic`). Its kernel $`\ker P` is a finite-dimensional space of
smooth sections.

For $`1 < p < \infty` read the $`H^{s,p}` norm of a smooth section $`u` of $`E` through finitely
many cutoffs $`\psi_i` in charts $`e_i` whose readings on $`M` add up to $`1`, trivializations
$`t_i` with cutoffs $`\rho_i` equal to $`1` near the supports of the $`\psi_i`, and a basis $`(b_k)`
of the model fibre, as
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i u) \circ e_i^{-1})\|_{H^{s,p}}`, and likewise for
sections of $`F`. The elliptic estimate in these norms
({name (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`,
in the namespace TauCeti) carries a lower-order term $`\|u\|_{H^{r,p}}`, which cannot be dropped on
all smooth sections: on the circle the Laplacian kills the constant function $`1`. This file shows
that it can be dropped on the sections $`L^2(\mu)`-orthogonal to the kernel: there is $`C` with

$`\|u\|_{H^{s + m,p}} \le C \|P u\|_{H^{s,p}}` if
$`\int \langle v, u\rangle_{\mathbb{C}} \, d\mu = 0` for every smooth $`v` with $`P v = 0`

({forward (full := TauCeti.IsSectionClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero)}`exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`). The $`L^2(\mu)`-orthogonal projection
of a smooth section $`u` onto $`\ker P` is the smooth $`w \in \ker P` with $`u - w` orthogonal to
the kernel, and it is bounded in every $`H^{\sigma,p}` norm:
$`\|w\|_{H^{\sigma,p}} \le C \|u\|_{H^{\sigma,p}}`
({forward}`TauCeti.IsSectionClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`).
This holds for the orthogonal projection onto any finite-dimensional space of smooth sections
({name}`TauCeti.exists_projection_sum_norm_toBesselPotentialSpaceCLM_le`). By density the projection
would therefore extend to the $`H^{\sigma,p}` completions, with the estimate above holding on its
kernel; this file proves only the bounds on smooth sections. For $`W^{k,p}`, $`k` a natural number,
these are the case $`\sigma = k`.

The orthogonality is an $`L^2` condition, and the estimate without lower-order term is already known
on the $`L^2` Sobolev scale $`H^s(M; E)` of the chart and frame readings, where $`P` is Fredholm
({name (full := TauCeti.IsSectionClassicalElliptic.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero)}`exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`). It is transferred to the $`L^p` scale
with a loss of orders, which the lower-order term absorbs. The readings are supported in the fixed
compact supports of the cutoffs, so the $`H^{\sigma,p}` norms of the readings and the $`L^2` Sobolev
norms control each other at a loss of $`n \left|1 / p - 1 / 2\right|` orders
({name}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace`,
{name}`TauCeti.exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`). Let
$`u` be orthogonal to the kernel and put $`t = s + m - n`, $`r = t - n`. Then

$`\|u\|_{H^{r,p}} \lesssim \|u\|_{H^t} \lesssim \|P u\|_{H^{t - m}} = \|P u\|_{H^{s - n}} \lesssim \|P u\|_{H^{s,p}}`,

and inserted into the elliptic estimate with lower-order term of order $`r`, this gives the
estimate. The bound on the kernel projection is the case $`K = \ker P` of the bound on the
projection onto a finite-dimensional space $`K` of smooth sections.

This is the bundle form of the estimates
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.BesselPotential")}`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.BesselPotential")}`TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`
for operators on functions.

## Main results

* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero)}`exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: the estimate
  $`\|u\|_{H^{s + m,p}} \le C \|P u\|_{H^{s,p}}` for smooth sections $`u` orthogonal to the kernel.
  The left side may be read through any finite family of charts, trivializations and functionals.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`:
  the $`L^2(\mu)`-orthogonal projection onto the kernel is bounded in every $`H^{\sigma,p}` norm.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture II, (3.1)–(3.8)
  (the $`H^{s,p}` elliptic estimates) and Lecture I, §8 (operators between bundles).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open ContMDiffSection (complexInnerSection)
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal
  RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {ν : Type*} [Fintype ν] {e'' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {τ : Type*} [Fintype τ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hμ hE

/-! ### Elliptic operators -/

namespace IsSectionClassicalElliptic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- *The elliptic estimate between bundles on $`H^{s,p}` on the orthogonal complement of the
kernel.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive density, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth. Read sections of
{lean}`F` through cutoffs $`\varphi_j` in charts $`e'_j` whose readings on {lean}`M` add up to $`1`,
trivializations $`t'_j` with cutoffs $`\chi_j` equal to $`1` near the supports of the $`\varphi_j`
and a basis $`(b'_k)` of its model fibre. For finitely many readings
$`\varphi'_i \cdot (\chi'_i \ell_l(t''_i u) \circ e''^{-1}_i)` of sections of {lean}`E`,
$`1 < p < \infty` and real {lean}`s` there is a constant $`C` such that every smooth section $`u` of
{lean}`E` with $`\int \langle v, u\rangle_{\mathbb{C}} \, d\mu = 0` for every smooth solution $`v`
of $`P v = 0` satisfies

$`\sum_i \sum_l \|\varphi'_i \cdot (\chi'_i \ell_l(t''_i u) \circ e''^{-1}_i)\|_{H^{s + m,p}} \le`
$`C \sum_j \sum_k \|\varphi_j \cdot (\chi_j b'^*_k(t'_j (P u)) \circ e'^{-1}_j)\|_{H^{s,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero
    {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
    {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
    (b' : Module.Basis κ' ℂ W)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
    [∀ i, MemTrivializationAtlas (t'' i)] (χ' : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ' : ∀ i, tsupport (χ' i) ⊆ (t'' i).baseSet) (ℓ : τ → V →L[ℂ] ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ∑ i, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e'' i).cutoffPushforwardSchwartz (he'' i) (φ' i)
            ((t'' i).cutoffFrameCoeff (χ' i) (hχ' i) (ℓ l) u))‖ ≤
        C * ∑ j, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' j).cutoffPushforwardSchwartz (he' j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord k).toContinuousLinearMap (P u)))‖ := by
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  -- A left parametrix `Q` with `Q P - 1` of order `-2n`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hQP : Q ∘ₗ P - LinearMap.id ∈
      sectionClassicalPseudodifferentialOperators (-((n + n : ℕ) : ℝ)) := (hN (n + n)).2
  -- Chart and frame data of `E`, through which the lower-order term is read.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he : ∀ i, chartAt (CoordinateSpace n) (c i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := fun i ↦
    IsManifold.chart_mem_maximalAtlas (c i)
  -- The elliptic estimate with lower-order term of order `r = s + m - 2n`.
  obtain ⟨A, hA⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
    hQ hQP he'' φ' t'' χ' hχ' ℓ he' φ hφ t' χ hχ hχφ b' he ψ hψ _ ρ hρ hρψ
    (Module.finBasis ℂ V) hp hp_top (s := s) (r := s + m - n - n) (by push_cast; linarith)
  -- `‖u‖_{H^{r,p}} ≲ ‖u‖_{H^{s + m - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    he ψ _ ρ hρ (Module.finBasis ℂ V) hp hp_top (s := s + m - n) (τ := s + m - n - n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{s + m - n}} ≲ ‖P u‖_{H^{s - n}}` for `u` orthogonal to the kernel.
  obtain ⟨D, hD0, hD⟩ :=
    hPe.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero
      (hρ := hρ) (b := Module.finBasis ℂ V) (he' := he') (φ := φ) (t' := t') (hχ := hχ)
      (b' := b') hμ hE hψ hρψ hφ hχφ hP (s + m - n)
  -- `‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    he' φ t' χ hχ b' hp hp_top (σ := s) (τ := s + m - n - m)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  refine ⟨|A| * (1 + |B| * D * |G|), fun u hu ↦ ?_⟩
  set X := ∑ j, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
    ((e' j).cutoffPushforwardSchwartz (he' j) (φ j)
      ((t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord k).toContinuousLinearMap (P u)))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set R := ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m - n - n) p
    ((chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i)
      ((trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
        ((Module.finBasis ℂ V).coord k).toContinuousLinearMap u))‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : R ≤ |B| * D * |G| * X := calc
    R ≤ |B| * ‖toSectionChartSobolevSpace he ψ _ ρ hρ (Module.finBasis ℂ V) (s + m - n) u‖ :=
        (hB u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))
    _ ≤ |B| * (D * (|G| * X)) := by
        gcongr
        exact (hD u hu).trans (mul_le_mul_of_nonneg_left
          ((hG (P u)).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) hD0.le)
    _ = |B| * D * |G| * X := by ring
  calc _ ≤ A * (X + R) := hA u
    _ ≤ |A| * (X + |B| * D * |G| * X) :=
        mul_le_mul (le_abs_self A) (add_le_add_right hR X) (add_nonneg hX hR0) (abs_nonneg A)
    _ = |A| * (1 + |B| * D * |G|) * X := by ring

include hψ hρψ in
/-- *The kernel projection of an elliptic operator between bundles is bounded on $`H^{\sigma,p}`.*
On a compact manifold with a finite measure {lean}`μ` having a smooth positive density, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth. Read sections of
{lean}`E` through cutoffs $`\psi_i` in charts $`e_i` whose readings on {lean}`M` add up to $`1`,
trivializations $`t_i` with cutoffs $`\rho_i` equal to $`1` near the supports of the $`\psi_i` and a
basis $`(b_k)` of the model fibre. For finitely many readings
$`\varphi_j \cdot (\chi_j \ell_l(t''_j u) \circ e''^{-1}_j)`, $`1 < p < \infty` and real {lean}`σ`
there is a constant $`C` such that the $`L^2(\mu)`-orthogonal projection $`w` of every smooth
section $`u` onto the kernel of {lean}`P`, the smooth solution of $`P w = 0` with
$`\int \langle v, u - w\rangle_{\mathbb{C}} \, d\mu = 0` for every smooth solution $`v` of
$`P v = 0`, satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \ell_l(t''_j w) \circ e''^{-1}_j)\|_{H^{\sigma,p}} \le C \sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i u) \circ e_i^{-1})\|_{H^{\sigma,p}}`.
-/
theorem exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (he'' : ∀ j, e'' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e'' j).target, (e'' j).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t'' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t'' j).baseSet) (ℓ : τ → V →L[ℂ] ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∃ w, P w = 0 ∧
      (∀ v, P v = 0 → ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e'' j).cutoffPushforwardSchwartz (he'' j) (φ j)
            ((t'' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) w))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  have := hPe.finiteDimensional_ker hP
  exact exists_projection_sum_norm_toBesselPotentialSpaceCLM_le hμ hE hψ hρψ (LinearMap.ker P) he''
    φ t'' χ hχ ℓ hp hp_top σ

end IsSectionClassicalElliptic

end TauCeti
