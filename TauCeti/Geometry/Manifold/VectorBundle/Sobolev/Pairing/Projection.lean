/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` projection onto a finite-dimensional space of smooth sections on the Sobolev scale

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`E` a smooth complex vector
bundle with finite-dimensional model fibre whose fibres carry real inner products forming a smooth
Riemannian metric, preserved by multiplication by $`i`, so that
$`\langle v, u\rangle_{\mathbb{C}} = \langle v, u\rangle - i \langle v, i u\rangle`
({name}`ContMDiffSection.complexInnerSection`) is a Hermitian metric. Every smooth section $`v`
pairs with the $`L^2` Sobolev space $`H^s(M; E)` of the chart and frame readings through the
continuous extension $`\langle v, x\rangle` of the $`L^2` pairing
$`\int \langle v, u\rangle_{\mathbb{C}} \, d\mu` ({name}`TauCeti.sectionChartSobolevPairing`), also
when $`s` is negative.

Let $`K` be a finite-dimensional space of smooth sections of $`E`. For every real $`s`, the image of
$`K` in $`H^s(M; E)` and the elements $`x` of $`H^s(M; E)` with $`\langle v, x\rangle = 0` for every
$`v \in K` are topological complements
({forward}`TauCeti.isTopCompl_map_toSectionChartSobolevSpace`). Indeed, for a basis $`b_j` of $`K`
the pairings $`x \mapsto \langle b_j, x\rangle` restrict to an isomorphism of the image of $`K` onto
$`\mathbb{C}^d`, since a smooth section $`u` with
$`\int \langle u, u\rangle_{\mathbb{C}} \, d\mu = 0` vanishes
({name}`TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff`); so the
image of $`K` and the common kernel of these pairings are topological complements
({name}`TauCeti.isTopCompl_map_iInf_ker`).

On smooth sections, the projection onto $`K` along the elements orthogonal to $`K` is the
$`L^2(\mu)`-orthogonal projection onto $`K`: it sends $`u` to the $`w \in K` with
$`\int \langle v, u - w\rangle_{\mathbb{C}} \, d\mu = 0` for every $`v \in K`
({forward}`TauCeti.exists_projectionL_toSectionChartSobolevSpace_eq_of_le`). This projection is
bounded in every $`H^{\sigma,p}` norm of the chart and frame readings, for $`1 < p < \infty`
({forward}`TauCeti.exists_projection_sum_norm_toBesselPotentialSpaceCLM_le`): it is bounded on
$`H^{\sigma - n}(M; E)`, whose norm is controlled by the $`H^{\sigma,p}` norm
({name}`TauCeti.exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`), and
on $`K` all norms are equivalent ({name}`LinearMap.exists_norm_le_mul_norm_of_inf_ker_le`), so the
$`H^{\sigma,p}` norm of the projection is bounded by its $`H^{\sigma - n}` norm.

## Main results

* {forward}`TauCeti.isTopCompl_map_toSectionChartSobolevSpace`: a finite-dimensional space $`K` of
  smooth sections and the elements of $`H^s(M; E)` orthogonal to it are topological complements.
* {forward}`TauCeti.exists_projectionL_toSectionChartSobolevSpace_eq_of_le`: on smooth sections a
  projection onto $`K` along the elements orthogonal to $`K` is the $`L^2`-orthogonal projection
  onto $`K`.
* {forward}`TauCeti.exists_projection_sum_norm_toBesselPotentialSpaceCLM_le`: the
  $`L^2(\mu)`-orthogonal projection onto a finite-dimensional space of smooth sections is bounded in
  every $`H^{\sigma,p}` norm.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of a finite-dimensional space of smooth sections on a compact
  manifold).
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

include hμ hE hψ hρψ in
/-- *A finite-dimensional space of smooth sections and its orthogonal complement.* On a compact
manifold with a finite measure {lean}`μ` having a smooth positive density, let {lean}`E` carry a
Hermitian metric whose real part is smooth, and {lean}`K` a finite-dimensional space of smooth
sections of {lean}`E`. For every real {lean}`s`, the image of {lean}`K` in $`H^s(M; E)` and the
elements $`x` of $`H^s(M; E)` with $`\langle v, x\rangle = 0` for every $`v \in K` are topological
complements in $`H^s(M; E)`. -/
theorem isTopCompl_map_toSectionChartSobolevSpace
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] (s : ℝ) :
    (K.map (toSectionChartSobolevSpace he ψ t ρ hρ b s)).IsTopCompl
      (⨅ v : K, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker) := by
  -- The pairing of a section in `K` with itself vanishes only at zero.
  simpa using isTopCompl_map_iInf_ker (D := toSectionChartSobolevSpace he ψ t ρ hρ b s)
    (B := sectionChartSobolevPairingₛₗ hμ hψ hρψ hE s) fun v _ hv ↦
      (sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff hμ hψ hρψ).1
        (by simpa using hv)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
include hμ hψ hρψ in
/-- *Projections onto finite-dimensional spaces of smooth sections are $`L^2`-orthogonal
projections.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive
density, let {lean}`K` be a space of smooth sections of {lean}`E`, {lean}`s` real, and {lean}`S` a
subspace of $`H^s(M; E)` contained in the image of {lean}`K` and topologically complementary to the
elements $`x` with $`\langle v, x\rangle = 0` for every $`v \in K`. For every smooth section
{lean}`u`, the projection of $`u \in H^s(M; E)` onto {lean}`S` along these elements is a $`w \in K`
with $`\int \langle v, u - w\rangle_{\mathbb{C}} \, d\mu = 0` for every $`v \in K`. -/
theorem exists_projectionL_toSectionChartSobolevSpace_eq_of_le
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {s : ℝ}
    {S : Submodule ℂ (sectionChartSobolevSpace he ψ t ρ hρ b s)}
    (hSK : S ≤ K.map (toSectionChartSobolevSpace he ψ t ρ hρ b s))
    (hS : S.IsTopCompl (⨅ v : K, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w ∈ K, (∀ v ∈ K, ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      S.projectionL _ hS (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
        toSectionChartSobolevSpace he ψ t ρ hρ b s w := by
  set k := S.projectionL _ hS (toSectionChartSobolevSpace he ψ t ρ hρ b s u)
  obtain ⟨w, hw, hkw⟩ : k ∈ K.map (toSectionChartSobolevSpace he ψ t ρ hρ b s) :=
    hSK (Submodule.projectionL_apply_mem hS _)
  -- `u - k` is orthogonal to `K`.
  have huk : toSectionChartSobolevSpace he ψ t ρ hρ b s u - k ∈
      ⨅ v : K, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker :=
    Submodule.sub_projection_mem hS.isCompl _
  refine ⟨w, hw, fun v hv ↦ ?_, hkw.symm⟩
  have h := (Submodule.mem_iInf _).1 huk ⟨v, hv⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hkw, ← map_sub,
    sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ] at h
  exact h

include hμ hE hψ hρψ in
/-- *The $`L^2` projection onto a finite-dimensional space of smooth sections is bounded on
$`H^{\sigma,p}`.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive
density, let {lean}`E` carry a Hermitian metric whose real part is smooth, and {lean}`K` a
finite-dimensional space of smooth sections of {lean}`E`. Read sections through cutoffs $`\psi_i` in
charts $`e_i` whose readings on {lean}`M` add up to $`1`, trivializations $`t_i` with cutoffs
$`\rho_i` equal to $`1` near the supports of the $`\psi_i`, and a basis $`(b_k)` of the model fibre.
For finitely many readings $`\varphi_j \cdot (\chi_j \ell_l(t''_j u) \circ e''^{-1}_j)`,
$`1 < p < \infty` and real {lean}`σ` there is a constant $`C` such that the $`L^2(\mu)`-orthogonal
projection $`w` of every smooth section $`u` onto {lean}`K`, the $`w \in K` with
$`\int \langle v, u - w\rangle_{\mathbb{C}} \, d\mu = 0` for every $`v \in K`, satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \ell_l(t''_j w) \circ e''^{-1}_j)\|_{H^{\sigma,p}} \le C \sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i u) \circ e_i^{-1})\|_{H^{\sigma,p}}`.

The projection $`w` is unique: the difference of two such is an element of {lean}`K` orthogonal to
itself. -/
theorem exists_projection_sum_norm_toBesselPotentialSpaceCLM_le
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K]
    (he'' : ∀ j, e'' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e'' j).target, (e'' j).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t'' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t'' j).baseSet) (ℓ : τ → V →L[ℂ] ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∃ w ∈ K,
      (∀ v ∈ K, ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e'' j).cutoffPushforwardSchwartz (he'' j) (φ j)
            ((t'' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) w))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  obtain ⟨-, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  set D := toSectionChartSobolevSpace he ψ t ρ hρ b (σ - n)
  -- `K` and the sections orthogonal to it are topological complements in `H^{σ - n}(M; E)`.
  have hK := isTopCompl_map_toSectionChartSobolevSpace (t := t) (hρ := hρ) (b := b) hμ hE hψ hρψ K
    (σ - n)
  set proj := (K.map D).projectionL _ hK
  -- On `K` the `H^{σ,p}` norms of the readings are bounded by the `H^{σ - n}` norm.
  choose A hA using fun (j : ν) (l : τ) ↦ LinearMap.exists_norm_le_mul_norm_of_inf_ker_le
    ((SchwartzMap.toBesselPotentialSpaceCLM σ p).toLinearMap ∘ₗ
      (e'' j).cutoffPushforwardSchwartz (he'' j) (φ j) ∘ₗ
        (t'' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l))
    (D := D) (S := K) (by
      simp [D, LinearMap.ker_eq_bot.mpr
        (toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ (σ - n))])
  -- `‖u‖_{H^{σ - n}} ≲ ‖u‖_{H^{σ,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    he ψ t ρ hρ b hp hp_top (σ := σ) (τ := σ - n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)
  refine ⟨(∑ j, ∑ l, |A j l|) * ‖proj‖ * |G|, fun u ↦ ?_⟩
  obtain ⟨w, hwK, huw, hw⟩ : ∃ w ∈ K, (∀ v ∈ K, ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      proj (D u) = D w :=
    exists_projectionL_toSectionChartSobolevSpace_eq_of_le hμ hψ hρψ K le_rfl hK u
  refine ⟨w, hwK, huw, ?_⟩
  set X := ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
    ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
      ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hprojw : ‖D w‖ ≤ ‖proj‖ * (|G| * X) := by
    rw [← hw]
    exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hG u).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) (norm_nonneg _))
  calc _ ≤ ∑ j, ∑ l, |A j l| * (‖proj‖ * (|G| * X)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ (hA j l w hwK).trans
          (mul_le_mul (le_abs_self _) hprojw (norm_nonneg _) (abs_nonneg _))
    _ = (∑ j, ∑ l, |A j l|) * ‖proj‖ * |G| * X := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end TauCeti
