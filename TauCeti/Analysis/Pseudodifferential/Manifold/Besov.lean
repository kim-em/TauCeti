/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartPatching
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder–Zygmund and Besov estimates for classical pseudodifferential operators on a manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`P` a classical pseudodifferential operator
of order $`m` on $`M` ({name}`TauCeti.classicalPseudodifferentialOperators`). A complex-valued
smooth function $`u` on $`M` is read in a chart $`e` of the maximal atlas through a cutoff
$`\varphi` with compact support in the chart target as the Schwartz function
$`\varphi \cdot (u \circ e^{-1})` on $`\mathbb{R}^n`
({name}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). Following Triebel, Besov norms on a
compact manifold are defined through charts as
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{B^s_{p,q}}` for finitely many charts $`e'_i` and
cutoffs $`\psi_i` whose readings $`\psi_i \circ e'_i` on $`M` add up to $`1`, the Euclidean norms
being those of the Littlewood–Paley partition of a fixed bump function $`b`
({name}`TauCeti.BesovSpace`); for $`p = q = \infty` these are the Hölder–Zygmund norms
$`\mathcal{C}^s = B^s_{\infty,\infty}`. This file proves that $`P` loses $`m` orders on the scale
$`B^s_{p,\infty}`: for every real $`s` and $`1 \le p \le \infty` there is a constant $`C` such that

$`\sum_j \|\varphi_j \cdot ((P u) \circ e_j^{-1})\|_{B^{s - m}_{p,\infty}} \le C \sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{B^s_{p,\infty}}`

for every smooth $`u`, where $`(e_j, \varphi_j)` is any finite family of charts and cutoffs
({forward}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`). For
$`p = \infty` this is the Zygmund estimate
$`\|P u\|_{\mathcal{C}^{s - m}} \le C \|u\|_{\mathcal{C}^s}` on a compact manifold, for every real
$`s` and $`m`, where operators of order $`0` need not be bounded on $`L^{\infty}`.

## The argument

This is the argument of the Sobolev estimate
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic")}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`:
both are the chart-patching estimates of
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`,
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_le_sum` and
{name}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum`, here for the source norm
$`B^s_{p,\infty}` and the target norm $`B^{s - m}_{p,\infty}`. Their hypotheses hold because the
inclusion of Schwartz functions in $`B^s_{p,\infty}` is injective
({name}`SchwartzMap.toBesovSpaceCLM_injective`), localized changes of variables are bounded on
$`B^s_{p,\infty}` ({name}`TauCeti.BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp`), and
$`\operatorname{Op}(a)` is bounded $`B^s_{p,\infty} \to B^{s - m}_{p,\infty}` for every symbol $`a`
of order $`m` with compact spatial support
({name}`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le`).

## Main results

* {forward}`TauCeti.exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_mulLeft_le`: the
  estimate between two charts.
* {forward}`TauCeti.exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`: the reading
  of $`P u` in one chart is bounded in $`B^{s - m}_{p,\infty}` by the $`B^s_{p,\infty}` norm of $`u`
  for a partition.
* {forward}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`: the
  Besov estimate $`\|P u\|_{B^{s - m}_{p,\infty}} \le C \|u\|_{B^s_{p,\infty}}` in these norms, in
  particular the Hölder–Zygmund estimate for $`p = \infty`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces) and §8.
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, §7.2 (Besov spaces on manifolds,
  defined through charts and a partition of unity).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1, Definition 18.1.20.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- *The Besov estimate between two charts.* Let {lean}`P` be a classical pseudodifferential
operator of order {lean}`m`, {lean}`φ` a cutoff in a chart {lean}`e` and {lean}`ψ` a cutoff in a
chart {lean}`e'`, with $`\Psi` the smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`.
For every real {lean}`s` and $`1 \le p \le \infty` there is a constant $`C` such that for every
smooth $`g` on {lean}`M`, the reading $`\varphi \cdot (P(\Psi g) \circ e^{-1})` of $`P(\Psi g)` in
{lean}`e` satisfies

$`\|\varphi \cdot (P(\Psi g) \circ e^{-1})\|_{B^{s - m}_{p,\infty}} \le C \|\psi \cdot (g \circ e'^{-1})\|_{B^s_{p,\infty}}`.
-/
theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_mulLeft_le
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (b : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ b (s - m) p ∞ (e.cutoffPushforwardSchwartz he φ
          (P (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g)))‖ ≤
        C * ‖SchwartzMap.toBesovSpaceCLM ℂ b s p ∞ (e'.cutoffPushforwardSchwartz he' ψ g)‖ :=
  exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le hP
    (SchwartzMap.toBesovSpaceCLM_injective ℂ b s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs b s p ∞)
    _ (fun _ ha ↦ (ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le b s).imp
      fun _ hA w ↦ hA.2 w)
    he he' φ ψ

/-- *The Besov estimate in one chart.* Let {lean}`P` be a classical pseudodifferential operator of
order {lean}`m` and $`\psi_i` finitely many cutoffs in charts $`e'_i` whose readings
$`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add up to $`1`; such cutoffs exist on
every compact manifold ({name}`IsCompact.exists_sum_cutoffPullback_eq_one`). For a cutoff {lean}`φ`
in a chart {lean}`e`, every real {lean}`s` and $`1 \le p \le \infty` there is a constant $`C` such
that every smooth $`u` on {lean}`M` satisfies

$`\|\varphi \cdot ((P u) \circ e^{-1})\|_{B^{s - m}_{p,\infty}} \le C \sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{B^s_{p,\infty}}`.
-/
theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (b : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ b (s - m) p ∞ (e.cutoffPushforwardSchwartz he φ (P u))‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesovSpaceCLM ℂ b s p ∞
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ :=
  exists_norm_cutoffPushforwardSchwartz_apply_le_sum hP
    (SchwartzMap.toBesovSpaceCLM_injective ℂ b s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs b s p ∞)
    _ (fun _ ha ↦ (ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le b s).imp
      fun _ hA w ↦ hA.2 w)
    he φ (K := Set.univ) (fun _ _ hfg ↦ eqOn_apply_of_eqOn_univ hfg _) he' ψ fun x _ ↦ hψ x

/-- *Besov and Hölder–Zygmund estimates for classical pseudodifferential operators on a manifold.*
Let {lean}`P` be a classical pseudodifferential operator of order {lean}`m` and $`\psi_i` finitely
many cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended
by $`0`, add up to $`1`, which forces {lean}`M` to be compact. In the norm
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{B^s_{p,\infty}}`, {lean}`P` loses {lean}`m` orders:
for finitely many cutoffs $`\varphi_j` in charts $`e_j`, every real {lean}`s` and
$`1 \le p \le \infty` there is a constant $`C` such that every smooth $`u` on {lean}`M` satisfies

$`\sum_j \|\varphi_j \cdot ((P u) \circ e_j^{-1})\|_{B^{s - m}_{p,\infty}} \le C \sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{B^s_{p,\infty}}`.

For $`p = \infty` these are the Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}`. -/
theorem exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m)
    {κ : Type*} [Fintype κ]
    {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (b : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ j, ‖SchwartzMap.toBesovSpaceCLM ℂ b (s - m) p ∞
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) (P u))‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesovSpaceCLM ℂ b s p ∞
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ :=
  exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum hP
    (SchwartzMap.toBesovSpaceCLM_injective ℂ b s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs b s p ∞)
    _ (fun _ ha ↦ (ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le b s).imp
      fun _ hA w ↦ hA.2 w)
    he φ he' ψ hψ

end TauCeti
