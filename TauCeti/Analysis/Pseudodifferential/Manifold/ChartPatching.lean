/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import TauCeti.Analysis.Distribution.SchwartzSpace.Subsingleton
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas
import TauCeti.Geometry.Manifold.Sobolev.ChartReading
import scripts.DocRoles

set_option doc.verso true

/-!
# Patching chart estimates for classical pseudodifferential operators on a manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`P` a classical pseudodifferential operator
of order $`m` on $`M` ({name}`TauCeti.classicalPseudodifferentialOperators`). A complex-valued
smooth function $`u` on $`M` is read in a chart $`e` of the maximal atlas through a cutoff
$`\varphi` with compact support in the chart target as the Schwartz function
$`\varphi \cdot (u \circ e^{-1})` on $`\mathbb{R}^n`
({name}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`).

This file patches Euclidean mapping estimates for $`P` into estimates on $`M`, for an abstract
source norm $`\|\mathit{Ls}\,\cdot\|` and target norm $`\|\mathit{Lt}\,\cdot\|` on
$`\mathcal{S}(\mathbb{R}^n, \mathbb{C})`, given by linear maps $`\mathit{Ls}` and $`\mathit{Lt}`
into normed spaces. It assumes that

* $`\mathit{Ls}` is injective;
* every localized change of variables $`u \mapsto \theta \cdot (u \circ \kappa)` is bounded in
  $`\|\mathit{Ls}\,\cdot\|`;
* for every symbol $`a` of order $`m` with compact spatial support,
  $`\|\mathit{Lt}(\operatorname{Op}(a) w)\| \le A \|\mathit{Ls}\, w\|`.

For $`\mathit{Ls} = H^s` and $`\mathit{Lt} = H^{s - m}` this gives the Sobolev estimates of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic")}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`,
and for $`\mathit{Ls} = B^s_{p,\infty}` and $`\mathit{Lt} = B^{s - m}_{p,\infty}` the Besov and
Hölder–Zygmund estimates of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Besov")}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`.

## The argument

The core is an estimate between two charts
({forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`): the reading through
$`\varphi` in a chart $`e` of $`P(\Psi g)`, where $`\Psi` is a cutoff $`\psi` in a second chart
$`e'` read on $`M`, is bounded in $`\|\mathit{Lt}\,\cdot\|` by the reading
$`\psi \cdot (g \circ e'^{-1})` of $`g` in $`\|\mathit{Ls}\,\cdot\|`.

* A partition of unity $`\rho_k` on $`e'^{-1}(\operatorname{supp}(\psi))` splits $`\Psi g` into
  pieces $`\rho_k \Psi g`, where each $`\rho_k` is supported in the source of a chart $`E_k`
  agreeing with $`e` over the support of $`\varphi`
  ({name}`IsCompact.exists_smoothPartition_mem_maximalAtlas_eqOn_symm`). Such charts exist because
  the maximal atlas contains every chart, including charts whose domain is a disjoint union of two
  coordinate balls.
* In the chart $`E_k`, the reading of $`P(\rho_k \Psi g)` through $`\varphi` is a chart compression
  of $`P` applied to the reading $`W_k` of $`\rho_k \Psi g` in $`E_k`. So it is
  $`\operatorname{Op}(a_k) W_k` for a classical symbol $`a_k` of order $`m` with compact spatial
  support, and $`\|\mathit{Lt}(\operatorname{Op}(a_k) W_k)\| \le A \|\mathit{Ls}\, W_k\|`.
* The reading $`W_k` in $`E_k` is a localized change of variables of the reading
  $`w = \psi \cdot (g \circ e'^{-1})` in $`e'`, so
  $`\|\mathit{Ls}\, W_k\| \le B \|\mathit{Ls}\, w\|`
  ({name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_mulLeft_le`).

In dimension zero there are no symbol estimates to use, but then every complex-homogeneous map out
of $`\mathcal{S}(\mathbb{R}^0, \mathbb{C})` is bounded by $`\|\mathit{Ls}\,\cdot\|`
({name}`SchwartzMap.exists_norm_le_of_subsingleton`). The estimate for a partition $`\psi_i` follows
by writing $`u = \sum_i \Psi_i u`.

## Main results

* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`: the estimate between
  two charts.
* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_le_sum`: the reading of $`P u` in
  one chart is bounded in $`\|\mathit{Lt}\,\cdot\|` by the sum of the $`\|\mathit{Ls}\,\cdot\|`
  norms of the readings of $`u` through cutoffs adding up to $`1` on a set outside which $`P` does
  not look.
* {forward}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum`: the same for the sum of
  the readings of $`P u` over finitely many charts.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1, Theorem 18.1.13 and Definition 18.1.20.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
  {X Y Gs Gt : Type*} [NormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [FunLike Gs 𝓢(CoordinateSpace n, ℂ) X] [FunLike Gt 𝓢(CoordinateSpace n, ℂ) Y]

/-- *One chart.* In a chart {lean}`E` that agrees with {lean}`e` over the support of {lean}`φ`,
reading {lean}`P` from {lean}`E` through a cutoff {lean}`χ` to {lean}`e` through {lean}`φ` is a
chart compression of {lean}`P`, hence a quantization $`\operatorname{Op}(a)` with $`a` of compact
spatial support, bounded from $`\|\mathit{Ls}\,\cdot\|` to $`\|\mathit{Lt}\,\cdot\|`. -/
private theorem exists_norm_cutoffPushforwardSchwartz_apply_complexCutoffPullback_le (Ls : Gs)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {E : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hE : E ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφE : tsupport φ ⊆ E.target)
    (hEe : EqOn E.symm e.symm (tsupport φ)) (χ : 𝓓(⟨E.target, E.open_target⟩, ℝ)) :
    ∃ A, 0 ≤ A ∧ ∀ w : 𝓢(CoordinateSpace n, ℂ),
      ‖Lt (e.cutoffPushforwardSchwartz he φ
          (P (E.complexCutoffPullback hE χ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))))‖ ≤
        A * ‖Ls w‖ := by
  let φ' : 𝓓(⟨E.target, E.open_target⟩, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφE⟩
  -- `φ'` is `φ` as a test function on `E.target`; coercing the structure literal back to a
  -- function gives its first field.
  have hφ' : (φ' : CoordinateSpace n → ℝ) = φ := (rfl)
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 E hE φ' χ
  have ha' := hasCompactSpatialSupport_of_eq_complexChartCompression hE ha
  -- `Op(a) w` is the reading of `P (χ w ∘ E)` through `φ` in `e`, since `E⁻¹ = e⁻¹` on the
  -- support of `φ`.
  have hread (w : 𝓢(CoordinateSpace n, ℂ)) : Symbol.quantizeUniformCLM a.toSymbol ha'.isUniform w =
      e.cutoffPushforwardSchwartz he φ
        (P (E.complexCutoffPullback hE χ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))) := by
    ext y
    rw [Symbol.quantizeUniformCLM_apply, ha, complexChartCompression_def, LinearMap.comp_apply,
      LinearMap.comp_apply, complexCutoffPushforward_congr hE he hφ' hEe,
      complexCutoffPushforward_apply, cutoffPushforwardSchwartz_apply]
  obtain ⟨A, hA⟩ := hq a.toSymbol ha'
  exact ⟨|A|, abs_nonneg A, fun w ↦ hread w ▸
    (hA w).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _))⟩

variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [LinearMapClass Gs ℂ 𝓢(CoordinateSpace n, ℂ) X]
  [LinearMapClass Gt ℂ 𝓢(CoordinateSpace n, ℂ) Y]

/-- *The estimate between two charts in dimension zero.* There $`\Psi g` is the pullback of its
reading $`w = \psi \cdot (g \circ e'^{-1})`, through a cutoff equal to $`1` on the support of
{lean}`ψ`, so the reading of $`P(\Psi g)` in {lean}`e` is homogeneous in $`w`. -/
private theorem exists_norm_cutoffPushforwardSchwartz_le_of_dim_eq_zero (hn : n = 0) {Ls : Gs}
    (hLs : Function.Injective Ls) (Lt : Gt)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ
          (P (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g)))‖ ≤
        C * ‖Ls (e'.cutoffPushforwardSchwartz he' ψ g)‖ := by
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨e'.target, e'.open_target⟩) (n := ⊤) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  have hcw (c : ℂ) (w : 𝓢(CoordinateSpace n, ℂ)) : ContMDiffMap.ofContDiff (c • w)
      ((c • w).smooth ⊤) = c • ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext
    simp
  have : Subsingleton (CoordinateSpace n) := by
    subst hn
    exact ⟨fun x y ↦ PiLp.ext fun i ↦ i.elim0⟩
  obtain ⟨C, hC⟩ := SchwartzMap.exists_norm_le_of_subsingleton hLs
    (T := fun w ↦ Lt (e.cutoffPushforwardSchwartz he φ
      (P (e'.complexCutoffPullback he' ψ₁ (ContMDiffMap.ofContDiff w (w.smooth ⊤))))))
    (fun c w ↦ by simp only [hcw, map_smul])
  refine ⟨C, fun g ↦ ?_⟩
  rw [mulLeft_ofReal_cutoffPullback_one_eq_complexCutoffPullback he'
    fun y hy ↦ hψ₁.self_of_nhdsSet y hy]
  exact hC _

/-- *The estimate between two charts.* Let {lean}`Ls` and {lean}`Lt` be linear maps out of
$`\mathcal{S}(\mathbb{R}^n, \mathbb{C})` into normed spaces, with {lean}`Ls` injective, such that
every localized change of variables is bounded in $`\|\mathit{Ls}\,\cdot\|` and
$`\|\mathit{Lt}(\operatorname{Op}(a) w)\| \le A \|\mathit{Ls}\, w\|` for every symbol $`a` of order
{lean}`m` with compact spatial support. Let {lean}`P` be a classical pseudodifferential operator of
order {lean}`m`, {lean}`φ` a cutoff in a chart {lean}`e` and {lean}`ψ` a cutoff in a chart
{lean}`e'`, with $`\Psi` the smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`. There
is a constant $`C` such that for every smooth $`g` on {lean}`M`, the reading
$`\varphi \cdot (P(\Psi g) \circ e^{-1})` of $`P(\Psi g)` in {lean}`e` satisfies

$`\|\mathit{Lt}(\varphi \cdot (P(\Psi g) \circ e^{-1}))\| \le C \|\mathit{Ls}(\psi \cdot (g \circ e'^{-1}))\|`.
-/
theorem exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ
          (P (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g)))‖ ≤
        C * ‖Ls (e'.cutoffPushforwardSchwartz he' ψ g)‖ := by
  classical
  rcases eq_or_ne n 0 with hn | hn
  · exact exists_norm_cutoffPushforwardSchwartz_le_of_dim_eq_zero hn hLs Lt he he' φ ψ
  have : NeZero n := ⟨hn⟩
  -- A partition of unity `ρ k` on `e'⁻¹(supp ψ)`, with `ρ k` supported in the source of a chart
  -- `E k` agreeing with `e` over the support of `φ`; `ρ k` is the cutoff `τ k` read on `M`, and
  -- `χ k = 1` on the support of `τ k`.
  obtain ⟨ι, _, ρ, E, hρ1, hE⟩ :=
    (e'.isCompact_symm_image_tsupport ψ).exists_smoothPartition_mem_maximalAtlas_eqOn_symm
      he φ.hasCompactSupport.isCompact φ.tsupport_subset
  choose hEa hρc hρE hφE hEe using hE
  choose τ hτ using fun k ↦ (E k).exists_cutoffPullback_one_eq (hEa k) (hρc k) (hρE k)
  choose χ hχ using fun k ↦ TestFunction.exists_eventually_eq_one
    (Ω := ⟨(E k).target, (E k).open_target⟩) (n := ⊤) (τ k).hasCompactSupport.isCompact
    (τ k).tsupport_subset
  choose A hA0 hA using fun k ↦
    exists_norm_cutoffPushforwardSchwartz_apply_complexCutoffPullback_le Ls Lt hq he hP (hEa k) φ
      (hφE k) (hEe k) (χ k)
  choose B hB using fun k ↦
    exists_norm_cutoffPushforwardSchwartz_mulLeft_le Ls hcov (hEa k) he' (τ k) ψ
  refine ⟨∑ k, A k * B k, fun g ↦ ?_⟩
  set G := LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g with hGdef
  -- `G` is supported in `e'⁻¹(supp ψ)`, where the `ρ k` add up to `1`.
  have hG : G = ∑ k,
      LinearMap.mulLeft ℂ (ContMDiffMap.ofReal ((E k).cutoffPullback (hEa k) (τ k) 1)) G := by
    simp only [hτ]
    refine ContMDiffMap.eq_sum_mulLeft_ofReal _ ρ (fun x hx ↦ ?_) hρ1
    refine tsupport_cutoffPullback_subset he' ψ 1 (subset_tsupport _ fun h ↦ hx ?_)
    simp [hGdef, h]
  rw [hG, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [mulLeft_ofReal_cutoffPullback_one_eq_complexCutoffPullback (hEa k)
    fun y hy ↦ (hχ k).1.self_of_nhdsSet y hy, mul_assoc]
  exact (hA k _).trans (mul_le_mul_of_nonneg_left (hB k g) (hA0 k))

omit [T2Space M] in
/-- Agreement on all of {lean}`M` is equality, so with $`K = M` every operator {lean}`P` satisfies
the agreement hypothesis of {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_le_sum`.
-/
theorem eqOn_apply_of_eqOn_univ {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : EqOn f g univ) (S : Set M) : EqOn (P f) (P g) S :=
  fun _ _ ↦ by rw [DFunLike.coe_injective ((eqOn_univ f g).1 hfg)]

/-- *The estimate in one chart.* Let {lean}`Ls`, {lean}`Lt` and {lean}`P` be as in
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`, {lean}`φ` a cutoff in a
chart {lean}`e`, and $`K \subseteq M` a set such that $`P f` and $`P g` agree on
$`e^{-1}(\operatorname{supp}(\varphi))` whenever $`f` and $`g` agree on {lean}`K`. Let $`\psi_i` be
finitely many cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`,
extended by $`0`, add up to $`1` on {lean}`K`. There is a constant $`C` such that every smooth $`u`
on {lean}`M` satisfies

$`\|\mathit{Lt}(\varphi \cdot ((P u) \circ e^{-1}))\| \le C \sum_i \|\mathit{Ls}(\psi_i \cdot (u \circ e'^{-1}_i))\|`.

For $`K = M` the agreement hypothesis is automatic, and such cutoffs exist on every compact manifold
({name}`IsCompact.exists_sum_cutoffPullback_eq_one`). For a properly supported {lean}`P`, a compact
such {lean}`K` exists ({name}`TauCeti.IsProperlySupported.exists_isCompact_forall_eqOn`), so
{lean}`M` need not be compact. -/
theorem exists_norm_cutoffPushforwardSchwartz_apply_le_sum
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {K : Set M}
    (hPK : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn f g K → EqOn (P f) (P g) (e.symm '' tsupport φ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ (P u))‖ ≤
        C * ∑ i, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  choose C hC using fun i ↦
    exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le hP hLs hcov Lt hq he (he' i) φ (ψ i)
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  -- Since `u = ∑ᵢ Ψᵢ u` on `K`, the reading of `P u` is the sum of the readings of `P (Ψᵢ u)`,
  -- and each piece is estimated in the chart `e'ᵢ`.
  have hu : e.cutoffPushforwardSchwartz he φ (P u) = ∑ i, e.cutoffPushforwardSchwartz he φ (P
      (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal ((e' i).cutoffPullback (he' i) (ψ i) 1)) u)) := by
    rw [← map_sum, ← map_sum]
    ext y
    rw [cutoffPushforwardSchwartz_apply, cutoffPushforwardSchwartz_apply]
    by_cases hy : y ∈ tsupport φ
    · exact congrArg _
        (hPK _ _ (ContMDiffMap.eqOn_sum_mulLeft_ofReal _ _ u hψ) (mem_image_of_mem _ hy))
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [hu, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hC i u).trans ?_)
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
    (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i))) (norm_nonneg _)

/-- *Patching chart estimates on a manifold.* Let {lean}`Ls`, {lean}`Lt` and {lean}`P` be as in
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`, and $`\psi_i` finitely many
cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by
$`0`, add up to $`1`, which forces {lean}`M` to be compact. For finitely many cutoffs $`\varphi_j`
in charts $`e_j` there is a constant $`C` such that every smooth $`u` on {lean}`M` satisfies

$`\sum_j \|\mathit{Lt}(\varphi_j \cdot ((P u) \circ e_j^{-1}))\| \le C \sum_i \|\mathit{Ls}(\psi_i \cdot (u \circ e'^{-1}_i))\|`.
-/
theorem exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    {κ : Type*} [Fintype κ]
    {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ j, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j) (P u))‖ ≤
        C * ∑ i, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  choose C hC using fun j ↦
    exists_norm_cutoffPushforwardSchwartz_apply_le_sum hP hLs hcov Lt hq (he j) (φ j)
      (K := univ) (fun _ _ hfg ↦ eqOn_apply_of_eqOn_univ hfg _) he' ψ fun x _ ↦ hψ x
  exact ⟨∑ j, C j, fun u ↦ (Finset.sum_le_sum fun j _ ↦ hC j u).trans_eq (Finset.sum_mul ..).symm⟩

end TauCeti
