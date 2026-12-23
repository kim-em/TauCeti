/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartPatching
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Patching chart estimates for pseudodifferential operators between vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector bundles
over $`M` with model fibres $`V` (finite-dimensional) and $`W`, and let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`). A smooth section $`u` of $`E` is read
in a chart $`e'` of the maximal atlas, a trivialization $`t` of $`E` and a cutoff $`\psi` in the
chart target through its frame coefficients: for a basis $`(b_k)` of $`V` with coordinate
functionals $`b_k^*`, these are the Schwartz functions

$`\psi \cdot (\rho(b_k)\cdot(t(u)) \circ e'^{-1})`

on $`\mathbb{R}^n`, where $`\rho(b_k)\cdot(t(u))` is the cut-off frame coefficient
({name}`Bundle.Trivialization.cutoffFrameCoeff`) for a smooth $`\rho` supported in the base set of
$`t` and equal to $`1` on $`e'^{-1}(\operatorname{supp}(\psi))`.

This file patches Euclidean mapping estimates into estimates for $`P` in these readings, for an
abstract source norm $`\|L_s(\cdot)\|` and target norm $`\|L_t(\cdot)\|` on
$`\mathcal{S}(\mathbb{R}^n, \mathbb{C})`, under the hypotheses of the scalar patching theorem
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`:

* $`L_s` is injective;
* every localized change of variables $`u \mapsto \theta \cdot (u \circ \kappa)` is bounded in
  $`\|L_s(\cdot)\|`;
* for every symbol $`a` of order $`m` with compact spatial support,
  $`\|L_t(\operatorname{Op}(a)(w))\| \le A \|L_s(w)\|`.

If finitely many cutoffs $`\psi_i` in charts $`e'_i`, with trivializations $`t_i` of $`E`, have
readings $`\psi_i \circ e'_i` on $`M` adding up to $`1`, then for finitely many target readings
$`\varphi_j \cdot (\chi_j \ell_l(t'_j(P(u))) \circ e_j^{-1})` of $`P(u)` there is a constant $`C`
with

$`\sum_j \sum_l \|L_t(\varphi_j \cdot (\chi_j \ell_l(t'_j(P(u))) \circ e_j^{-1}))\| \le C \sum_i \sum_k \|L_s(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1}))\|`

for every smooth section $`u` of $`E`
({forward}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`). For
$`L_s = B^s_{p,\infty}` and $`L_t = B^{s - m}_{p,\infty}` this gives the Besov and Hölder–Zygmund
estimates of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov")}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`,
and for $`L_s = H^s` and $`L_t = H^{s - m}` the Sobolev estimates of
{module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev`.

## The argument

The operator $`P` is pseudodifferential when its matrix entries in cut-off frames
$`f \mapsto \chi \cdot \ell(t'(P(f \cdot \rho\, t^{-1} v)))` ({name}`TauCeti.sectionEntry`) are
scalar classical pseudodifferential operators of order $`m`. If $`\Psi = \psi \circ e'` and
$`\rho = 1` on the support of $`\Psi`, then

$`\Psi u = \sum_k (\Psi \cdot \rho\, b_k^*(t(u))) \cdot \rho\, t^{-1} b_k`

({name}`Bundle.Trivialization.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`), so the frame
coefficient $`\chi \ell(t'(P(\Psi u)))` is the sum over $`k` of the entries
$`f \mapsto \chi \ell(t'(P(f \cdot \rho\, t^{-1} b_k)))` applied to
$`\Psi \cdot \rho(b_k)\cdot(t(u))`. The scalar estimate between two charts bounds the reading of
each term. The estimate for a partition then follows by writing $`u = \sum_i \Psi_i u`. It only
needs $`\sum_i \Psi_i = 1` on a set $`K` such that $`P` only sees its input on $`K` near the support
of the target cutoff; a properly supported $`P` has a compact such $`K`, so the estimate also holds
near a compact set of a noncompact manifold.

## Main results

* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`: the estimate
  between two charts.
* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn`: one
  frame coefficient of $`P(u)`, read in one chart, is bounded in $`\|L_t(\cdot)\|` by the
  $`\|L_s(\cdot)\|` norms of the readings of $`u` for cutoffs adding up to $`1` on a set $`K` on
  which $`P` sees its input.
* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`: the same for a
  partition of $`M`.
* {forward}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`: the same for
  finitely many readings of $`P(u)`.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι : Type*} [Fintype ι]
  {X Y Gs Gt : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y]
  [NormedSpace ℂ Y] [FunLike Gs 𝓢(CoordinateSpace n, ℂ) X] [FunLike Gt 𝓢(CoordinateSpace n, ℂ) Y]
  [LinearMapClass Gs ℂ 𝓢(CoordinateSpace n, ℂ) X] [LinearMapClass Gt ℂ 𝓢(CoordinateSpace n, ℂ) Y]

/-- *Patching between two charts for operators between bundles.* Let {lean}`P` be a classical
pseudodifferential operator of order {lean}`m` between bundles, and let {lean}`Ls`, {lean}`Lt`
satisfy the hypotheses of the scalar estimate
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le`. Let {lean}`φ` be a cutoff in
a chart {lean}`e`, {lean}`t'` a trivialization of {lean}`F` with a cutoff {lean}`χ` and {lean}`ℓ` a
functional on {lean}`W`, and {lean}`ψ` a cutoff in a chart {lean}`e'`, with $`\Psi` the smooth
function $`\psi \circ e'` on {lean}`M`, extended by $`0`. Let {lean}`t` be a trivialization of
{lean}`E`, {lean}`ρ` a smooth function supported in its base set and equal to $`1` on
$`e'^{-1}(\operatorname{supp}(\psi))`, and $`(b_k)` a basis of {lean}`V`. There is a constant $`C`
such that for every smooth section $`u` of {lean}`E`,

$`\|L_t(\varphi \cdot (\chi \ell(t'(P(\Psi u))) \circ e^{-1}))\| \le C \sum_k \|L_s(\psi \cdot (\rho\, b_k^*(t(u)) \circ {e'}^{-1}))\|`.
-/
theorem exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e'.symm y) = 1) (b : Module.Basis ι ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ
          (t'.cutoffFrameCoeff χ hχ ℓ (P (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1) • u))))‖ ≤
        C * ∑ k, ‖Ls (e'.cutoffPushforwardSchwartz he' ψ
          (t.cutoffFrameCoeff ρ hρ (b.coord k).toContinuousLinearMap u))‖ := by
  -- The scalar estimate for each matrix entry `f ↦ χ ℓ(t' (P (f · ρ t⁻¹ b_k)))`.
  choose C hC using fun k ↦
    exists_norm_cutoffPushforwardSchwartz_apply_mulLeft_le
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ρ hρ (b k) t' χ hχ ℓ) hLs
      hcov Lt hq he he' φ ψ
  refine ⟨∑ k, |C k|, fun u ↦ ?_⟩
  -- `ρ = 1` wherever `Ψ = ψ ∘ e'` does not vanish.
  have hΨρ (x : M) (hx : e'.cutoffPullback he' ψ 1 x ≠ 0) : ρ x = 1 := by
    obtain ⟨y, hy, rfl⟩ := e'.tsupport_cutoffPullback_subset he' ψ 1 (subset_tsupport _ hx)
    exact hρψ y hy
  rw [t.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection ρ hρ _ hΨρ b u, map_sum, map_sum,
    map_sum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  -- Each term is the `k`-th matrix entry applied to `Ψ · ρ b_k*(t u)`.
  rw [← sectionEntry_apply_eq_cutoffFrameCoeff]
  refine (hC k _).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ k)

/-- *Patching in one chart for operators between bundles, near a compact set.* Let {lean}`P`,
{lean}`Ls` and {lean}`Lt` be as in
{name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`, {lean}`φ` a cutoff
in a chart {lean}`e`, and $`K \subseteq M` a set such that $`P(u)` and $`P(v)` agree on
$`e^{-1}(\operatorname{supp}(\varphi))` whenever the sections $`u` and $`v` agree on {lean}`K`. Let
$`\psi_i` be finitely many cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on
{lean}`M`, extended by $`0`, add up to $`1` on {lean}`K`, with trivializations $`t_i` of {lean}`E`
and smooth functions $`\rho_i` supported in their base sets and equal to $`1` on
$`{e'_i}^{-1}(\operatorname{supp}(\psi_i))`. Let $`(b_k)` be a basis of {lean}`V`. For a
trivialization {lean}`t'` of {lean}`F` with a cutoff {lean}`χ` and a functional {lean}`ℓ` on
{lean}`W`, there is a constant $`C` such that every smooth section $`u` of {lean}`E` satisfies

$`\|L_t(\varphi \cdot (\chi \ell(t'(P(u))) \circ e^{-1}))\| \le C \sum_i \sum_k \|L_s(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1}))\|`.

For $`K = M` the agreement hypothesis is automatic
({forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`). For a properly
supported {lean}`P`, a compact such {lean}`K` exists
({name}`TauCeti.IsSectionProperlySupported.exists_isCompact_forall_eqOn`), so {lean}`M` need not be
compact. -/
theorem exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {K : Set M}
    (hPK : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ x ∈ K, u x = v x) → ∀ x ∈ e.symm '' tsupport φ, P u x = P v x)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
          ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  choose C hC using fun i ↦
    exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le hP hLs hcov Lt hq he (he' i) φ
      t' χ hχ ℓ (ψ i) (t i) (ρ i) (hρ i) (hρψ i) b
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  -- Since `u = ∑ᵢ Ψᵢ u` on `K`, the reading of `P u` is the sum of the readings of `P (Ψᵢ u)`,
  -- and each piece is estimated in the chart `e'ᵢ`.
  have hu : e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (P u)) =
      ∑ i, e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ
        (P (ContMDiffMap.ofReal ((e' i).cutoffPullback (he' i) (ψ i) 1) • u))) := by
    rw [← map_sum, ← map_sum, ← map_sum]
    ext y
    rw [cutoffPushforwardSchwartz_apply, cutoffPushforwardSchwartz_apply]
    by_cases hy : y ∈ tsupport φ
    · refine congrArg _ ?_
      rw [Trivialization.cutoffFrameCoeff_apply, Trivialization.cutoffFrameCoeff_apply,
        hPK u _ (fun x hx ↦ ?_) _ (mem_image_of_mem _ hy)]
      simp [ContMDiffSection.smul_apply_of_normedAlgebra, ← Finset.sum_smul,
        ← Complex.ofReal_sum, hψ x hx]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [hu, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hC i u).trans ?_)
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
    (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- *Patching in one chart for operators between bundles.* Let {lean}`P`, {lean}`Ls` and {lean}`Lt`
be as in {name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`, and let
$`\psi_i` be finitely many cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on
{lean}`M`, extended by $`0`, add up to $`1`, with trivializations $`t_i` of {lean}`E` and smooth
functions $`\rho_i` supported in their base sets and equal to $`1` on
$`{e'_i}^{-1}(\operatorname{supp}(\psi_i))`. Let $`(b_k)` be a basis of {lean}`V`. For a cutoff
{lean}`φ` in a chart {lean}`e`, a trivialization {lean}`t'` of {lean}`F` with a cutoff {lean}`χ` and
a functional {lean}`ℓ` on {lean}`W`, there is a constant $`C` such that every smooth section $`u` of
{lean}`E` satisfies

$`\|L_t(\varphi \cdot (\chi \ell(t'(P(u))) \circ e^{-1}))\| \le C \sum_i \sum_k \|L_s(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1}))\|`.
-/
theorem exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) {κ : Type*} [Fintype κ]
    {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
          ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn hP hLs hcov Lt hq he φ
    (K := univ) (fun u v huv _ _ ↦ by rw [ContMDiffSection.ext fun x ↦ huv x (mem_univ x)]) t' χ
    hχ ℓ he' ψ (fun x _ ↦ hψ x) t ρ hρ hρψ b

/-- *Patching chart estimates for operators between bundles.* Let {lean}`P`, {lean}`Ls` and
{lean}`Lt` be as in {name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`,
and let $`\psi_i` be finitely many cutoffs in charts $`e'_i` whose readings
$`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add up to $`1`, which forces {lean}`M`
to be compact, with trivializations $`t_i` of {lean}`E` and smooth functions $`\rho_i` supported in
their base sets and equal to $`1` on $`{e'_i}^{-1}(\operatorname{supp}(\psi_i))`. Let $`(b_k)` be a
basis of {lean}`V`. For finitely many cutoffs $`\varphi_j` in charts $`e_j`, trivializations $`t'_j`
of {lean}`F` with cutoffs $`\chi_j` and finitely many functionals $`\mathcal{l}_l` on {lean}`W`,
there is a constant $`C` such that every smooth section $`u` of {lean}`E` satisfies

$`\sum_j \sum_l \|L_t(\varphi_j \cdot (\chi_j \ell_l(t'_j(P(u))) \circ e_j^{-1}))\| \le C \sum_i \sum_k \|L_s(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1}))\|`.
-/
theorem exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcov : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ m, ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    {ν : Type*} [Fintype ν] {e : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) {μ : Type*} [Fintype μ] (ℓ : μ → W →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j)
          ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
          ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  choose C hC using fun (j : ν) (l : μ) ↦
    exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP hLs hcov Lt hq (he j) (φ j)
      (t' j) (χ j) (hχ j) (ℓ l) he' ψ hψ t ρ hρ hρψ b
  refine ⟨∑ j, ∑ l, C j l, fun u ↦ ?_⟩
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hC j l u

end TauCeti
