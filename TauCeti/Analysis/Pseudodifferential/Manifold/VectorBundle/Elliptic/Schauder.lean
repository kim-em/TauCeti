/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Zygmund.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Interior
import scripts.DocRoles

set_option doc.verso true

/-!
# Schauder estimates between vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector bundles
over $`M` with finite-dimensional model fibres $`V` and $`W`, and let $`P : \Gamma(E) \to \Gamma(F)`
be an elliptic classical pseudodifferential operator of integer order $`m`, for instance an elliptic
differential operator. A smooth section $`u` of $`E` is read in a chart $`e` through a cutoff
$`\varphi`, a trivialization $`t'` of $`E` with a cutoff $`\chi` supported in its base set, and a
functional $`\mathcal{l}` on $`V`, as the Schwartz function
$`\varphi \cdot (\chi \mathcal{l}(t' u) \circ e^{-1})` on $`\mathbb{R}^n`. For integers $`k \ge 0`
and $`k' = k + m \ge 0` and $`0 < \alpha < 1`, this file proves the *Schauder estimates* in the
Hölder norms $`\|f\|_{C^{k,\alpha}} = \sum_{i \le k} \|D^i f\|_\infty + [D^k f]_\alpha` of these
readings: the $`C^{k',\alpha}` norm of the readings of $`u` is bounded by the $`C^{k,\alpha}` norms
of the readings of $`P(u)` and an arbitrarily weak norm of $`u`, the Hölder–Zygmund norm
$`\|\cdot\|_{B^r_{\infty,\infty}}` for any real $`r`.

A Schwartz function $`f` lies in the Hölder–Zygmund space
$`\mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}` ({name}`SchwartzMap.toBesovSpaceCLM`), and
its image under the identification $`\mathcal{C}^{k+\alpha} \to C_b^{k,\alpha}`
({name}`TauCeti.BesovSpace.toCkHolderSpace`) is $`f` itself as a bounded $`C^{k,\alpha}` map, since
a continuous function is determined by its tempered distribution
({name}`TauCeti.BesovSpace.coe_toCkHolderSpace_eq_of_toDistr_eq`). The $`C^{k,\alpha}` norm of $`f`
is the norm of this element, and the estimates are stated with it.

* On a σ-compact manifold there is a compact set $`K \subseteq M`, depending only on $`P`, $`e` and
  $`\varphi`, such that for readings of $`P(u)` and of $`u` through cutoffs adding up to $`1` on
  $`K`,

  $`\|\varphi \cdot (\chi \ell(t'(u)) \circ e^{-1})\|_{C^{k',\alpha}} \le`
  $`C \left(\sum_i \sum_j \|\psi_i \cdot (\rho_i c_j^*(t_i(P(u))) \circ e'^{-1}_i)\|_{C^{k,\alpha}} + \right.`
  $`\left. \sum_i \sum_j \|\psi'_i \cdot (\rho'_i b_j^*(t''_i(u)) \circ e''^{-1}_i)\|_{B^r_{\infty,\infty}}\right)`

  for every smooth section $`u` of $`E`
  ({forward}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toCkHolderSpace_le_add`):
  the *interior Schauder estimate*, with no global hypothesis on $`u`.
* For an operator $`P` with a left parametrix $`Q` of order $`-m`, $`Q \circ P - 1` having order
  $`-N`, and cutoffs adding up to $`1` on all of $`M`, the same estimate bounds any finite sum of
  readings of $`u` in $`C^{k',\alpha}`, for $`k + \alpha + m \le r + N`
  ({forward}`TauCeti.exists_sum_norm_toCkHolderSpace_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`).
  On a compact manifold an elliptic operator has such a parametrix for every $`N`, and this is the
  global Schauder estimate.

Both are deduced from the corresponding estimates in the Hölder–Zygmund norms of order $`k + \alpha`
and $`k' + \alpha`
({name}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`,
{name}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`),
since for $`0 < \alpha < 1` the Hölder–Zygmund norm $`\|\cdot\|_{B^{k+\alpha}_{\infty,\infty}}` and
the Hölder norm $`\|\cdot\|_{C^{k,\alpha}}` are equivalent:
{name}`TauCeti.BesovSpace.toCkHolderSpace` is an isomorphism, with inverse
{name}`TauCeti.BesovSpace.ofCkHolderSpace` ({name}`TauCeti.BesovSpace.ckHolderSpaceEquiv`). The
orders must be integers for the Hölder norms to apply on both sides, which is why $`m` is.

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toCkHolderSpace_le_add`:
  the interior Schauder estimate between bundles on a σ-compact manifold.
* {forward}`TauCeti.exists_sum_norm_toCkHolderSpace_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`:
  the Schauder estimate between bundles for an operator with a left parametrix, with cutoffs adding
  up to $`1` on the whole manifold.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (3.32)–(3.34) and (4.6)–(4.11).
* D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer, 2001, §6.1 (interior Schauder estimates).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal NNReal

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
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m N : ℝ} {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- A Hölder–Zygmund estimate of order $`k + \alpha` on the right-hand side becomes a Hölder
estimate: if
$`X \le C \left(\sum_i \sum_j \|g_{ij}\|_{\mathcal{C}^{k+\alpha}} + \sum_i \sum_j a_{ij}\right)`,
then {lean}`X` is at most {lean}`max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1` times the
same sum with each $`g_{ij}` replaced by its $`C^{k,\alpha}` representative. -/
private theorem le_mul_sum_add_sum_of_le_mul (β : ContDiffBump (0 : CoordinateSpace n)) (k : ℕ)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (g : ι → κ → BesovSpace ℂ β (k + α) ∞ ∞) (a : ι' → κ' → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) {X C : ℝ} (h : X ≤ C * (∑ i, ∑ j, ‖g i j‖ + ∑ i, ∑ j, a i j)) :
    X ≤ max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1 *
        (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1 (g i j)‖ + ∑ i, ∑ j, a i j) := by
  have hS : ∑ i, ∑ j, ‖g i j‖ + ∑ i, ∑ j, a i j ≤
      max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1 *
        (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1 (g i j)‖ + ∑ i, ∑ j, a i j) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_) <;>
      rw [Finset.mul_sum] <;> refine Finset.sum_le_sum fun j _ ↦ ?_
    · conv_lhs => rw [← BesovSpace.ofCkHolderSpace_toCkHolderSpace β k hα0 hα1 (g i j)]
      exact ((BesovSpace.ofCkHolderSpace ℂ β k α).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact le_mul_of_one_le_left (ha i j) (le_max_right _ _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul (le_max_left _ _) hS
    (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ha i j))
    (le_max_right _ _))

/-- *The interior Schauder estimate between bundles.* Let $`P : \Gamma(E) \to \Gamma(F)` be an
elliptic classical pseudodifferential operator of order {lean}`m` between bundles on a σ-compact
manifold, and {lean}`φ` a cutoff in a chart {lean}`e`. There is a compact set $`K \subseteq M` with
the following property. Read $`P(u)` and $`u` through two families of cutoffs $`\psi_i`, $`\psi'_i`
in charts adding up to $`1` on $`K`, with trivializations $`t_i` of {lean}`F` and $`t''_i` of
{lean}`E` and bases $`(c_j)` of {lean}`W` and $`(b_j)` of {lean}`V`, as in
{name}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`. For
a trivialization $`t'` of {lean}`E` with a cutoff $`\chi`, a functional $`\mathcal{l}` on {lean}`V`,
natural numbers $`k` and $`k'` with $`k' = k + m`, $`0 < \alpha < 1` and real $`r`, there is a
constant $`C` such that every smooth section $`u` of {lean}`E` satisfies

$`\|\varphi \cdot (\chi \ell(t'(u)) \circ e^{-1})\|_{C^{k',\alpha}} \le`
$`C \left(\sum_i \sum_j \|\psi_i \cdot (\rho_i c_j^*(t_i(P(u))) \circ e'^{-1}_i)\|_{C^{k,\alpha}} + \right.`
$`\left. \sum_i \sum_j \|\psi'_i \cdot (\rho'_i b_j^*(t''_i(u)) \circ e''^{-1}_i)\|_{B^r_{\infty,\infty}}\right)`.
-/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_toCkHolderSpace_le_add
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ K : Set M, IsCompact K ∧
      ∀ (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
        {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) →
      ∀ (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
        (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) →
      ∀ {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
        {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1) →
      ∀ (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
        (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1) →
      ∀ {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V)
        (β : ContDiffBump (0 : CoordinateSpace n)) {k k' : ℕ} (_ : (k' : ℝ) = k + m)
        {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ), ∃ C,
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1 (SchwartzMap.toBesovSpaceCLM ℂ β (k' + α) ∞ ∞
              (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u)))‖ ≤
            C * (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1
                (SchwartzMap.toBesovSpaceCLM ℂ β (k + α) ∞ ∞
                  ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
                    ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord j).toContinuousLinearMap
                      (P u))))‖ +
              ∑ i, ∑ j, ‖SchwartzMap.toBesovSpaceCLM ℂ β r ∞ ∞
                ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
                  ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord j).toContinuousLinearMap
                    u))‖) := by
  obtain ⟨K, hK, hKest⟩ := hPe.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add hP he φ
  refine ⟨K, hK, fun t' _ χ hχ ℓ κ _ e' he' ψ hψ t _ ρ hρ hρψ ι _ c κ' _ e'' he'' ψ' hψ' t'' _ ρ'
    hρ' hρψ' ι' _ b β k k' hk α hα0 hα1 r ↦ ?_⟩
  -- The estimate in the Hölder–Zygmund norms of orders `k + α + m = k' + α` and `k + α`.
  obtain ⟨C, hC⟩ := hKest t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b β ∞
    (k + α) r
  have hkm : (k : ℝ) + α + m = k' + α := by rw [hk]; ring
  refine ⟨‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1‖ *
    (max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1), fun u ↦ ?_⟩
  refine ((BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1).le_opNorm _).trans ?_
  rw [mul_assoc]
  gcongr
  rw [← hkm]
  exact le_mul_sum_add_sum_of_le_mul β k hα0 hα1 _ _ (fun _ _ ↦ norm_nonneg _) (hC u)

/-- *The Schauder estimate between bundles for an operator with a left parametrix.* Let
$`P : \Gamma(E) \to \Gamma(F)` be linear with a left parametrix $`Q : \Gamma(F) \to \Gamma(E)`, a
classical pseudodifferential operator of order $`-m` such that $`Q \circ P - 1` has order $`-N`.
Read $`P(u)` and $`u` through two families of cutoffs $`\psi_i`, $`\psi'_i` in charts, adding up to
$`1` on {lean}`M`, with trivializations $`t_i` of {lean}`F` and $`t''_i` of {lean}`E` and bases
$`(c_j)` of {lean}`W` and $`(b_j)` of {lean}`V`, as in
{name}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`.
For finitely many target readings $`\varphi_j \cdot (\chi_j \mathcal{l}_l(t'_j u) \circ e_j^{-1})`
of $`u`, natural numbers {lean}`k` and {lean}`k'` with $`k' = k + m`, $`0 < \alpha < 1` and real
{lean}`r` with $`k + \alpha + m \le r + N`, there is a constant $`C` such that every smooth section
$`u` of {lean}`E` satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \ell_l(t'_j(u)) \circ e_j^{-1})\|_{C^{k',\alpha}} \le`
$`C \left(\sum_i \sum_j \|\psi_i \cdot (\rho_i c_j^*(t_i(P(u))) \circ e'^{-1}_i)\|_{C^{k,\alpha}} + \right.`
$`\left. \sum_i \sum_j \|\psi'_i \cdot (\rho'_i b_j^*(t''_i(u)) \circ e''^{-1}_i)\|_{B^r_{\infty,\infty}}\right)`.
-/
theorem exists_sum_norm_toCkHolderSpace_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N))
    {ν : Type*} [Fintype ν] {e : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) (t' : ν → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) {μ : Type*} [Fintype μ] (ℓ : μ → V →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1)
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
    {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ))
    (hψ' : ∀ x, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1)
    (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
    (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet)
    (hρψ' : ∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1)
    {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V)
    (β : ContDiffBump (0 : CoordinateSpace n)) {k k' : ℕ} (hk : (k' : ℝ) = k + m) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : k + α + m ≤ r + N) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1
          (SchwartzMap.toBesovSpaceCLM ℂ β (k' + α) ∞ ∞
            ((e j).cutoffPushforwardSchwartz (he j) (φ j)
              ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) u)))‖ ≤
        C * (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1
            (SchwartzMap.toBesovSpaceCLM ℂ β (k + α) ∞ ∞ ((e' i).cutoffPushforwardSchwartz (he' i)
              (ψ i) ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord j).toContinuousLinearMap
                (P u))))‖ +
          ∑ i, ∑ j, ‖SchwartzMap.toBesovSpaceCLM ℂ β r ∞ ∞
            ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
              ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord j).toContinuousLinearMap u))‖) := by
  -- The estimate in the Hölder–Zygmund norms of orders `k + α + m = k' + α` and `k + α`.
  obtain ⟨C, hC⟩ :=
    exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add hQ hQP he φ
      t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b β ∞ hr
  have hkm : (k : ℝ) + α + m = k' + α := by rw [hk]; ring
  refine ⟨‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1‖ *
    (max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1), fun u ↦ ?_⟩
  -- Each target reading has `C^{k',α}` norm at most `‖toCkHolderSpace‖` times its `𝒞^{k'+α}` norm.
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
    (BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1).le_opNorm _).trans ?_
  simp_rw [← Finset.mul_sum]
  rw [mul_assoc]
  gcongr
  rw [← hkm]
  exact le_mul_sum_add_sum_of_le_mul β k hα0 hα1 _ _ (fun _ _ ↦ norm_nonneg _) (hC u)

end TauCeti
