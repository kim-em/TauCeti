/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior elliptic estimates between vector bundles

Let $`M` be a σ-compact manifold modelled on $`\mathbb{R}^n`, which need not be compact, let $`E`,
$`F` be smooth complex vector bundles over $`M` with finite-dimensional model fibres $`V` and $`W`,
and let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
$`m` ({name}`TauCeti.IsSectionClassicalElliptic`). A smooth section $`u` of $`E` is read in a chart
$`e` through a cutoff $`\varphi`, a trivialization $`t'` of $`E` with a cutoff $`\chi` supported in
its base set, and a functional $`\mathcal{l}` on $`V`, as the Schwartz function
$`\varphi \cdot (\chi \mathcal{l}(t' u) \circ e^{-1})` on $`\mathbb{R}^n`
({name}`Bundle.Trivialization.cutoffFrameCoeff`). This file proves the *interior elliptic estimate*:
there is a compact set $`K \subseteq M`, depending only on $`P`, $`e` and $`\varphi`, such that for
finitely many cutoffs $`\psi_i` in charts $`e'_i` whose readings $`\psi_i \circ e'_i` on $`M` add up
to $`1` on $`K`, with trivializations $`t_i` of $`F` and a basis $`(c_k)` of $`W`, and a second such
family $`\psi'_i`, $`e''_i`, $`t''_i` for $`E`, with a basis $`(b_k)` of $`V`, for all real $`s` and
$`r` and $`1 < p < \infty` there is a constant $`C` with

$`\|\varphi \cdot (\chi\, \ell(t'(u)) \circ e^{-1})\|_{H^{s + m,p}} \le`
$`C (\sum_i \sum_k \|\psi_i \cdot (\rho_i\, c_k^*(t_i(P(u))) \circ {e'_i}^{-1})\|_{H^{s,p}} +`
$`\sum_i \sum_k \|\psi'_i \cdot (\rho'_i\, b_k^*(t''_i(u)) \circ {e''_i}^{-1})\|_{H^{r,p}})`

for every smooth section $`u` of $`E`
({forward (full := TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add)}`IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`),
and likewise in the Besov norms $`B^s_{p,\infty}`, $`1 \le p \le \infty`, which at $`p = \infty` are
the Hölder–Zygmund norms
({forward}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`).
The order $`s + m` norm of $`u` near the support of $`\varphi` is controlled by the order $`s` norm
of $`P(u)` and an arbitrarily weak norm of $`u`, both on the compact set $`K`, with no global
hypothesis on $`u`. Cutoffs adding up to $`1` on $`K` exist
({name}`IsCompact.exists_sum_cutoffPullback_eq_one`). On a compact manifold, cutoffs adding up to
$`1` everywhere serve for every $`K`, and the estimate is the elliptic estimate
{name (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`.
These are the bundle forms of the scalar interior estimate
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Interior")}`TauCeti.IsClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`.

The proof is the parametrix argument, localized by proper support. A parametrix
$`Q : \Gamma(F) \to \Gamma(E)` of $`P`, of order $`-m`, has $`R = Q \circ P - 1` of every order
$`-N`
({name (full := TauCeti.IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators)}`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`),
so $`u = Q(P(u)) - R(u)`. Both $`Q` and $`R` are properly supported, so near the support of
$`\varphi` the readings of $`Q(P(u))` and $`R(u)` only depend on $`P(u)` and $`u` on a compact set
$`K` ({name}`TauCeti.IsSectionProperlySupported.exists_isCompact_forall_eqOn`), and the
chart-patching estimate for cutoffs adding up to $`1` on $`K`
({name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn`) bounds them
by the readings of $`P(u)` in order $`s` and of $`u` in order $`r`, since $`R` has an order $`-N`
with $`s + m \le r + N`. This is the interior estimate for abstract norms
$`\|\operatorname{Ls}(\cdot)\|`, $`\|\operatorname{Lr}(\cdot)\|` and $`\|\operatorname{Lt}(\cdot)\|`
on $`\mathcal{S}(\mathbb{R}^n, \mathbb{C})`
({name}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn`, of which the
compact case is the instance $`K = \operatorname{univ}`), applied to the $`H^{s,p}` and Besov norms.

## Main results

* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add)}`IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`:
  the interior elliptic estimate in $`H^{s,p}` norms, $`1 < p < \infty`, on a σ-compact manifold.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`:
  the interior elliptic estimate in $`B^s_{p,\infty}` norms, $`1 \le p \le \infty`, on a σ-compact
  manifold.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (4.6)–(4.11),
  (3.32)–(3.34) and §8, and Lecture II, (3.1)–(3.8).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (properly supported operators, parametrices and operators between bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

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

/-- An elliptic operator between bundles on a σ-compact manifold has a parametrix $`Q` of order
$`-m` and a compact set $`K` such that, near the support of a cutoff {lean}`φ` in a chart {lean}`e`,
$`Q` and $`R = Q \circ P - 1` only see their inputs on $`K`; $`R` has every order $`-N`. -/
private theorem IsSectionClassicalElliptic.exists_parametrix_isCompact_forall_eqOn
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators (V := W) (E := F) (W := V) (F := E) (-m),
      (∀ N : ℕ, Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N)) ∧
      ∃ K : Set M, IsCompact K ∧
        (∀ v w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
          (∀ x ∈ K, v x = w x) → ∀ x ∈ e.symm '' tsupport φ, Q v x = Q w x) ∧
        ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          (∀ x ∈ K, u x = v x) → ∀ x ∈ e.symm '' tsupport φ,
            Q (P u) x - u x = Q (P v) x - v x := by
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  obtain ⟨K₁, hK₁, hQK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1
    |>.exists_isCompact_forall_eqOn (e.isCompact_symm_image_tsupport φ)
  obtain ⟨K₂, hK₂, hRK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 (hQN 0).2).1
    |>.exists_isCompact_forall_eqOn (e.isCompact_symm_image_tsupport φ)
  exact ⟨Q, hQ, fun N ↦ (hQN N).2, K₁ ∪ K₂, hK₁.union hK₂,
    fun v w hvw ↦ hQK v w fun x hx ↦ hvw x (Or.inl hx),
    fun u v huv x hx ↦ by simpa using hRK u v (fun x hx ↦ huv x (Or.inr hx)) x hx⟩

/-- *The interior elliptic estimate between bundles, in $`H^{s,p}`.* Let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` between bundles on a σ-compact manifold, and {lean}`φ` a cutoff in a chart {lean}`e`.
There is a compact set $`K \subseteq M` with the following property. Read $`P(u)` through cutoffs
$`\psi_i` in charts $`e'_i` whose readings $`\psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add
up to $`1` on $`K`, trivializations $`t_i` of {lean}`F` with smooth functions $`\rho_i` supported in
their base sets and equal to $`1` on $`{e'_i}^{-1}(\operatorname{supp} \psi_i)`, and a basis
$`(c_k)` of {lean}`W`; read $`u` through a second such family $`\psi'_i`, $`e''_i`, $`t''_i`,
$`\rho'_i` for {lean}`E`, adding up to $`1` on $`K`, with a basis $`(b_k)` of {lean}`V`. For a
trivialization $`t'` of {lean}`E` with a cutoff $`\chi`, a functional $`\mathcal{l}` on {lean}`V`,
$`1 < p < \infty` and all real $`s` and $`r`, there is a constant $`C` such that every smooth
section $`u` of {lean}`E` satisfies

$`\|\varphi \cdot (\chi\, \ell(t'(u)) \circ e^{-1})\|_{H^{s + m,p}} \le`
$`C (\sum_i \sum_k \|\psi_i \cdot (\rho_i\, c_k^*(t_i(P(u))) \circ {e'_i}^{-1})\|_{H^{s,p}} +`
$`\sum_i \sum_k \|\psi'_i \cdot (\rho'_i\, b_k^*(t''_i(u)) \circ {e''_i}^{-1})\|_{H^{r,p}})`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add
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
        (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → ∀ s r : ℝ, ∃ C,
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
              (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖ ≤
            C * (∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
                ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
                  ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap
                    (P u)))‖ +
              ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM r p
                ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
                  ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap
                    u))‖) := by
  obtain ⟨Q, hQ, hQN, K, hK, hQK, hRK⟩ := hPe.exists_parametrix_isCompact_forall_eqOn hP φ
  refine ⟨K, hK, fun t' _ χ hχ ℓ κ _ e' he' ψ hψ t _ ρ hρ hρψ ι _ c κ' _ e'' he'' ψ' hψ' t'' _ ρ'
    hρ' hρψ' ι' _ b p _ hp hp_top s r ↦ ?_⟩
  -- `R` has an order `-N` with `s + m ≤ r + N`.
  have hN : s + m ≤ r - -(⌈s + m - r⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (s + m - r)]
  exact exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn hQ (hQN _)
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s p)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs hp hp_top s)
    (SchwartzMap.toBesselPotentialSpaceCLM_injective r p)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs hp hp_top r)
    _ (fun a ha ↦ ha.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le
      (sub_neg_eq_add s m).ge hp hp_top)
    -- `Op(a)` maps `H^{r,p}` to `H^{r + N,p}`, which embeds into `H^{s + m,p}`.
    (fun a ha ↦ ha.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le hN
      hp hp_top) he φ hQK hRK t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b

/-- *The interior elliptic estimate between bundles, in Besov and Hölder–Zygmund norms.* Let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` between bundles on a σ-compact manifold, and {lean}`φ` a cutoff in a chart {lean}`e`.
There is a compact set $`K \subseteq M` with the following property. Read $`P(u)` and $`u` through
two families of cutoffs $`\psi_i`, $`\psi'_i` in charts adding up to $`1` on $`K`, with
trivializations $`t_i` of {lean}`F` and $`t''_i` of {lean}`E` and bases $`(c_k)` of {lean}`W` and
$`(b_k)` of {lean}`V`, as in
{name}`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`.
For a trivialization $`t'` of {lean}`E` with a cutoff $`\chi`, a functional $`\mathcal{l}` on
{lean}`V`, $`1 \le p \le \infty` and all real $`s` and $`r`, there is a constant $`C` such that
every smooth section $`u` of {lean}`E` satisfies

$`\|\varphi \cdot (\chi\, \ell(t'(u)) \circ e^{-1})\|_{B^{s + m}_{p,\infty}} \le`
$`C (\sum_i \sum_k \|\psi_i \cdot (\rho_i\, c_k^*(t_i(P(u))) \circ {e'_i}^{-1})\|_{B^s_{p,\infty}} +`
$`\sum_i \sum_k \|\psi'_i \cdot (\rho'_i\, b_k^*(t''_i(u)) \circ {e''_i}^{-1})\|_{B^r_{p,\infty}})`.

For $`p = \infty` these are the Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add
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
        (β : ContDiffBump (0 : CoordinateSpace n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s r : ℝ), ∃ C,
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ‖SchwartzMap.toBesovSpaceCLM ℂ β (s + m) p ∞
              (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖ ≤
            C * (∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β s p ∞
                ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
                  ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap
                    (P u)))‖ +
              ∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β r p ∞
                ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
                  ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap
                    u))‖) := by
  obtain ⟨Q, hQ, hQN, K, hK, hQK, hRK⟩ := hPe.exists_parametrix_isCompact_forall_eqOn hP φ
  refine ⟨K, hK, fun t' _ χ hχ ℓ κ _ e' he' ψ hψ t _ ρ hρ hρψ ι _ c κ' _ e'' he'' ψ' hψ' t'' _ ρ'
    hρ' hρψ' ι' _ b β p _ s r ↦ ?_⟩
  -- `R` has an order `-N` with `s + m ≤ r + N`.
  have hN : s + m ≤ r - -(⌈s + m - r⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (s + m - r)]
  exact exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn hQ (hQN _)
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β s p ∞)
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β r p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β r p ∞)
    _ (fun a ha ↦ ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le_of_le β
      (sub_neg_eq_add s m).ge p)
    -- `Op(a)` maps `B^r_{p,∞}` to `B^{r + N}_{p,∞}`, which embeds into `B^{s + m}_{p,∞}`.
    (fun a ha ↦ ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le_of_le β hN p)
    he φ hQK hRK t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b

end TauCeti
