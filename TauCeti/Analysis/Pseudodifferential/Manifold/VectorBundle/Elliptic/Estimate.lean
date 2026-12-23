/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Besov
public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic estimate between vector bundles on a compact manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector bundles
over $`M` with finite-dimensional model fibres $`V` and $`W`, and let $`P : \Gamma(E) \to \Gamma(F)`
be a linear map between their smooth sections. A smooth section $`u` of $`E` is read through
finitely many cutoffs $`\psi_i` in charts $`e'_i`, whose readings $`\psi_i \circ e'_i` on $`M` add
up to $`1`, trivializations $`t_i` of $`E` and a basis $`(b_k)` of $`V`: its readings are the
Schwartz functions $`\psi_i \cdot (\rho_i \, b_k^*(t_i(u)) \circ (e'_i)^{-1})` on $`\mathbb{R}^n`,
where $`\rho_i(b_k)\cdot(t_i(u))` is the cut-off frame coefficient
({name}`Bundle.Trivialization.cutoffFrameCoeff`). For $`1 < p < \infty` the norm
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i \, b_k^*(t_i(u)) \circ (e'_i)^{-1})\|_{H^{s,p}}` defines the
Bessel-potential space $`H^{s,p}(M; E)` up to equivalence, and the same sum of $`B^s_{p,\infty}`
norms the Besov space $`B^s_{p,\infty}(M; E)`, for $`1 \le p \le \infty`; at $`p = \infty` it is the
Hölder–Zygmund space $`\mathcal{C}^s(M; E)`.

Suppose that $`P` has a *left parametrix* of order $`-m` modulo order $`-N`: a classical
pseudodifferential operator $`Q : \Gamma(F) \to \Gamma(E)` of order $`-m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`) such that $`Q \circ P - 1` has order
$`-N`. This file proves the *elliptic estimate* for $`P` in these norms: for real $`s` and $`r` with
$`s + m \le r + N` there is a constant $`C` such that every smooth section $`u` of $`E` satisfies

$`\|u\|_{s + m} \le C (\|P u\|_s + \|u\|_r)`

({forward (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`
and
{forward (full := TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add)}`exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`,
in the namespace TauCeti, where the left side may be read through any finite family of charts,
trivializations and functionals). Elliptic classical pseudodifferential operators of order $`m`
between bundles over a compact manifold have such parametrices for every $`N` (Hörmander, §18.1),
and for them the estimate holds for all real $`s` and $`r`. Only the existence of $`Q` is used, so
the estimate also applies to operators which are invertible modulo lower order only on the left. The
lower-order term cannot be dropped: on the circle, the Laplacian kills the constant function $`1`,
whose norms are positive.

The proof is the parametrix argument, $`u = Q(P(u)) - R(u)` with $`R = Q \circ P - 1`. The mapping
estimates between bundles bound $`Q(P(u))` in order $`s + m` by $`P(u)` in order $`s`, and $`R(u)`
in order $`r + N` by $`u` in order $`r`; the space of order $`r + N` embeds continuously into the
space of order $`s + m`. As for the mapping estimates
({name}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`), the argument is
carried out once for abstract norms $`\|L_s(\cdot)\|`, $`\|L_r(\cdot)\|` and $`\|L_t(\cdot)\|` on
$`\mathcal{S}(\mathbb{R}^n, \mathbb{C})`, and for a single target reading near the support of a
cutoff $`\varphi`, with cutoffs adding up to $`1` only on a set $`K` on which $`Q` and $`R` see
their inputs
({forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn`). The
elliptic estimate is its case $`K = \operatorname{univ}`, summed over finitely many target readings
({forward}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`); the general
case gives the interior estimate on a noncompact manifold. This is the bundle form of the scalar
elliptic estimate
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Estimate")}`TauCeti.IsClassicalElliptic.exists_sum_norm_cutoffPushforwardSchwartz_le_add`.

## Main results

* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn`: the
  parametrix estimate for abstract norms, for readings adding up to $`1` on a set $`K` on which the
  parametrix and its remainder see their inputs.
* {forward}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`: the elliptic
  estimate for abstract norms on the readings of frame coefficients.
* {forward (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`:
  the elliptic estimate $`\|u\|_{H^{s + m,p}} \le C (\|P(u)\|_{H^{s,p}} + \|u\|_{H^{r,p}})`,
  $`1 < p < \infty`.
* {forward}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`:
  the elliptic estimate
  $`\|u\|_{B^{s + m}_{p,\infty}} \le C (\|P(u)\|_{B^s_{p,\infty}} + \|u\|_{B^r_{p,\infty}})`,
  $`1 \le p \le \infty`, which at $`p = \infty` is the Hölder–Zygmund estimate.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §4,
  (4.6)–(4.11) (elliptic estimates from a parametrix), (3.32)–(3.34) (Zygmund spaces) and §8
  (operators between bundles), and Lecture II, (3.1)–(3.8) (the $`H^{s,p}` estimates).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 and §19.2.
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
  {m N : ℝ}

/-- *The interior elliptic estimate between bundles, for abstract norms.* Let {lean}`Ls`, {lean}`Lr`
and {lean}`Lt` be linear maps out of $`\mathcal{S}(\mathbb{R}^n, \mathbb{C})` into normed spaces,
with {lean}`Ls` and {lean}`Lr` injective and every localized change of variables bounded in
$`\|L_s(\cdot)\|` and in $`\|L_r(\cdot)\|`. Suppose that for every symbol $`a` with compact spatial
support, $`\|L_t(\operatorname{Op}(a)(w))\| \le A \|L_s(w)\|` when $`a` has order $`-m`, and
$`\|L_t(\operatorname{Op}(a)(w))\| \le A \|L_r(w)\|` when $`a` has order $`-N`. Let
$`P : \Gamma(E) \to \Gamma(F)` be linear with a left parametrix $`Q : \Gamma(F) \to \Gamma(E)`, a
classical pseudodifferential operator of order $`-m` such that $`R = Q \circ P - 1` has order $`-N`.

Let {lean}`φ` be a cutoff in a chart {lean}`e`, and $`K \subseteq M` a set such that $`Q(v)` and
$`Q(w)` agree on $`e^{-1}(\operatorname{supp}(\varphi))` whenever $`v` and $`w` agree on {lean}`K`,
and likewise for $`R`. Read $`P(u)` through cutoffs $`\psi_i` in charts $`e'_i` whose readings
$`\psi_i \circ e'_i` on {lean}`M` add up to $`1` on {lean}`K`, trivializations $`t_i` of {lean}`F`
with smooth functions $`\rho_i` supported in their base sets and equal to $`1` on
$`(e'_i)^{-1}(\operatorname{supp}(\psi_i))`, and a basis $`(c_k)` of {lean}`W`; read $`u` through a
second such family $`\psi'_i`, $`e''_i`, $`t''_i`, $`\rho'_i` for {lean}`E`, with a basis $`(b_k)`
of {lean}`V`. For a trivialization {lean}`t'` of {lean}`E` with a cutoff {lean}`χ` and a functional
{lean}`ℓ` on {lean}`V`, there is a constant $`C` such that every smooth section $`u` of {lean}`E`
satisfies

$`\|L_t(\varphi \cdot (\chi \, \ell(t'(u)) \circ e^{-1}))\| \le`
$`C (\sum_i \sum_k \|L_s(\psi_i \cdot (\rho_i \, c_k^*(t_i(P(u))) \circ (e'_i)^{-1}))\| +`
$`\sum_i \sum_k \|L_r(\psi'_i \cdot (\rho'_i \, b_k^*(t''_i(u)) \circ (e''_i)^{-1}))\|)`. -/
theorem exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn
    {Xs Xr Y Gs Gr Gt : Type*} [NormedAddCommGroup Xs] [NormedSpace ℂ Xs]
    [NormedAddCommGroup Xr] [NormedSpace ℂ Xr] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FunLike Gs 𝓢(CoordinateSpace n, ℂ) Xs] [LinearMapClass Gs ℂ 𝓢(CoordinateSpace n, ℂ) Xs]
    [FunLike Gr 𝓢(CoordinateSpace n, ℂ) Xr] [LinearMapClass Gr ℂ 𝓢(CoordinateSpace n, ℂ) Xr]
    [FunLike Gt 𝓢(CoordinateSpace n, ℂ) Y] [LinearMapClass Gt ℂ 𝓢(CoordinateSpace n, ℂ) Y]
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N))
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcovs : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    {Lr : Gr} (hLr : Function.Injective Lr)
    (hcovr : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Lr v‖ ≤ C * ‖Lr u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ (-m), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    (hqN : ∀ a : Symbol n ℂ ℂ (-N), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Lr w‖)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {K : Set M}
    (hQK : ∀ v w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      (∀ x ∈ K, v x = w x) → ∀ x ∈ e.symm '' tsupport φ, Q v x = Q w x)
    (hRK : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ x ∈ K, u x = v x) → ∀ x ∈ e.symm '' tsupport φ, Q (P u) x - u x = Q (P v) x - v x)
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1)
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
    {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ))
    (hψ' : ∀ x ∈ K, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1)
    (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
    (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet)
    (hρψ' : ∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1)
    {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖ ≤
        C * (∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖ +
          ∑ i, ∑ k, ‖Lr ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
            ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖) := by
  -- The mapping estimates for `Q`, from order `s` to order `s + m`, and for `R = Q ∘ P - 1`, near
  -- the support of `φ`.
  obtain ⟨A, hA⟩ := exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn hQ hLs
    hcovs Lt hq he φ hQK t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c
  obtain ⟨B, hB⟩ := exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum_of_eqOn hQP hLr
    hcovr Lt hqN he φ (fun u v huv x hx ↦ by simpa using hRK u v huv x hx) t' χ hχ ℓ he'' ψ' hψ'
    t'' ρ' hρ' hρψ' b
  set R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    Q ∘ₗ P - LinearMap.id with hRdef
  refine ⟨|A| + |B|, fun u ↦ ?_⟩
  set X := ∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
    ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖
  set Y := ∑ i, ∑ k, ‖Lr ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
    ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- The reading of `u = Q (P u) - R u` is split accordingly.
  have hsplit : u = Q (P u) - R u := by simp [hRdef]
  calc ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u))‖
      ≤ ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (Q (P u))))‖ +
          ‖Lt (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (R u)))‖ := by
        conv_lhs => rw [hsplit, map_sub, map_sub, map_sub]
        exact norm_sub_le _ _
    _ ≤ A * X + B * Y := add_le_add (hA (P u)) (hB u)
    _ ≤ |A| * X + |B| * Y := by gcongr <;> exact le_abs_self _
    _ ≤ (|A| + |B|) * (X + Y) := by
        have := mul_nonneg (abs_nonneg A) hY
        have := mul_nonneg (abs_nonneg B) hX
        nlinarith

/-- *The elliptic estimate between bundles, for abstract norms.* Let {lean}`Ls`, {lean}`Lr` and
{lean}`Lt` be linear maps out of $`\mathcal{S}(\mathbb{R}^n, \mathbb{C})` into normed spaces, with
{lean}`Ls` and {lean}`Lr` injective and every localized change of variables bounded in
$`\|L_s(\cdot)\|` and in $`\|L_r(\cdot)\|`. Suppose that for every symbol $`a` with compact spatial
support, $`\|L_t(\operatorname{Op}(a)(w))\| \le A \|L_s(w)\|` when $`a` has order $`-m`, and
$`\|L_t(\operatorname{Op}(a)(w))\| \le A \|L_r(w)\|` when $`a` has order $`-N`. Let
$`P : \Gamma(E) \to \Gamma(F)` be linear with a left parametrix $`Q : \Gamma(F) \to \Gamma(E)`, a
classical pseudodifferential operator of order $`-m` such that $`Q \circ P - 1` has order $`-N`.

Read $`P(u)` through cutoffs $`\psi_i` in charts $`e'_i` whose readings $`\psi_i \circ e'_i` on
{lean}`M` add up to $`1`, trivializations $`t_i` of {lean}`F` with smooth functions $`\rho_i`
supported in their base sets and equal to $`1` on $`(e'_i)^{-1}(\operatorname{supp}(\psi_i))`, and a
basis $`(c_k)` of {lean}`W`; read $`u` through a second such family $`\psi'_i`, $`e''_i`, $`t''_i`,
$`\rho'_i` for {lean}`E`, with a basis $`(b_k)` of {lean}`V`. For finitely many cutoffs $`\varphi_j`
in charts $`e_j`, trivializations $`t'_j` of {lean}`E` with cutoffs $`\chi_j` and finitely many
functionals $`\mathcal{l}_l` on {lean}`V`, there is a constant $`C` such that every smooth section
$`u` of {lean}`E` satisfies

$`\sum_j \sum_l \|L_t(\varphi_j \cdot (\chi_j \, \ell_l(t'_j(u)) \circ e_j^{-1}))\| \le`
$`C (\sum_i \sum_k \|L_s(\psi_i \cdot (\rho_i \, c_k^*(t_i(P(u))) \circ (e'_i)^{-1}))\| +`
$`\sum_i \sum_k \|L_r(\psi'_i \cdot (\rho'_i \, b_k^*(t''_i(u)) \circ (e''_i)^{-1}))\|)`. -/
theorem exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
    {Xs Xr Y Gs Gr Gt : Type*} [NormedAddCommGroup Xs] [NormedSpace ℂ Xs]
    [NormedAddCommGroup Xr] [NormedSpace ℂ Xr] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FunLike Gs 𝓢(CoordinateSpace n, ℂ) Xs] [LinearMapClass Gs ℂ 𝓢(CoordinateSpace n, ℂ) Xs]
    [FunLike Gr 𝓢(CoordinateSpace n, ℂ) Xr] [LinearMapClass Gr ℂ 𝓢(CoordinateSpace n, ℂ) Xr]
    [FunLike Gt 𝓢(CoordinateSpace n, ℂ) Y] [LinearMapClass Gt ℂ 𝓢(CoordinateSpace n, ℂ) Y]
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N))
    {Ls : Gs} (hLs : Function.Injective Ls)
    (hcovs : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Ls v‖ ≤ C * ‖Ls u‖)
    {Lr : Gr} (hLr : Function.Injective Lr)
    (hcovr : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖Lr v‖ ≤ C * ‖Lr u‖)
    (Lt : Gt) (hq : ∀ a : Symbol n ℂ ℂ (-m), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Ls w‖)
    (hqN : ∀ a : Symbol n ℂ ℂ (-N), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Lr w‖)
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
    {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j)
          ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) u))‖ ≤
        C * (∑ i, ∑ k, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖ +
          ∑ i, ∑ k, ‖Lr ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
            ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖) := by
  -- Each reading is the `K = univ` case of the interior estimate.
  choose C hC using fun (j : ν) (l : μ) ↦
    exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add_of_eqOn hQ hQP hLs hcovs hLr
      hcovr Lt hq hqN (he j) (φ j) (K := univ)
      (fun v w hvw _ _ ↦ by rw [ContMDiffSection.ext fun x ↦ hvw x (mem_univ x)])
      (fun u v huv _ _ ↦ by rw [ContMDiffSection.ext fun x ↦ huv x (mem_univ x)]) (t' j) (χ j)
      (hχ j) (ℓ l) he' ψ (fun x _ ↦ hψ x) t ρ hρ hρψ c he'' ψ' (fun x _ ↦ hψ' x) t'' ρ' hρ'
      hρψ' b
  refine ⟨∑ j, ∑ l, C j l, fun u ↦ ?_⟩
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hC j l u

/-- *The elliptic estimate between bundles, in $`H^{s,p}`.* Let $`P : \Gamma(E) \to \Gamma(F)` be
linear with a left parametrix $`Q : \Gamma(F) \to \Gamma(E)`, a classical pseudodifferential
operator of order $`-m` such that $`Q \circ P - 1` has order $`-N`. Read $`P(u)` and $`u` through
two families of cutoffs $`\psi_i`, $`\psi'_i` in charts, adding up to $`1` on {lean}`M`, with
trivializations $`t_i` of {lean}`F` and $`t''_i` of {lean}`E` and bases $`(c_k)` of {lean}`W` and
$`(b_k)` of {lean}`V`, as in
{name}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`. For finitely many
target readings $`\varphi_j \cdot (\chi_j \mathcal{l}_l(t'_j u) \circ e_j^{-1})` of $`u`,
$`1 < p < \infty` and real {lean}`s`, {lean}`r` with $`s + m \le r + N`, there is a constant $`C`
such that every smooth section $`u` of {lean}`E` satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \, \ell_l(t'_j(u)) \circ e_j^{-1})\|_{H^{s + m,p}} \le`
$`C (\sum_i \sum_k \|\psi_i \cdot (\rho_i \, c_k^*(t_i(P(u))) \circ (e'_i)^{-1})\|_{H^{s,p}} +`
$`\sum_i \sum_k \|\psi'_i \cdot (\rho'_i \, b_k^*(t''_i(u)) \circ (e''_i)^{-1})\|_{H^{r,p}})`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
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
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {s r : ℝ} (hsr : s + m ≤ r + N) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) u))‖ ≤
        C * (∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
            ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
              ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖ +
          ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM r p
            ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
              ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖) := by
  have hN : s + m ≤ r - -N := by rwa [sub_neg_eq_add]
  refine exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add hQ hQP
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
      hp hp_top) he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b

/-- *The elliptic estimate between bundles, in Besov and Hölder–Zygmund norms.* Let
$`P : \Gamma(E) \to \Gamma(F)` be linear with a left parametrix $`Q : \Gamma(F) \to \Gamma(E)`, a
classical pseudodifferential operator of order $`-m` such that $`Q \circ P - 1` has order $`-N`.
Read $`P(u)` and $`u` through two families of cutoffs $`\psi_i`, $`\psi'_i` in charts, adding up to
$`1` on {lean}`M`, with trivializations $`t_i` of {lean}`F` and $`t''_i` of {lean}`E` and bases
$`(c_k)` of {lean}`W` and $`(b_k)` of {lean}`V`, as in
{name}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`. For finitely many
target readings $`\varphi_j \cdot (\chi_j \mathcal{l}_l(t'_j u) \circ e_j^{-1})` of $`u`,
$`1 \le p \le \infty` and real {lean}`s`, {lean}`r` with $`s + m \le r + N`, there is a constant
$`C` such that every smooth section $`u` of {lean}`E` satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \, \ell_l(t'_j(u)) \circ e_j^{-1})\|_{B^{s + m}_{p,\infty}} \le`
$`C (\sum_i \sum_k \|\psi_i \cdot (\rho_i \, c_k^*(t_i(P(u))) \circ (e'_i)^{-1})\|_{B^s_{p,\infty}} +`
$`\sum_i \sum_k \|\psi'_i \cdot (\rho'_i \, b_k^*(t''_i(u)) \circ (e''_i)^{-1})\|_{B^r_{p,\infty}})`.

For $`p = \infty` these are the Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}`. -/
theorem exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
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
    (β : ContDiffBump (0 : CoordinateSpace n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s r : ℝ}
    (hsr : s + m ≤ r + N) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (s + m) p ∞
          ((e j).cutoffPushforwardSchwartz (he j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) u))‖ ≤
        C * (∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β s p ∞
            ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
              ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord k).toContinuousLinearMap (P u)))‖ +
          ∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β r p ∞
            ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
              ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord k).toContinuousLinearMap u))‖) := by
  have hN : s + m ≤ r - -N := by rwa [sub_neg_eq_add]
  refine exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add hQ hQP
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
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b

end TauCeti
