/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Interior
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic estimate on a compact manifold

Let $`P` be a classical pseudodifferential operator of order $`m` on a manifold $`M` modelled on
$`\mathbb{R}^n` ({name}`TauCeti.classicalPseudodifferentialOperators`) which is elliptic
({name}`TauCeti.IsClassicalElliptic`). Let $`\psi_i` be finitely many cutoffs in charts $`e'_i`
whose readings $`\Psi_i = \psi_i \circ e'_i` on $`M` add up to $`1`; this forces $`M` to be compact
({name}`TauCeti.compactSpace_of_forall_sum_cutoffPullback_eq_one`). For $`1 < p < \infty` the norm
$`\sum_i \|\psi_i \cdot (u \circ {e'_i}^{-1})\|_{H^{s,p}}` of a smooth function $`u` defines the
Bessel-potential space $`H^{s,p}(M)` up to equivalence of norms, and
$`\sum_i \|\psi_i \cdot (u \circ {e'_i}^{-1})\|_{B^s_{p,\infty}}` the Besov space
$`B^s_{p,\infty}(M)`, for $`1 \le p \le \infty`; at $`p = \infty` it is the Hölder–Zygmund space
$`\mathcal{C}^s(M)`. This file proves the *elliptic estimate* in these norms: for all real $`s` and
$`r` there is a constant $`C` such that every smooth $`u` on $`M` satisfies

$`\|u\|_{s + m} \le C (\|P u\|_s + \|u\|_r)`

({forward}`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_add` and
{forward}`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesovSpaceCLM_le_add`, where the left side
may be read through any finite family of charts and cutoffs). It is meaningful for $`r < s + m`. The
lower-order term cannot be dropped: on the circle, the Laplacian kills the constant function $`1`,
whose norms are positive.

The estimate follows from a parametrix. For every $`N : \mathbb{N}` there is an operator $`Q` of
order $`-m` such that $`R = Q \circ P - 1` has order $`-N`
({name}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_classicalPseudodifferentialOperators`),
so $`u = Q(P(u)) - R(u)`. The mapping estimates on $`M` bound $`Q(P(u))` in order $`s + m` by
$`P(u)` in order $`s`, and $`R(u)` in order $`r + N` by $`u` in order $`r`. For $`N \ge s + m - r`
the space of order $`r + N` embeds continuously into the space of order $`s + m`. As for the mapping
estimates ({name}`TauCeti.exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum`), the argument is
carried out once for abstract norms $`\|\mathit{Ls}(\cdot)\|`, $`\|\mathit{Lr}(\cdot)\|` and
$`\|\mathit{Lt}(\cdot)\|` on $`\mathcal{S}(\mathbb{R}^n, \mathbb{C})` of the orders $`s`, $`r` and
$`s + m`, given the Euclidean estimates for symbols of orders $`-m` and $`-N` with compact spatial
support ({forward}`TauCeti.IsClassicalElliptic.exists_sum_norm_cutoffPushforwardSchwartz_le_add`);
this gives the Besov estimate. The $`H^{s,p}` estimate is instead the sum over the cutoffs
$`\varphi_j` of the interior elliptic estimate
({name}`TauCeti.IsClassicalElliptic.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add`),
which comes from the same parametrix argument localized by proper support. On a compact manifold
every operator is properly supported ({name}`TauCeti.isProperlySupported_of_compactSpace`), and
cutoffs $`\psi_i` adding up to $`1` everywhere add up to $`1` on whichever compact set the interior
estimate asks for.

The estimate is the a priori half of the regularity theory of an elliptic operator on a compact
manifold. Finiteness of its smooth kernel is proved separately, from Rellich's theorem
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Rellich")}`TauCeti.IsClassicalElliptic.finiteDimensional_ker`).

## Main results

* {forward}`TauCeti.IsClassicalElliptic.exists_sum_norm_cutoffPushforwardSchwartz_le_add`: the
  elliptic estimate for abstract norms on the chart readings.
* {forward}`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_add`: the
  elliptic estimate $`\|u\|_{H^{s + m,p}} \le C (\|P(u)\|_{H^{s,p}} + \|u\|_{H^{r,p}})`,
  $`1 < p < \infty`.
* {forward}`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesovSpaceCLM_le_add`: the elliptic
  estimate
  $`\|u\|_{B^{s + m}_{p,\infty}} \le C (\|P(u)\|_{B^s_{p,\infty}} + \|u\|_{B^r_{p,\infty}})`,
  $`1 \le p \le \infty`, which at $`p = \infty` is the Hölder–Zygmund estimate.
* {forward}`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_add`: the
  $`L^2`-based estimate on all of the Sobolev space $`H^{s + m}(M)` of a chart partition
  ({name}`TauCeti.chartSobolevSpace`), for the extension of $`P` to $`H^{s + m}(M) \to H^s(M)`; both
  sides are continuous, so it follows from the estimate on the dense smooth functions.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §4,
  (4.6)–(4.11) (elliptic estimates from a parametrix), (3.32)–(3.34) (Zygmund spaces), and
  Lecture II, (3.1)–(3.8) (the $`H^{s,p}` estimates).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §19.2.
-/

public section

open Filter Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap Topology BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- *The elliptic estimate on a compact manifold, for abstract norms.* Let {lean}`Ls`, {lean}`Lr`
and {lean}`Lt` be linear maps out of $`\mathcal{S}(\mathbb{R}^n, \mathbb{C})` into normed spaces,
with {lean}`Ls` and {lean}`Lr` injective and every localized change of variables bounded in
$`\|\mathit{Ls}(\cdot)\|` and in $`\|\mathit{Lr}(\cdot)\|`. Suppose that for every symbol $`a` with
compact spatial support, $`\|\mathit{Lt}(\operatorname{Op}(a)(w))\| \le A \|\mathit{Ls}(w)\|` when
$`a` has order $`-m`, and $`\|\mathit{Lt}(\operatorname{Op}(a)(w))\| \le A \|\mathit{Lr}(w)\|` when
$`a` has order $`-N`. Let {lean}`P` be an elliptic classical pseudodifferential operator of order
{lean}`m`, and $`\psi_i` finitely many cutoffs in charts $`e'_i` whose readings
$`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add up to $`1`. For finitely many
cutoffs $`\varphi_j` in charts $`e_j` there is a constant $`C` such that every smooth $`u` on
{lean}`M` satisfies

$`\sum_j \|\mathit{Lt}(\varphi_j \cdot (u \circ e_j^{-1}))\| \le C \left(\sum_i \|\mathit{Ls}(\psi_i \cdot (P(u) \circ {e'_i}^{-1}))\| + \sum_i \|\mathit{Lr}(\psi_i \cdot (u \circ {e'_i}^{-1}))\|\right)`.
-/
theorem IsClassicalElliptic.exists_sum_norm_cutoffPushforwardSchwartz_le_add
    {Xs Xr Y Gs Gr Gt : Type*} [NormedAddCommGroup Xs] [NormedSpace ℂ Xs]
    [NormedAddCommGroup Xr] [NormedSpace ℂ Xr] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FunLike Gs 𝓢(CoordinateSpace n, ℂ) Xs] [LinearMapClass Gs ℂ 𝓢(CoordinateSpace n, ℂ) Xs]
    [FunLike Gr 𝓢(CoordinateSpace n, ℂ) Xr] [LinearMapClass Gr ℂ 𝓢(CoordinateSpace n, ℂ) Xr]
    [FunLike Gt 𝓢(CoordinateSpace n, ℂ) Y] [LinearMapClass Gt ℂ 𝓢(CoordinateSpace n, ℂ) Y]
    (hPe : IsClassicalElliptic m P) {Ls : Gs} (hLs : Function.Injective Ls)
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
    (N : ℕ) (hqN : ∀ a : Symbol n ℂ ℂ (-N), ∀ ha : a.HasCompactSpatialSupport, ∃ A,
      ∀ w, ‖Lt (Symbol.quantizeUniformCLM a ha.isUniform w)‖ ≤ A * ‖Lr w‖)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ j, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j) u)‖ ≤
        C * (∑ i, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖ +
          ∑ i, ‖Lr ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖) := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  -- A parametrix `Q` of order `-m` with `R = Q P - 1` of order `-N`.
  obtain ⟨Q, hQ, -, hR⟩ := hPe.exists_comp_sub_id_mem_classicalPseudodifferentialOperators N
  set R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := Q ∘ₗ P - LinearMap.id with hRdef
  obtain ⟨A, hA⟩ :=
    exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum hQ hLs hcovs Lt hq he φ he' ψ hψ
  obtain ⟨B, hB⟩ :=
    exists_sum_norm_cutoffPushforwardSchwartz_apply_le_sum hR hLr hcovr Lt hqN he φ he' ψ hψ
  refine ⟨|A| + |B|, fun u ↦ ?_⟩
  set X := ∑ i, ‖Ls ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖
  set Y := ∑ i, ‖Lr ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- Each reading of `u = Q (P u) - R u` is split accordingly.
  have hsplit : u = Q (P u) - R u := by simp [hRdef]
  calc ∑ j, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j) u)‖
      ≤ ∑ j, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j) (Q (P u)))‖ +
          ∑ j, ‖Lt ((e j).cutoffPushforwardSchwartz (he j) (φ j) (R u))‖ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        conv_lhs => rw [hsplit, map_sub, map_sub]
        exact norm_sub_le _ _
    _ ≤ A * X + B * Y := add_le_add (hA (P u)) (hB u)
    _ ≤ |A| * X + |B| * Y := by gcongr <;> exact le_abs_self _
    _ ≤ (|A| + |B|) * (X + Y) := by
        have := mul_nonneg (abs_nonneg A) hY
        have := mul_nonneg (abs_nonneg B) hX
        nlinarith

/-- *The elliptic estimate on a compact manifold, in $`H^{s,p}`.* Let {lean}`P` be an elliptic
classical pseudodifferential operator of order {lean}`m`, and $`\psi_i` finitely many cutoffs in
charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add up
to $`1`. For finitely many cutoffs $`\varphi_j` in charts $`e_j`, $`1 < p < \infty` and all real
{lean}`s` and {lean}`r` there is a constant $`C` such that every smooth $`u` on {lean}`M` satisfies

$`\sum_j \|\varphi_j \cdot (u \circ e_j^{-1})\|_{H^{s + m,p}} \le C \left(\sum_i \|\psi_i \cdot (P(u) \circ {e'_i}^{-1})\|_{H^{s,p}} + \sum_i \|\psi_i \cdot (u \circ {e'_i}^{-1})\|_{H^{r,p}}\right)`.
-/
theorem IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_add
    (hPe : IsClassicalElliptic m P)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s r : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) u)‖ ≤
        C * (∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
            ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖ +
          ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM r p
            ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖) := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  -- On a compact manifold `P` is properly supported and the cutoffs `ψᵢ` cover every compact set,
  -- so the interior estimate holds near each `φⱼ`; the global estimate is their sum.
  choose K _ hK using fun j ↦ hPe.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_add
    (isProperlySupported_of_compactSpace P) (he j) (φ j)
  choose C hC using fun j ↦ hK j he' ψ (fun x _ ↦ hψ x) p hp hp_top s r
  refine ⟨∑ j, |C j|, fun u ↦ ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ (hC j u).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))

/-- *The elliptic estimate on a compact manifold, in Besov and Hölder–Zygmund norms.* Let {lean}`P`
be an elliptic classical pseudodifferential operator of order {lean}`m`, and $`\psi_i` finitely many
cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by
$`0`, add up to $`1`. For finitely many cutoffs $`\varphi_j` in charts $`e_j`, $`1 \le p \le \infty`
and all real {lean}`s` and {lean}`r` there is a constant $`C` such that every smooth $`u` on
{lean}`M` satisfies

$`\sum_j \|\varphi_j \cdot (u \circ e_j^{-1})\|_{B^{s + m}_{p,\infty}} \le C \left(\sum_i \|\psi_i \cdot (P(u) \circ {e'_i}^{-1})\|_{B^s_{p,\infty}} + \sum_i \|\psi_i \cdot (u \circ {e'_i}^{-1})\|_{B^r_{p,\infty}}\right)`.

For $`p = \infty` these are the Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}`. -/
theorem IsClassicalElliptic.exists_sum_norm_toBesovSpaceCLM_le_add
    (hPe : IsClassicalElliptic m P)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (b : ContDiffBump (0 : CoordinateSpace n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s r : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ j, ‖SchwartzMap.toBesovSpaceCLM ℂ b (s + m) p ∞
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) u)‖ ≤
        C * (∑ i, ‖SchwartzMap.toBesovSpaceCLM ℂ b s p ∞
            ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖ +
          ∑ i, ‖SchwartzMap.toBesovSpaceCLM ℂ b r p ∞
            ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖) := by
  -- `R = Q P - 1` is taken of order `-N` with `s + m ≤ r + N`.
  have hN : s + m ≤ r - -(⌈s + m - r⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (s + m - r)]
  refine hPe.exists_sum_norm_cutoffPushforwardSchwartz_le_add
    (SchwartzMap.toBesovSpaceCLM_injective ℂ b s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs b s p ∞)
    (SchwartzMap.toBesovSpaceCLM_injective ℂ b r p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs b r p ∞)
    _ (fun a ha ↦ ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le_of_le b
      (sub_neg_eq_add s m).ge p) ⌈s + m - r⌉₊
    -- `Op(a)` maps `B^r_{p,∞}` to `B^{r + N}_{p,∞}`, which embeds into `B^{s + m}_{p,∞}`.
    (fun a ha ↦ ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le_of_le b hN p) he φ he' ψ hψ

/-! ### The elliptic estimate on the Sobolev spaces -/

/-- *The elliptic estimate on $`H^{s + m}(M)`.* If {lean}`P` is an elliptic classical
pseudodifferential operator of order {lean}`m` and $`r \le s + m`, there is a constant $`C` such
that every $`x` in the Sobolev space $`H^{s + m}(M)` of a chart partition satisfies

$`\|x\|_{H^{s + m}} \le C (\|P(x)\|_{H^s} + \|x\|_{H^r})`,

for the extension $`P : H^{s + m}(M) \to H^s(M)` and the inclusion $`H^{s + m}(M) \subseteq H^r(M)`.
The order $`s + m` is given as {lean}`t`, with $`s + m = t`. -/
theorem IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_add
    (hP : P ∈ classicalPseudodifferentialOperators m) (hPe : IsClassicalElliptic m P)
    {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    {s t r : ℝ} (hst : s + m = t) (hr : r ≤ t) :
    ∃ C, ∀ x : chartSobolevSpace hc ψ t, ‖x‖ ≤
      C * (‖chartSobolevExtension hc ψ hc ψ P t s x‖ + ‖chartSobolevInclusion hc ψ hr x‖) := by
  subst hst
  obtain ⟨C, hC⟩ := hPe.exists_sum_norm_toBesselPotentialSpaceCLM_le_add hc ψ hc ψ hψ
    ENNReal.one_lt_two ENNReal.ofNat_ne_top s r
  have hPx := chartSobolevExtension_toChartSobolevSpace_of_mem (hc' := hc) (φ := ψ) hP hψ
    (s := s + m) (t := s) (by linarith)
  refine ⟨|C| * Real.sqrt (Fintype.card ι), fun x ↦ ?_⟩
  -- Both sides are continuous in `x`, so the estimate extends from smooth functions.
  refine (chartReading hc ψ (s + m)).denseRange_toRangeClosure.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [hPx, LinearMap.rangeClosureMap_toRangeClosure]
  simp only [LinearMap.norm_toRangeClosure]
  -- On smooth functions this is the estimate in the sums of the norms of the chart readings.
  calc ‖chartReading hc ψ (s + m) u‖
      ≤ ∑ i, ‖chartReading hc ψ (s + m) u i‖ := PiLp.norm_le_sum_norm _
    _ ≤ |C| * (∑ i, ‖chartReading hc ψ s (P u) i‖ + ∑ i, ‖chartReading hc ψ r u i‖) := by
        simp only [chartReading_apply]
        exact (hC u).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    _ ≤ |C| * (Real.sqrt (Fintype.card ι) * ‖chartReading hc ψ s (P u)‖ +
          Real.sqrt (Fintype.card ι) * ‖chartReading hc ψ r u‖) := by
        gcongr <;> exact PiLp.sum_norm_le_sqrt_card_mul_norm _
    _ = |C| * Real.sqrt (Fintype.card ι) *
          (‖chartReading hc ψ s (P u)‖ + ‖chartReading hc ψ r u‖) := by ring

end TauCeti
