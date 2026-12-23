/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology
public import TauCeti.Analysis.Distribution.WaveFrontSet.Pushforward
import TauCeti.Analysis.Normed.Module.Cone
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the pushforward along a linear map in the normal topology

Let $`A`, continuous and $`\mathbb{R}`-linear from $`E` to $`E'`, be a linear map between
finite-dimensional real inner product spaces, $`\Omega \subseteq E` and $`\Omega' \subseteq E'` open
sets and $`\chi` a test function on $`\Omega`. The pushforward $`T \mapsto A_*(\chi T)`,
$`f \mapsto T (\chi (f \circ A))` ({name}`Distribution.cutoffPushforwardCLM`), moves wave front sets
along the transpose of $`A`: $`\operatorname{WF}(A_*(\chi T))` lies over
$`A(\operatorname{supp}(\chi))`, in the directions $`\eta` with $`A^T \eta = 0` or
$`(x, A^T \eta) \in \operatorname{WF}(T)` for some $`x \in \operatorname{supp}(\chi)` with $`A(x)`
the base point ({name}`Distribution.waveFrontSet_cutoffPushforwardCLM_subset`). For a fixed set
$`\Gamma`, the distributions with wave front set in $`\Gamma` are therefore all sent into one fixed
target set $`\operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`
({name}`TauCeti.pushforwardCone`), which depends on $`\Gamma` and $`\operatorname{supp}(\chi)` but
not on $`T` ({name}`Distribution.waveFrontSet_cutoffPushforwardCLM_subset_pushforwardCone`, in
{module}`TauCeti.Analysis.Distribution.WaveFrontSet.Pushforward`):

$`\{(A(x), \eta) \mid x \in \operatorname{supp}(\chi),\ (x, A^T \eta) \in \Gamma, \text{ or } \eta \ne 0 \text{ and } A^T \eta = 0\}`.

When $`\Gamma` contains no zero covectors, as for every wave front set, this is the set of nonzero
covectors $`(A x, \eta)` with $`x \in \operatorname{supp}(\chi)` and
$`(x, A^T \eta) \in \Gamma \cup (\operatorname{supp}(\chi) \times \{0\})`: the target cone that
Hörmander's bound gives for the fixed cone $`\Gamma` on the fixed support
$`\operatorname{supp}(\chi)`.

This file proves that the pushforward is continuous for the normal topologies of Hörmander's spaces
({forward}`TauCeti.WaveFrontSpace.cutoffPushforwardLinearCLM`):

$`A_*(\chi \cdot)`, a continuous $`\mathbb{C}`-linear map from $`\mathcal{D}'_{\Gamma}(\Omega)` to
$`\mathcal{D}'_{\Gamma'}(\Omega')`,
$`\Gamma' = \operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`
({name}`TauCeti.pushforwardCone`).

Continuity into $`\mathcal{D}'(\Omega')` is that of the pushforward itself. For a seminorm
$`\|\cdot\|_{f,V,N}` of the target, localized Fourier transforms of $`A_*(\chi T)` are those of $`T`
at the transposed frequency, with the pulled-back cutoff $`\chi (f \circ A)`
({name}`Distribution.localFourier_cutoffPushforwardCLM`). If some point of
$`\operatorname{supp}(\chi)` is mapped into $`\operatorname{supp}(f)`, the admissibility of
$`(f, V, N)` forces $`A^T` to have no zeros on $`V \setminus \{0\}`; on the closed cone $`V` it is
then bounded below, $`\|\eta\| \le c \|A^T \eta\|`
({name}`ContinuousLinearMap.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp`),
and the image $`A^T V` is again a closed cone
({name}`ContinuousLinearMap.isClosed_image_of_isClosed_cone_of_apply_eq_zero_imp`), admissible for
$`\Gamma` with the cutoff $`\chi (f \circ A)`
({forward}`TauCeti.WaveFrontSeminormIndex.cutoffPushforward`). This gives

$`\|A_*(\chi T)\|_{f,V,N} \le (1 + c)^N \|T\|_{\chi (f \circ A), A^T V, N}`

({forward}`TauCeti.WaveFrontSpace.exists_seminorm_cutoffPushforwardLinearCLM_le`). Otherwise the
pulled-back cutoff vanishes and so does the seminorm.

## Main declarations

* {forward}`TauCeti.WaveFrontSeminormIndex.cutoffPushforward`: the seminorm data
  $`(\chi (f \circ A), A^T V, N)` on $`\Omega` for the seminorm data $`(f, V, N)` on $`\Omega'`.
* {forward}`TauCeti.WaveFrontSpace.cutoffPushforwardLinearCLM`: the pushforward from
  $`\mathcal{D}'_{\Gamma}(\Omega)` to
  $`\mathcal{D}'_{\operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)}(\Omega')`,
  $`\mathbb{C}`-linear, continuous in the normal topologies.
* {forward}`TauCeti.WaveFrontSpace.exists_seminorm_cutoffPushforwardLinearCLM_le`: the seminorm
  estimate behind its continuity.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on
  distributions having a specified wave front set (with a counterexample by Semyon Alesker)*,
  Studia Math. 232 (2016), arXiv:1409.7662v2, §§3–5 (the normal topology and the continuity of
  pullback and pushforward in it).
-/

public section

noncomputable section

open Function Set TopologicalSpace TestFunction Distribution
open scoped Distributions InnerProduct

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Ω : Opens E} {Ω' : Opens E'} {Γ : Set (E × E)}

/-! ### Transport of the seminorm data -/

namespace WaveFrontSeminormIndex

/-- If a point of $`\operatorname{supp}(\chi)` is mapped by {lean}`A` into the support of the cutoff
of the seminorm data {lean}`i` for
$`\operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`, then $`A^T` has no zeros on
the nonzero frequencies of the cone of {lean}`i`. -/
theorem eq_zero_of_adjoint_apply_eq_zero {χ : 𝓓(Ω, ℝ)} {A : E →L[ℝ] E'}
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) {x : E}
    (hx : x ∈ tsupport χ) (hAx : A x ∈ tsupport i.cutoff) {η : E'} (hη : η ∈ i.cone)
    (h0 : (A†) η = 0) : η = 0 :=
  eq_zero_of_adjoint_apply_eq_zero_of_notMem_pushforwardCone hx
    (disjoint_left.1 i.disjoint (mk_mem_prod hAx hη)) h0

/-- The data $`(\chi (f \circ A), A^T V, N)` on {lean}`Ω` of a seminorm of
$`\mathcal{D}'_{\Gamma}(\Omega)`, for the data $`i = (f, V, N)` of a seminorm of
$`\mathcal{D}'_{\Gamma'}(\Omega')`,
$`\Gamma' = \operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`. The cone is the
closure of $`A^T V`, which is $`A^T V` itself whenever the cutoff $`\chi (f \circ A)` is not zero.
-/
def cutoffPushforward (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) :
    WaveFrontSeminormIndex Ω Γ where
  cutoff := cutoffCompCLM χ A A.contDiff.contDiffOn i.cutoff
  cone := closure ((A†) '' i.cone)
  order := i.order
  isClosed_cone := isClosed_closure
  smul_mem_cone t ht ξ hξ := by
    refine closure_mono ?_
      (image_closure_subset_closure_image (continuous_const_smul t) ⟨ξ, hξ, rfl⟩)
    rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
    exact ⟨t • η, i.smul_mem_cone t ht η hη, map_smul _ _ _⟩
  disjoint := by
    refine disjoint_left.2 fun ⟨x, ξ⟩ ⟨hx, hξ⟩ hΓ ↦ ?_
    obtain ⟨hxχ, hAx⟩ := tsupport_cutoffCompCLM_subset _ hx
    -- Over `A x`, the transpose `Aᵀ` has no zeros on the nonzero frequencies of the cone, so it
    -- maps the closed cone to a closed set.
    have hclosed : IsClosed ((A†) '' i.cone) :=
      (A†).isClosed_image_of_isClosed_cone_of_apply_eq_zero_imp i.isClosed_cone i.smul_mem_cone
        fun _ hη h0 ↦ i.eq_zero_of_adjoint_apply_eq_zero hxχ hAx hη h0
    obtain ⟨η, hη, rfl⟩ := hclosed.closure_eq ▸ hξ
    exact notMem_of_notMem_pushforwardCone hxχ
      (disjoint_left.1 i.disjoint (mk_mem_prod hAx hη)) hΓ

@[simp]
theorem cutoffPushforward_cutoff (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) :
    (i.cutoffPushforward χ A).cutoff = cutoffCompCLM χ A A.contDiff.contDiffOn i.cutoff :=
  (rfl)

@[simp]
theorem cutoffPushforward_cone (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) :
    (i.cutoffPushforward χ A).cone = closure ((A†) '' i.cone) :=
  (rfl)

@[simp]
theorem cutoffPushforward_order (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) :
    (i.cutoffPushforward χ A).order = i.order :=
  (rfl)

end WaveFrontSeminormIndex

/-! ### The pushforward on $`\mathcal{D}'_{\Gamma}(\Omega)` -/

namespace WaveFrontSpace

/-- The pushforward $`T \mapsto A_*(\chi T)` as a linear map
$`\mathcal{D}'_{\Gamma}(\Omega) \to \mathcal{D}'_{\Gamma'}(\Omega')`,
$`\Gamma' = \operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`, before its
continuity is proved. -/
private def cutoffPushforwardₗ (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E') :
    WaveFrontSpace Ω Γ →ₗ[ℂ] WaveFrontSpace Ω' (pushforwardCone (tsupport χ) A Γ) where
  toFun u := mk (Distribution.cutoffPushforwardCLM χ A A.contDiff.contDiffOn u.toDistribution)
    (waveFrontSet_cutoffPushforwardCLM_subset_pushforwardCone χ A
      u.waveFrontSet_toDistribution_subset)
  map_add' _ _ := ext (by simp)
  map_smul' _ _ := ext (by ext; simp)

/-- *The seminorms of a pushforward.* For every seminorm $`\|\cdot\|_{f,V,N}` of
$`\mathcal{D}'_{\Gamma'}(\Omega')`,
$`\Gamma' = \operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`, there is
$`C \ge 0` with $`\|A_*(\chi T)\|_{f,V,N} \le C \|T\|_{\chi (f \circ A), A^T V, N}` for every
$`T \in \mathcal{D}'_{\Gamma}(\Omega)`: one can take $`C = (1 + c)^N` when
$`\|\eta\| \le c \|A^T \eta\|` on $`V`. -/
private theorem exists_seminorm_cutoffPushforwardₗ_le (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) :
    ∃ C, 0 ≤ C ∧ ∀ u : WaveFrontSpace Ω Γ, WaveFrontSpace.seminorm i (cutoffPushforwardₗ χ A u) ≤
      C * WaveFrontSpace.seminorm (i.cutoffPushforward χ A) u := by
  by_cases h : ∃ x ∈ tsupport χ, A x ∈ tsupport i.cutoff
  · obtain ⟨x, hx, hAx⟩ := h
    obtain ⟨c, hc, hle⟩ :=
      (A†).exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp i.isClosed_cone
        i.smul_mem_cone fun _ hη h0 ↦ i.eq_zero_of_adjoint_apply_eq_zero hx hAx hη h0
    refine ⟨(1 + c) ^ i.order, by positivity, fun u ↦
      seminorm_le_bound i _ (by positivity) fun η hη ↦ ?_⟩
    have hη' : 1 + ‖η‖ ≤ (1 + c) * (1 + ‖(A†) η‖) := by
      nlinarith [hle η hη, norm_nonneg ((A†) η)]
    have hmem : (A†) η ∈ (i.cutoffPushforward χ A).cone := subset_closure ⟨η, hη, rfl⟩
    calc (1 + ‖η‖) ^ i.order *
          ‖(cutoffPushforwardₗ χ A u).toDistribution.localFourier i.cutoff η‖
        = (1 + ‖η‖) ^ i.order *
            ‖u.toDistribution.localFourier (i.cutoffPushforward χ A).cutoff ((A†) η)‖ := by
          simp only [cutoffPushforwardₗ, LinearMap.coe_mk, AddHom.coe_mk, toDistribution_mk]
          rw [localFourier_cutoffPushforwardCLM,
            WaveFrontSeminormIndex.cutoffPushforward_cutoff]
      _ ≤ ((1 + c) * (1 + ‖(A†) η‖)) ^ i.order *
            ‖u.toDistribution.localFourier (i.cutoffPushforward χ A).cutoff ((A†) η)‖ := by
          gcongr
      _ = (1 + c) ^ i.order * ((1 + ‖(A†) η‖) ^ (i.cutoffPushforward χ A).order *
            ‖u.toDistribution.localFourier (i.cutoffPushforward χ A).cutoff ((A†) η)‖) := by
          rw [mul_pow, mul_assoc, WaveFrontSeminormIndex.cutoffPushforward_order]
      _ ≤ (1 + c) ^ i.order * WaveFrontSpace.seminorm (i.cutoffPushforward χ A) u := by
          gcongr
          exact le_seminorm _ u hmem
  · -- No point of `supp χ` is mapped into the support of the cutoff, so the pulled-back cutoff
    -- vanishes and so does the seminorm.
    push Not at h
    have hψ : cutoffCompCLM χ A A.contDiff.contDiffOn i.cutoff = 0 := by
      ext y
      by_contra hy
      obtain ⟨hyχ, hAy⟩ := tsupport_cutoffCompCLM_subset _ (subset_tsupport _ hy)
      exact h y hyχ hAy
    refine ⟨0, le_rfl, fun u ↦ ?_⟩
    rw [zero_mul]
    refine seminorm_le_bound i _ le_rfl fun η _ ↦ ?_
    simp only [cutoffPushforwardₗ, LinearMap.coe_mk, AddHom.coe_mk, toDistribution_mk]
    rw [localFourier_cutoffPushforwardCLM, hψ,
      localFourier_zero_cutoff, norm_zero, mul_zero]

/-- *Continuity of the pushforward in the normal topology.* For a linear map {lean}`A` and a test
function {lean}`χ`, the pushforward $`T \mapsto A_*(\chi T)` is a continuous linear map from
$`\mathcal{D}'_{\Gamma}(\Omega)` to $`\mathcal{D}'_{\Gamma'}(\Omega')` over $`\mathbb{C}` into
Hörmander's space for the fixed set
$`\Gamma' = \operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`: the seminorm
$`\|A_*(\chi T)\|_{f,V,N}` is bounded by a multiple of $`\|T\|_{\chi (f \circ A), A^T V, N}`. The
pushforward along a smooth map is
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap")}`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`.
-/
def cutoffPushforwardLinearCLM (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E') :
    WaveFrontSpace Ω Γ →L[ℂ] WaveFrontSpace Ω' (pushforwardCone (tsupport χ) A Γ) :=
  ⟨cutoffPushforwardₗ χ A, continuous_linearMap_of_le _
    (by
      have h : ⇑(toDistribution ∘ₗ cutoffPushforwardₗ (Γ := Γ) (Ω' := Ω') χ A) =
          Distribution.cutoffPushforwardCLM χ A A.contDiff.contDiffOn ∘ toDistribution := by
        funext u
        exact toDistribution_mk _ _
      rw [h]
      exact (Distribution.cutoffPushforwardCLM χ A A.contDiff.contDiffOn).continuous.comp
        continuous_toDistribution) fun i ↦ by
      obtain ⟨C, hC, h⟩ := exists_seminorm_cutoffPushforwardₗ_le χ A i
      refine ⟨C.toNNReal • WaveFrontSpace.seminorm (i.cutoffPushforward χ A),
        (continuous_seminorm _).const_smul _, fun u ↦ ?_⟩
      simpa [NNReal.smul_def, Real.coe_toNNReal _ hC] using h u⟩

@[simp]
theorem toDistribution_cutoffPushforwardLinearCLM (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (u : WaveFrontSpace Ω Γ) :
    (cutoffPushforwardLinearCLM (Ω' := Ω') χ A u).toDistribution =
      Distribution.cutoffPushforwardCLM χ A A.contDiff.contDiffOn u.toDistribution :=
  toDistribution_mk _ _

/-- *The seminorms of a pushforward.* For every seminorm $`\|\cdot\|_{f,V,N}` of
$`\mathcal{D}'_{\Gamma'}(\Omega')`,
$`\Gamma' = \operatorname{pushforwardCone}(\operatorname{supp}(\chi), A, \Gamma)`, there is
$`C \ge 0` with $`\|A_*(\chi T)\|_{f,V,N} \le C \|T\|_{\chi (f \circ A), A^T V, N}` for every
$`T \in \mathcal{D}'_{\Gamma}(\Omega)`: one can take $`C = (1 + c)^N` when
$`\|\eta\| \le c \|A^T \eta\|` on $`V`, and $`C = 0` when {lean}`A` maps no point of
$`\operatorname{supp}(\chi)` into $`\operatorname{supp}(f)`. -/
theorem exists_seminorm_cutoffPushforwardLinearCLM_le (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (i : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) A Γ)) :
    ∃ C, 0 ≤ C ∧ ∀ u : WaveFrontSpace Ω Γ,
      WaveFrontSpace.seminorm i (cutoffPushforwardLinearCLM χ A u) ≤
        C * WaveFrontSpace.seminorm (i.cutoffPushforward χ A) u := by
  simpa only [cutoffPushforwardLinearCLM, ContinuousLinearMap.coe_mk'] using
    exists_seminorm_cutoffPushforwardₗ_le χ A i

end WaveFrontSpace

end TauCeti
