/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.UnitVector
import scripts.DocRoles

set_option doc.verso true

/-!
# Dual norm of a restricted inner product

A uniform bound on the inner product with vectors in a subspace is equivalent to the same bound on
the norm of the orthogonal projection onto that subspace. Over $`\mathbb{R}`, the supremum of
$`\langle g, u \rangle` over the unit sphere of a subspace $`L` is the norm of the orthogonal
projection of $`g` onto $`L` ({forward}`Submodule.iSup_inner_inter_sphere`).
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Pairing with {lean}`x` after projection onto {lean}`K` vanishes identically exactly when
{lean}`x` is orthogonal to {lean}`K`. -/
@[simp]
theorem innerSL_comp_starProjection_eq_zero_iff (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] {x : E} :
    (innerSL 𝕜 x).comp K.starProjection = 0 ↔ x ∈ Kᗮ := by
  rw [ContinuousLinearMap.ext_iff, ← K.starProjection_apply_eq_zero_iff]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
    ← inner_starProjection_left_eq_right]
  exact ⟨fun h ↦ inner_self_eq_zero.mp (h _), fun h y ↦ by rw [h, inner_zero_left]⟩

/-- The norm of the projection of {lean}`x` onto {lean}`K` is at most {lean}`c` exactly when the
inner product with {lean}`x` has norm at most $`c \|u\|` for every $`u \in K`. -/
theorem norm_starProjection_le_iff_forall_norm_inner_le (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (x : E) {c : ℝ} (hc : 0 ≤ c) :
    ‖K.starProjection x‖ ≤ c ↔ ∀ u ∈ K, ‖⟪u, x⟫_𝕜‖ ≤ c * ‖u‖ := by
  -- The projection is the Riesz representative of the inner-product functional on `K`, so the
  -- bound is the operator-norm bound `‖⟪P_K x, u⟫‖ ≤ c ‖u‖` on `K`, and `⟪P_K x, u⟫ = ⟪x, u⟫`.
  rw [starProjection_apply, norm_coe, ← innerSL_apply_norm 𝕜,
    ContinuousLinearMap.opNorm_le_iff hc, Subtype.forall]
  simp only [innerSL_apply_apply, inner_orthogonalProjectionOnto_eq_of_mem_right, ← norm_coe,
    norm_inner_symm x]

/-- For nested subspaces $`S \le L` and any vector {lean}`m`, the pairings of $`P_L x - m` with
{lean}`S` are uniformly bounded, $`\|\langle u, P_L x - m \rangle\| \le c \|u\|` for all $`u \in S`,
exactly when $`\|P_S (x - m)\| \le c`. In statistical terms, with {lean}`L` the fitted subspace,
$`S \le L` a contrast subspace and {lean}`m` a hypothesised mean, the error of the fit $`P_L x` has
the same contrast bound as the original error $`x - m`. -/
theorem forall_norm_inner_starProjection_sub_le_iff (S : Submodule 𝕜 E) {L : Submodule 𝕜 E}
    [S.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hSL : S ≤ L) (x m : E)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ u ∈ S, ‖⟪u, L.starProjection x - m⟫_𝕜‖ ≤ c * ‖u‖) ↔
      ‖S.starProjection (x - m)‖ ≤ c := by
  rw [← S.norm_starProjection_le_iff_forall_norm_inner_le _ hc, map_sub, map_sub]
  have h := congrArg (fun f : E →L[𝕜] E ↦ f x)
    (Submodule.starProjection_comp_starProjection_of_le hSL)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On the unit sphere of a subspace {lean}`L`, the supremum of $`\langle g, u \rangle` is the
length of the orthogonal projection of {lean}`g` onto {lean}`L`. It is attained at
$`P_L g / \|P_L g\|`, or at any unit vector of {lean}`L` when $`P_L g = 0`. For $`L = \bot` both
sides are $`0`. -/
theorem iSup_inner_inter_sphere (L : Submodule ℝ F) [L.HasOrthogonalProjection] (g : F) :
    ⨆ u : ((L : Set F) ∩ Metric.sphere 0 1 : Set F), ⟪g, (u : F)⟫ =
      ‖L.orthogonalProjectionOnto g‖ := by
  rcases eq_or_ne L ⊥ with rfl | hL
  · have : IsEmpty (((⊥ : Submodule ℝ F) : Set F) ∩ Metric.sphere 0 1 : Set F) :=
      ⟨fun ⟨u, hu, hs⟩ ↦ by simp_all⟩
    simp
  set p := L.orthogonalProjectionOnto g
  have hinner : ∀ u ∈ L, ⟪g, u⟫ = ⟪(p : F), u⟫ := fun u hu ↦ by
    simpa only [coe_inner] using
      (inner_orthogonalProjectionOnto_eq_of_mem_right (⟨u, hu⟩ : L) g).symm
  -- A unit vector of `L` where the supremum is attained.
  obtain ⟨u₀, hu₀L, hu₀⟩ : ∃ u₀ ∈ L, ‖u₀‖ = 1 ∧ ⟪g, u₀⟫ = ‖p‖ := by
    by_cases hp : p = 0
    · obtain ⟨v, hvL, hv⟩ := exists_mem_ne_zero_of_ne_bot hL
      refine ⟨‖v‖⁻¹ • v, L.smul_mem _ hvL, norm_smul_inv_norm hv, ?_⟩
      rw [hinner _ (L.smul_mem _ hvL), hp]
      simp
    · have hp' : (p : F) ≠ 0 := by simpa using hp
      refine ⟨‖(p : F)‖⁻¹ • (p : F), L.smul_mem _ p.property, norm_smul_inv_norm hp', ?_⟩
      rw [hinner _ (L.smul_mem _ p.property), real_inner_comm,
        TauCeti.real_inner_inv_norm_smul_self, norm_coe]
  have hmax : IsMaxOn (fun u ↦ ⟪g, u⟫) ((L : Set F) ∩ Metric.sphere 0 1) u₀ := by
    rintro u ⟨huL, hu⟩
    calc ⟪g, u⟫ = ⟪(p : F), u⟫ := hinner u huL
      _ ≤ ‖(p : F)‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ⟪g, u₀⟫ := by rw [mem_sphere_zero_iff_norm.1 hu, mul_one, norm_coe, hu₀.2]
  have hmem : u₀ ∈ (L : Set F) ∩ Metric.sphere 0 1 := ⟨hu₀L, mem_sphere_zero_iff_norm.2 hu₀.1⟩
  exact (hmax.iSup_eq hmem).trans hu₀.2

end Real

end Submodule
