/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal projections and linear maps

A linear map agrees with its composition with the orthogonal projection onto the orthogonal
complement of its kernel whenever the kernel admits an orthogonal projection.

The normal part
$`\operatorname{normalPart}_\Theta(\Delta) = P_{(\operatorname{range} \Theta)^\perp} \Delta P_{\ker \Theta}`
of a linear map $`\Delta` with respect to $`\Theta` defines an idempotent operation
$`\Delta \mapsto \operatorname{normalPart}_\Theta(\Delta)`, and for finite-dimensional source and
target the tangent part $`\Delta - \operatorname{normalPart}_\Theta(\Delta)` has rank at most
$`2 \cdot \operatorname{rank} \Theta`.

## Main results

* {forward}`LinearMap.map_starProjection_eq_of_le_comap`: a semilinear map preserving the subspace
  and its orthogonal complement commutes with the projections, by
  {name}`Submodule.projection_map_apply_of_mem`.
* {forward}`LinearMap.apply_sub_starProjection_ker`,
  {forward}`LinearMap.comp_starProjection_ker_eq_zero`,
  {forward}`LinearMap.adjoint_comp_starProjection_orthogonal_range_eq_zero`,
  {forward}`LinearMap.sub_starProjection_comp_eq_add`, {forward}`LinearMap.normalPart`,
  {forward}`LinearMap.normalPart_def`, {forward}`LinearMap.normalPart_normalPart`,
  {forward}`LinearMap.normalPart_self`, {forward}`LinearMap.adjoint_comp_normalPart_eq_zero`,
  {forward}`LinearMap.comp_adjoint_normalPart_eq_zero`,
  {forward}`LinearMap.finrank_range_sub_starProjection_comp_le`,
  {forward}`LinearMap.finrank_range_sub_normalPart_le`,
  {forward}`ContinuousLinearMap.comp_starProjection_orthogonal_ker`,
  {forward}`ContinuousLinearMap.comp_starProjection_orthogonal_ker_of_ker_le`: kernel, range, and
  tangent–normal projection identities and rank bounds.
* {forward}`LinearMap.exists_infDist_inf_ker_le`: distance to $`P \sqcap \ker D` is controlled by
  distance to $`P` plus a multiple of $`\|D(\operatorname{starProjection}_P(w))\|`.
-/

public section

noncomputable section

namespace LinearMap

open scoped InnerProductSpace

/-- A semilinear map taking {lean}`V` into {lean}`W` and {lean}`Vᗮ` into {lean}`Wᗮ` commutes with
their orthogonal projections. -/
theorem map_starProjection_eq_of_le_comap {𝕜 𝕝 E F : Type*} [RCLike 𝕜] [RCLike 𝕝]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕝 F]
    {σ : 𝕜 →+* 𝕝} (f : E →ₛₗ[σ] F) {V : Submodule 𝕜 E} {W : Submodule 𝕝 F}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hV : V ≤ W.comap f) (hV' : Vᗮ ≤ Wᗮ.comap f) (x : E) :
    f (V.starProjection x) = W.starProjection (f x) := by
  rw [V.starProjection_apply_eq_isComplProjection, W.starProjection_apply_eq_isComplProjection]
  exact (Submodule.projection_map_apply_of_mem V.isCompl_orthogonal W.isCompl_orthogonal
    f.toAddMonoidHom (fun _ hx ↦ hV hx) (fun _ hx ↦ hV' hx) x).symm

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- A linear map does not see the component of a vector in its kernel. -/
@[simp]
theorem apply_sub_starProjection_ker (u : E →ₗ[𝕜] F) [u.ker.HasOrthogonalProjection]
    (x : E) : u (x - u.ker.starProjection x) = u x := by
  have hx := Submodule.starProjection_apply_mem u.ker x
  rw [mem_ker] at hx
  simpa only [map_add, hx, add_zero] using
    congrArg u (sub_add_cancel x (u.ker.starProjection x))

/-- Composing {lean}`Θ` on the right with the orthogonal projection onto {lean}`ker Θ` vanishes. -/
@[simp]
theorem comp_starProjection_ker_eq_zero (Θ : E →ₗ[𝕜] F) [Θ.ker.HasOrthogonalProjection] :
    Θ ∘ₗ (ker Θ).starProjection.toLinearMap = 0 := by
  ext x
  exact mem_ker.mp ((ker Θ).starProjection_apply_mem x)

section NormalPart

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-- The tangent part $`\Delta - P_W \Delta P_K` decomposes as
$`P_{W^\perp} \Delta + P_W \Delta P_{K^\perp}`. -/
theorem sub_starProjection_comp_eq_add (Δ : E →ₗ[𝕜] F') (W : Submodule 𝕜 F')
    (K : Submodule 𝕜 E) [W.HasOrthogonalProjection] [K.HasOrthogonalProjection] :
    Δ - W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap =
      Wᗮ.starProjection.toLinearMap ∘ₗ Δ +
        W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ Kᗮ.starProjection.toLinearMap := by
  have hΔ : Δ = W.starProjection.toLinearMap ∘ₗ Δ + Wᗮ.starProjection.toLinearMap ∘ₗ Δ := by
    conv_lhs =>
      rw [← id_comp Δ, W.id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement, add_comp]
  have hWΔ : W.starProjection.toLinearMap ∘ₗ Δ =
      W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap +
        W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ Kᗮ.starProjection.toLinearMap := by
    conv_lhs =>
      rw [← comp_id (W.starProjection.toLinearMap ∘ₗ Δ),
        K.id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement, comp_add]
      simp only [comp_assoc]
  conv_lhs =>
    arg 1
    rw [hΔ, hWΔ]
  rw [add_assoc, add_sub_cancel_left]
  exact add_comm _ _

/-- For finite-dimensional {lean}`E` and {lean}`F'`, the tangent part $`\Delta - P_W \Delta P_K` of
a linear map with respect to orthogonal projections onto $`W \le F'` and $`K \le E` has rank at most
$`\dim W^\perp + \dim K^\perp`. -/
theorem finrank_range_sub_starProjection_comp_le [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F'] (Δ : E →ₗ[𝕜] F') (W : Submodule 𝕜 F') (K : Submodule 𝕜 E) :
    Module.finrank 𝕜
        (range (Δ - W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap)) ≤
      Module.finrank 𝕜 Wᗮ + Module.finrank 𝕜 Kᗮ := by
  rw [Δ.sub_starProjection_comp_eq_add W K]
  set T₁ : E →ₗ[𝕜] F' := Wᗮ.starProjection.toLinearMap ∘ₗ Δ
  set T₂ : E →ₗ[𝕜] F' := W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ Kᗮ.starProjection.toLinearMap
  have h1 : Module.finrank 𝕜 (range T₁) ≤ Module.finrank 𝕜 Wᗮ := by
    calc Module.finrank 𝕜 (range T₁)
        ≤ Module.finrank 𝕜 (range Wᗮ.starProjection.toLinearMap) :=
          Submodule.finrank_mono (range_comp_le_range _ _)
      _ = Module.finrank 𝕜 Wᗮ := by rw [Wᗮ.range_starProjection]
  have h2 : Module.finrank 𝕜 (range T₂) ≤ Module.finrank 𝕜 Kᗮ :=
    Kᗮ.finrank_range_comp_starProjection_le (W.starProjection.toLinearMap ∘ₗ Δ)
  exact ((Submodule.finrank_mono (range_add_le T₁ T₂)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans (Nat.add_le_add h1 h2)

/-- The canonical normal-part operator
$`\Delta \mapsto P_{(\operatorname{range} \Theta)^\perp} \Delta P_{\ker \Theta}` with respect to
{lean}`Θ`.
-/
def normalPart (Θ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] : (E →ₗ[𝕜] F') →ₗ[𝕜] (E →ₗ[𝕜] F') :=
  compRight 𝕜 (range Θ)ᗮ.starProjection.toLinearMap ∘ₗ
    lcomp 𝕜 F' (ker Θ).starProjection.toLinearMap

/-- Unfolding theorem for {name}`LinearMap.normalPart`:
$`\operatorname{normalPart}_\Theta(\Delta) = P_{(\operatorname{range} \Theta)^\perp} \circ \Delta \circ P_{\ker \Theta}`.
-/
theorem normalPart_def (Θ Δ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] :
    Θ.normalPart Δ =
      (range Θ)ᗮ.starProjection.toLinearMap ∘ₗ Δ ∘ₗ (ker Θ).starProjection.toLinearMap :=
  (rfl)

/-- The canonical normal part operation $`\Delta \mapsto \operatorname{normalPart}_\Theta(\Delta)`
is idempotent. -/
@[simp]
theorem normalPart_normalPart (Θ Δ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] : Θ.normalPart (Θ.normalPart Δ) = Θ.normalPart Δ := by
  simp only [normalPart_def]
  exact (range Θ)ᗮ.starProjection_comp_comp_starProjection_idem (ker Θ) Δ

/-- The canonical normal part of {lean}`Θ` with respect to itself is $`0`. -/
@[simp]
theorem normalPart_self (Θ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] : Θ.normalPart Θ = 0 := by
  simp only [normalPart_def, comp_starProjection_ker_eq_zero, comp_zero]

/-- For finite-dimensional {lean}`E` and {lean}`F'` and a target map {lean}`Θ`, the canonical
tangent part {lean}`Δ - Θ.normalPart Δ` has rank at most {lean}`2 * rank Θ`. -/
theorem finrank_range_sub_normalPart_le [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F']
    (Θ Δ : E →ₗ[𝕜] F') :
    Module.finrank 𝕜 (range (Δ - Θ.normalPart Δ)) ≤ 2 * Module.finrank 𝕜 (range Θ) := by
  rw [normalPart_def]
  have h := Δ.finrank_range_sub_starProjection_comp_le (range Θ)ᗮ (ker Θ)
  rwa [Submodule.orthogonal_orthogonal, orthogonal_ker, finrank_range_adjoint, ← two_mul] at h

section Adjoint

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F']

/-- Composing $`\Theta^\dagger` on the right with the orthogonal projection onto {lean}`(range Θ)ᗮ`
vanishes. -/
@[simp]
theorem adjoint_comp_starProjection_orthogonal_range_eq_zero (Θ : E →ₗ[𝕜] F') :
    adjoint Θ ∘ₗ (range Θ)ᗮ.starProjection.toLinearMap = 0 := by
  convert (adjoint Θ).comp_starProjection_ker_eq_zero
  exact orthogonal_range Θ

/-- The canonical normal part {lean}`Θ.normalPart Δ` satisfies
{lean}`adjoint Θ ∘ₗ Θ.normalPart Δ = 0`. -/
@[simp]
theorem adjoint_comp_normalPart_eq_zero (Θ Δ : E →ₗ[𝕜] F') : adjoint Θ ∘ₗ Θ.normalPart Δ = 0 := by
  rw [normalPart_def, ← comp_assoc, adjoint_comp_starProjection_orthogonal_range_eq_zero, zero_comp]

/-- The canonical normal part {lean}`Θ.normalPart Δ` satisfies
{lean}`Θ ∘ₗ adjoint (Θ.normalPart Δ) = 0`. -/
@[simp]
theorem comp_adjoint_normalPart_eq_zero (Θ Δ : E →ₗ[𝕜] F') : Θ ∘ₗ adjoint (Θ.normalPart Δ) = 0 := by
  rw [normalPart_def]
  simp only [adjoint_comp, (ker Θ).starProjection_isSymmetric.adjoint_eq,
    ← comp_assoc, comp_starProjection_ker_eq_zero, zero_comp]

end Adjoint

end NormalPart

/-- *Subspace-kernel distance bound.* For {lean}`D : E →ₗ[𝕜] F` on a finite-dimensional inner
product space and $`P \le E`, $`\operatorname{infDist}(w, P \sqcap \ker D)` is bounded by
$`\operatorname{infDist}(w, P) + c \cdot \|D(\operatorname{starProjection}_P(w))\|`. -/
theorem exists_infDist_inf_ker_le {F : Type*} [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (D : E →ₗ[𝕜] F) (P : Submodule 𝕜 E) :
    ∃ c : NNReal, 0 < c ∧ ∀ w : E,
      Metric.infDist w ((P ⊓ LinearMap.ker D : Submodule 𝕜 E) : Set E) ≤
        Metric.infDist w (P : Set E) + c * ‖D (P.starProjection w)‖ := by
  set K₀ : Submodule 𝕜 E := P ⊓ LinearMap.ker D; set M : Submodule 𝕜 E := P ⊓ K₀ᗮ
  have hM_inj : LinearMap.ker (D.comp M.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; rintro ⟨m, hmP, hmK⟩ ⟨n, hnP, hnK⟩ hmn; ext
    have hsub : m - n ∈ K₀ ⊓ K₀ᗮ := ⟨⟨P.sub_mem hmP hnP, LinearMap.mem_ker.mpr (by
      simpa [map_sub, sub_eq_zero] using hmn)⟩, K₀ᗮ.sub_mem hmK hnK⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp (Submodule.inf_orthogonal_eq_bot K₀ ▸ hsub))
  obtain ⟨c, hc0, hc_anti⟩ := (D.comp M.subtype).exists_antilipschitzWith hM_inj
  refine ⟨c, hc0, fun w => ?_⟩
  let p := P.starProjection w; let q := K₀.starProjection p
  have hqK : q ∈ K₀ := K₀.starProjection_apply_mem p
  have hnorm_m : ‖p - q‖ ≤ c * ‖D p‖ := by
    simpa [Subtype.dist_eq, map_sub, LinearMap.mem_ker.mp hqK.2] using hc_anti.le_mul_dist
      ⟨p - q, P.sub_mem (P.starProjection_apply_mem w) hqK.1,
        K₀.sub_starProjection_mem_orthogonal p⟩ 0
  exact ((Metric.infDist_le_dist_of_mem hqK).trans (dist_triangle w p q)).trans <| by
    rw [P.dist_starProjection_eq_infDist w, dist_eq_norm]; gcongr

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- If $`\ker y \le \ker u`, then composing {lean}`u` with the orthogonal projection onto
$`(\ker y)^\perp` does not change it. -/
theorem comp_starProjection_orthogonal_ker_of_ker_le {G : Type*} [AddCommMonoid G] [Module 𝕜 G]
    [TopologicalSpace G] (u : E →L[𝕜] F) (y : E →L[𝕜] G) [y.ker.HasOrthogonalProjection]
    (h : y.ker ≤ u.ker) : u ∘L y.kerᗮ.starProjection = u := by
  ext x
  have h0 : u (y.ker.starProjection x) = 0 := h (y.ker.starProjection_apply_mem x)
  rw [comp_apply]
  conv_rhs => rw [← y.ker.starProjection_add_starProjection_orthogonal x, map_add, h0, zero_add]

/-- Composing a continuous linear map with the orthogonal projection onto the orthogonal
complement of its kernel does not change it. -/
@[simp]
theorem comp_starProjection_orthogonal_ker (u : E →L[𝕜] F) [u.ker.HasOrthogonalProjection] :
    u ∘L u.kerᗮ.starProjection = u := u.comp_starProjection_orthogonal_ker_of_ker_le u le_rfl

/-- A continuous linear map takes the same value at {lean}`x` and at its projection onto
$`(\ker u)^\perp`.
-/
theorem apply_starProjection_orthogonal_ker (u : E →L[𝕜] F) [u.ker.HasOrthogonalProjection]
    (x : E) : u (u.kerᗮ.starProjection x) = u x := congr($(u.comp_starProjection_orthogonal_ker) x)

end ContinuousLinearMap
