/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.LevelTransport
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Identifying the levels of a moment map over a segment of regular values

Let a compact Lie group $`G` act smoothly on a manifold $`M` with a $`G`-invariant moment map
$`\mu : M \to \mathfrak{g}^*` for the fundamental vector fields of a two-form $`\sigma`,
$`\iota_{\xi_M} \sigma = d \mu_{\xi}`, as for a Hamiltonian torus action. Let
$`c_0, c_1 \in \mathfrak{g}^*` be joined by a segment of regular values: $`d\mu_x` is surjective at
every point $`x` with $`\mu x` on the segment. Suppose that $`\mu` is proper, read in a basis of
$`\mathfrak{g}`, as it is on a compact manifold. This file identifies the levels $`\mu^{-1}(c_0)`
and $`\mu^{-1}(c_1)` equivariantly.

* *Moving the levels.* There is a smooth $`G`-equivariant flow $`\psi` on $`M` which moves the
  levels over the segment along it at unit speed: if $`\mu x = c_0 + s (c_1 - c_0)` with
  $`s, t \in [0, 1]`, then $`\mu (\psi_{t - s} x) = c_0 + t (c_1 - c_0)`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`). It is
  the flow of {name}`TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul` for the components
  of $`\mu` in a basis of $`\mathfrak{g}`, whose regular points are those where $`d\mu` is
  surjective ({name}`TauCeti.SmoothTwoForm.IsMomentMap.isRegularPoint_components_iff`).
* *Identifying the levels.* Let the levels $`\mu^{-1}(c_0)` and $`\mu^{-1}(c_1)` be presented as the
  images of $`G`-equivariant smooth embeddings $`i_0 : P_0 \to M` and $`i_1 : P_1 \to M`. Then the
  time-one map of $`\psi` induces a $`G`-equivariant diffeomorphism $`e : P_0 \simeq P_1`, with
  $`i_1 \circ e = \psi_1 \circ i_0`, and $`\Phi(p, t) = \psi_t(i_0(p))` is a smooth $`G`-equivariant
  homotopy $`P_0 \times [0, 1] \to M` from $`i_0` to $`i_1 \circ e` along which $`\mu` moves
  linearly from $`c_0` to $`c_1`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`). For a
  coadjoint-equivariant $`\mu`, the regular levels themselves, with their regular-level atlases,
  inclusions and the restricted action of $`G`, are such presentations
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy)}`exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). On them $`G` acts smoothly
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Symmetry")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_levelMulAction`),
  properly when it acts properly on $`M`
  ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_levelMulAction`), and freely when
  it acts freely on $`M` over the segment
  ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelMulAction`). In that case
  their orbit spaces are reduced spaces, and the Duistermaat–Heckman variation of their reduced
  forms is
  {name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedSpace")}`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`.

Neither closedness nor nondegeneracy of $`\sigma`, nor compactness of $`M`, is used, only properness
of $`\mu`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`: an
  equivariant flow moving the levels of $`\mu` over a segment of regular values along it.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`: two
  levels over such a segment, presented as equivariant embedded submanifolds, are equivariantly
  diffeomorphic through a level homotopy.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy)}`exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the same for the regular
  levels themselves.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7).
-/

public section

open Set Function

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

namespace IsMomentMap

/-! ### Moving the levels along a segment of regular values -/

variable [T2Space M] [BoundarylessManifold J M] [SigmaCompactSpace M] [CompactSpace G] [T2Space G]

/-- *Moving the levels of a moment map along a segment of regular values.* Let a compact Lie group
{lean}`G` act smoothly on {lean}`M` with a {lean}`G`-invariant moment map {lean}`μ`, proper when
read in a basis {lean}`b` of $`\mathfrak{g}`, and let $`d\mu_x` be surjective wherever $`\mu x` lies
on the segment from {lean}`c₀` to {lean}`c₁`. Then there is a smooth {lean}`G`-equivariant flow
$`\psi` on {lean}`M` moving the levels over the segment along it at unit speed:
$`\mu (\psi_{t - s} x) = c_0 + t (c_1 - c_0)` whenever $`\mu x = c_0 + s (c_1 - c_0)` and
$`s, t \in [0, 1]`. -/
theorem exists_equivariant_flow_apply_eq_add_smul
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x)) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → μ x = c₀ + s • (c₁ - c₀) →
        μ (ψ (t - s) x) = c₀ + t • (c₁ - c₀)) ∧
      ∀ (g : G) t x, ψ t (g • x) = g • ψ t x := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := Fintype.ofFinite ι
  -- Read `μ` in the basis `b`, through the coordinates `L c = (c (b i))ᵢ` of the dual basis.
  let L := b.dualBasis.equivFun.toLinearMap
  have hL : Injective L := b.dualBasis.equivFun.injective
  let κ : M → ι → ℝ := fun x i ↦ μ x (b i)
  have hκL (y : M) : κ y = L (μ y) := funext fun i ↦ (b.dualBasis_equivFun (μ y) i).symm
  have hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ := h.contMDiff_components b
  -- As `κ` is proper, its regular values form an open set, which contains the segment.
  have hU : IsOpen {y | IsRegularValue J 𝓘(ℝ, ι → ℝ) κ y} :=
    isOpen_setOf_isRegularValue_of_isClosedMap hκ (by simp) hμp.isClosedMap
  have hseg : segment ℝ (L c₀) (L c₁) ⊆ {y | IsRegularValue J 𝓘(ℝ, ι → ℝ) κ y} := by
    rw [← LinearMap.coe_toAffineMap, ← image_segment]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, isRegularValue_iff]
    intro x hxz
    have hμx : μ x = z := hL ((hκL x).symm.trans hxz)
    exact (h.isRegularPoint_components_iff b).2 (hreg x (hμx ▸ hz))
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul I G hκ
    hμp (fun g x ↦ funext fun i ↦ by simp only [κ, hμG]) hU
    (fun x hx ↦ isRegularValue_iff.1 hx x rfl) hseg
  refine ⟨ψ, hψ, fun x s t hs ht hx ↦ hL ?_, hψG⟩
  have hLx : κ x = L c₀ + s • (L c₁ - L c₀) := by
    rw [hκL, hx, map_add, map_smul, map_sub]
  rw [← hκL, hψμ x hs ht hLx, map_add, map_smul, map_sub]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [MulAction G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [MulAction G P₁]

/-- *Levels over a segment of regular values are equivariantly diffeomorphic.* In the setting of
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`, let the levels
$`\mu^{-1}(c_0)` and $`\mu^{-1}(c_1)` be the images of {lean}`G`-equivariant smooth embeddings
$`i_0 : P_0 \to M` and $`i_1 : P_1 \to M`. Then there are a {lean}`G`-equivariant diffeomorphism
$`e : P_0 \simeq P_1` and a smooth {lean}`G`-equivariant homotopy $`\Phi : P_0 \times [0, 1] \to M`
from {lean}`i₀` to $`i_1 \circ e` along which {lean}`μ` moves linearly from {lean}`c₀` to
{lean}`c₁`. -/
theorem exists_equivariant_diffeomorph_and_homotopy
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
    (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    (hi₁μ : range i₁ = μ ⁻¹' {c₁}) :
    ∃ (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (Φ : P₀ × Icc (0 : ℝ) 1 → M),
      (∀ (g : G) p, e (g • p) = g • e p) ∧ ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
      (∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
      (∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) ∧ (∀ p, Φ (p, 0) = i₀ p) ∧
      ∀ p, Φ (p, 1) = i₁ (e p) := by
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := h.exists_equivariant_flow_apply_eq_add_smul hμG b hμp hreg
  have hψt (t : ℝ) : ContMDiff J J ∞ (ψ t) := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hμ₀ (p : P₀) : μ (i₀ p) = c₀ := by
    rw [← mem_singleton_iff, ← mem_preimage, ← hi₀μ]
    exact mem_range_self p
  have hμ₁ (p : P₁) : μ (i₁ p) = c₁ := by
    rw [← mem_singleton_iff, ← mem_preimage, ← hi₁μ]
    exact mem_range_self p
  -- The time-one map carries the level `μ⁻¹(c₀)` into `μ⁻¹(c₁)`, and its inverse carries it back.
  have hmem₁ (p : P₀) : ψ 1 (i₀ p) ∈ range i₁ := by
    rw [hi₁μ, mem_preimage, mem_singleton_iff]
    simpa using hψμ (i₀ p) (s := 0) (t := 1) (by simp) (by simp) (by simp [hμ₀])
  have hmem₀ (p : P₁) : ψ (-1) (i₁ p) ∈ range i₀ := by
    rw [hi₀μ, mem_preimage, mem_singleton_iff]
    simpa using hψμ (i₁ p) (s := 1) (t := 0) (by simp) (by simp) (by simp [hμ₁])
  -- So the time-one diffeomorphism carries `i₀` onto the image of `i₁`.
  let Ψ := ψ.toDiffeomorph hψt 1
  have hrange : range (Ψ ∘ i₀) = range i₁ := by
    refine Subset.antisymm (range_subset_iff.2 fun p ↦ by simpa [Ψ] using hmem₁ p) ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hmem₀ p
    refine ⟨q, ?_⟩
    simp only [Ψ, comp_apply, Flow.coe_toDiffeomorph, hq, ← Flow.map_add, add_neg_cancel,
      Flow.map_zero_apply]
  obtain ⟨e, he⟩ :=
    (isSmoothEmbedding_diffeomorph_comp hi₀ Ψ).exists_diffeomorph_of_range_eq hi₁ hrange
  have hf (p : P₀) : i₁ (e p) = ψ 1 (i₀ p) := by simpa [Ψ] using he p
  refine ⟨e, fun p ↦ ψ p.2 (i₀ p.1), fun g p ↦ hi₁.isEmbedding.injective ?_, ?_, fun p t ↦ ?_,
    fun g p t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hf, hi₀G, hψG, hi₁G, hf]
  · exact hψ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
      (hi₀.contMDiff.comp contMDiff_fst))
  · simpa using hψμ (i₀ p) (s := 0) (t := t) (by simp) t.property (by simp [hμ₀])
  · simp only [hi₀G, hψG]
  · simp only [Icc.coe_zero, Flow.map_zero_apply]
  · simp only [Icc.coe_one, hf]

end IsMomentMap

/-! ### The regular levels of an equivariant moment map -/

namespace IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) (hμG : ∀ (g : G) x, μ (g • x) = μ x) {n : ℕ}

/-- *Two regular levels over a segment of regular values are equivariantly diffeomorphic.* For a
compact Lie group {lean}`G` with a {lean}`G`-invariant equivariant moment map {lean}`μ`, proper when
read in a basis {lean}`b` of $`\mathfrak{g}`, and $`d\mu` surjective over the segment from
{lean}`c₀` to {lean}`c₁`, the regular levels $`\mu^{-1}(c_0)` and $`\mu^{-1}(c_1)`, with their
regular-level atlases and the actions of {lean}`G`, are {lean}`G`-equivariantly diffeomorphic
through a smooth {lean}`G`-equivariant homotopy $`\Phi` in {lean}`M` from the inclusion of
$`\mu^{-1}(c_0)` to that of $`\mu^{-1}(c_1)` composed with the diffeomorphism, along which {lean}`μ`
moves linearly from {lean}`c₀` to {lean}`c₁`. -/
theorem exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy [J.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [CompactSpace G] [T2Space G] {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    (hn : Module.finrank ℝ F - Module.finrank ℝ (GroupLieAlgebra I G) = n) :
    letI := h.levelSubMulActionChartedSpace c₀
      (fun x hx ↦ hreg x (hx ▸ left_mem_segment ℝ c₀ c₁)) hn
    letI := h.levelSubMulActionChartedSpace c₁
      (fun x hx ↦ hreg x (hx ▸ right_mem_segment ℝ c₀ c₁)) hn
    letI := h.levelMulAction c₀ hμG
    letI := h.levelMulAction c₁ hμG
    ∃ (e : h.levelSubMulAction c₀ ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ h.levelSubMulAction c₁)
      (Φ : h.levelSubMulAction c₀ × Icc (0 : ℝ) 1 → M),
      (∀ (g : G) z, e (g • z) = g • e z) ∧ ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡∂ 1)) J ∞ Φ ∧
      (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
      (∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧ (∀ z, Φ (z, 0) = z) ∧
      ∀ z, Φ (z, 1) = e z := by
  have hreg₀ (x : M) (hx : μ x = c₀) := hreg x (hx ▸ left_mem_segment ℝ c₀ c₁)
  have hreg₁ (x : M) (hx : μ x = c₁) := hreg x (hx ▸ right_mem_segment ℝ c₀ c₁)
  let := h.levelSubMulActionChartedSpace c₀ hreg₀ hn
  let := h.levelSubMulActionChartedSpace c₁ hreg₁ hn
  let := h.levelMulAction c₀ hμG
  let := h.levelMulAction c₁ hμG
  have hrange (c : Module.Dual ℝ (GroupLieAlgebra I G)) :
      range (Subtype.val : h.levelSubMulAction c → M) = μ ⁻¹' {c} := by
    rw [Subtype.range_coe]
    exact h.coe_levelSubMulAction
  exact h.toIsMomentMap.exists_equivariant_diffeomorph_and_homotopy hμG b hμp hreg
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg₀ hn)
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn) (h.coe_smul_levelMulAction hμG)
    (h.coe_smul_levelMulAction hμG)
    (hrange c₀) (hrange c₁)

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
