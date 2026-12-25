/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations and rotation of lozenge Gibbs measures

A permutation $`\pi` of the edges of the triangular lattice that carries faces to faces (there is a
permutation $`\sigma` of the faces with
$`\pi(e) \in \operatorname{edges}(\sigma(f)) \iff e \in \operatorname{edges}(f)`) acts on
configurations by $`\omega \mapsto \omega \circ \pi^{-1}`, whose edge set is the image under $`\pi`
of the edge set of $`\omega`. It carries plane tilings to plane tilings, cylinders to cylinders and
the windows of the cylinder identities to windows, so it carries lozenge Gibbs measures to lozenge
Gibbs measures ({forward}`TauCeti.IsLozengeGibbs.map_edgePermConfig`). The translations and the
rotation $`\rho` of order three are such permutations ({forward}`TauCeti.IsLozengeGibbs.map_vadd`,
{forward}`TauCeti.IsLozengeGibbs.map_rot`). Since $`\rho` commutes with the translations up to
$`\rho` on the translation vector, it also preserves translation invariance, hence
$`\mathcal{G}_{\mathrm{inv}}` ({forward}`TauCeti.map_edgePermConfig_rot_mem_lozengeGibbsInvariant`).

## Main statements

* {forward}`TauCeti.IsLozengeGibbs.map_edgePermConfig`: lozenge Gibbs measures are preserved by the
  permutations of the edges that carry faces to faces.
* {forward}`TauCeti.IsLozengeGibbs.map_vadd`, {forward}`TauCeti.IsLozengeGibbs.map_rot`: they are
  preserved by the translations and by $`\rho`.
* {forward}`TauCeti.vaddInvariantMeasure_map_edgePermConfig_rot`,
  {forward}`TauCeti.map_edgePermConfig_rot_mem_lozengeGibbsInvariant`: $`\rho` commutes with the
  translations up to $`\rho` on the translation vector ({forward}`TauCeti.edgePermConfig_rot_vadd`),
  so it preserves translation invariance and the invariant lozenge Gibbs measures
  $`\mathcal{G}_{\mathrm{inv}}`.
* {forward}`TauCeti.ergodicVAdd_map_edgePermConfig_rot`: $`\rho` preserves ergodicity under the
  translations.
* {forward}`TauCeti.edgePermConfig_rot_decide_k_eq`: $`\rho` carries the frozen configuration of
  direction $`k` to that of direction $`k + 1`.

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 13.4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-! ### Permutations of edges carrying faces to faces -/

/-- A permutation {lean}`π` of the edges acts on configurations by
$`\omega \mapsto \omega \circ \pi^{-1}`, whose edge set is the image under {lean}`π` of the edge set
of $`\omega`. -/
def edgePermConfig (π : Equiv.Perm TriEdge) : (TriEdge → Bool) ≃ᵐ (TriEdge → Bool) :=
  MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl Bool)

@[simp] theorem edgePermConfig_apply (π : Equiv.Perm TriEdge) (ω : TriEdge → Bool) (e : TriEdge) :
    edgePermConfig π ω e = ω (π.symm e) :=
  (rfl)

theorem setOf_edgePermConfig_eq_true (π : Equiv.Perm TriEdge) (ω : TriEdge → Bool) :
    {e | edgePermConfig π ω e = true} = π '' {e | ω e = true} := by
  ext e
  rw [Equiv.image_eq_preimage_symm]
  simp

/-- *Lozenge Gibbs measures are preserved by the permutations of the edges that carry faces to
faces.* -/
theorem IsLozengeGibbs.map_edgePermConfig {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ)
    {π : Equiv.Perm TriEdge} {σ : Equiv.Perm TriFace}
    (hπσ : ∀ e f, π e ∈ (σ f).edges ↔ e ∈ f.edges) :
    IsLozengeGibbs (μ.map (edgePermConfig π)) := by
  classical
  obtain ⟨hprob, hnull, hcyl⟩ := isLozengeGibbs_iff.1 h
  have htile : ∀ ω, IsTiling univ {e | edgePermConfig π ω e = true} ↔
      IsTiling univ {e | ω e = true} := fun ω => by
    rw [setOf_edgePermConfig_eq_true, isTiling_univ_image_iff hπσ]
  -- Cylinders pull back to cylinders on the preimage window.
  have hpre : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      edgePermConfig π ⁻¹' {η | ∀ e ∈ E, η e = ω e} =
        {η | ∀ e ∈ E.map π.symm.toEmbedding, η e = ω (π e)} := fun E ω => by
    ext η
    simp only [mem_preimage, mem_ofPred_eq, edgePermConfig_apply, Finset.mem_map_equiv,
      Equiv.symm_symm]
    exact ⟨fun h e he => by simpa using h (π e) he,
      fun h e he => by simpa using h (π.symm e) (by simpa using he)⟩
  refine isLozengeGibbs_iff.2 ⟨⟨?_⟩, ?_, fun F E ω ω' hω hω' hF hE => ?_⟩
  · rw [(edgePermConfig π).map_apply, preimage_univ, measure_univ]
  · rw [(edgePermConfig π).map_apply]
    convert hnull using 2
    ext η
    exact not_congr (htile η)
  · rw [(edgePermConfig π).map_apply, (edgePermConfig π).map_apply, hpre, hpre]
    refine hcyl (F.map π.symm.toEmbedding) _ (ω ∘ π) (ω' ∘ π) ?_ ?_ ?_ ?_
    · simpa using (htile (ω ∘ π)).1 (by simpa using hω)
    · simpa using (htile (ω' ∘ π)).1 (by simpa using hω')
    · intro e he
      exact hF (π e) (by simpa using he)
    · intro e he f e' hef he'f
      have he₁ : π e ∈ F := by simpa using he
      have := hE (π e) he₁ (σ f) (π e') ((hπσ e f).2 hef) ((hπσ e' f).2 he'f)
      simpa using this

/-- *Lozenge Gibbs measures are preserved by the translations.* -/
theorem IsLozengeGibbs.map_vadd {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ)
    (w : ℤ × ℤ) : IsLozengeGibbs (μ.map (w +ᵥ ·)) := by
  have hπσ : ∀ e f, AddAction.toPerm w e ∈ (AddAction.toPerm w f : TriFace).edges ↔
      e ∈ f.edges := fun e f => TriEdge.vadd_mem_edges_vadd
  have hφ : (w +ᵥ · : (TriEdge → Bool) → TriEdge → Bool) =
      edgePermConfig (AddAction.toPerm w) := by
    funext ω e
    simp
  rw [hφ]
  exact h.map_edgePermConfig hπσ

/-- *Lozenge Gibbs measures are preserved by the rotation $`\rho`.* -/
theorem IsLozengeGibbs.map_rot {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ) :
    IsLozengeGibbs (μ.map (edgePermConfig TriEdge.rot)) :=
  h.map_edgePermConfig (σ := TriFace.rot) fun _ _ => TriEdge.rot_mem_edges_rot

/-- $`\rho` commutes with the translations of configurations up to $`\rho` on the translation
vector. -/
@[simp] theorem edgePermConfig_rot_vadd (w : ℤ × ℤ) (ω : TriEdge → Bool) :
    edgePermConfig TriEdge.rot (w +ᵥ ω) = latticeRot w +ᵥ edgePermConfig TriEdge.rot ω := by
  funext e
  obtain ⟨e, rfl⟩ := TriEdge.rot.surjective e
  simp only [edgePermConfig_apply, vadd_config_apply, Equiv.symm_apply_apply]
  rw [← map_neg, ← TriEdge.rot_vadd, Equiv.symm_apply_apply]

/-- $`\rho` carries the frozen configuration of all edges of direction {lean}`k` to that of all
edges of direction $`k + 1`. -/
@[simp] theorem edgePermConfig_rot_decide_k_eq (k : Fin 3) :
    edgePermConfig TriEdge.rot (fun e => decide (e.k = k)) = fun e => decide (e.k = k + 1) := by
  funext e
  obtain ⟨e, rfl⟩ := TriEdge.rot.surjective e
  simp

/-- The rotation $`\rho` carries translation-invariant measures to translation-invariant measures.
-/
instance vaddInvariantMeasure_map_edgePermConfig_rot (μ : Measure (TriEdge → Bool))
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (μ.map (edgePermConfig TriEdge.rot)) := by
  refine ⟨fun w s hs => ?_⟩
  have hpre : edgePermConfig TriEdge.rot ⁻¹' ((w +ᵥ ·) ⁻¹' s) =
      (latticeRot.symm w +ᵥ ·) ⁻¹' (edgePermConfig TriEdge.rot ⁻¹' s) := by
    ext ω
    simp
  rw [Measure.map_apply (edgePermConfig TriEdge.rot).measurable (measurable_const_vadd w hs),
    hpre, VAddInvariantMeasure.measure_preimage_vadd _
      ((edgePermConfig TriEdge.rot).measurable hs),
    Measure.map_apply (edgePermConfig TriEdge.rot).measurable hs]

/-- *The rotation preserves $`\mathcal{G}_{\mathrm{inv}}`.* -/
theorem map_edgePermConfig_rot_mem_lozengeGibbsInvariant {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) :
    μ.map (edgePermConfig TriEdge.rot) ∈ lozengeGibbsInvariant := by
  obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
  exact mem_lozengeGibbsInvariant_iff.2 ⟨hG.map_rot, inferInstance⟩

/-- *The rotation preserves ergodicity.* If {lean}`μ` is ergodic under the translations, so is
$`\rho_* \mu`: the preimage under $`\rho` of a set invariant under the translations is invariant
under the translations, $`\rho` commuting with them up to $`\rho` on the translation vector. -/
theorem ergodicVAdd_map_edgePermConfig_rot {μ : Measure (TriEdge → Bool)}
    (h : ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ) :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) (μ.map (edgePermConfig TriEdge.rot)) := by
  have := h.toVAddInvariantMeasure
  refine (ergodicVAdd_iff _ _ _).2 ⟨inferInstance, fun {s} hs hinv => ?_⟩
  have hT : MeasurePreserving (edgePermConfig TriEdge.rot) μ
      (μ.map (edgePermConfig TriEdge.rot)) :=
    (edgePermConfig TriEdge.rot).measurable.measurePreserving μ
  refine (hT.aeconst_preimage hs.nullMeasurableSet).1
    (h.aeconst_of_forall_preimage_vadd_ae_eq ((edgePermConfig TriEdge.rot).measurable hs)
      fun w => ?_)
  have hpre : (w +ᵥ ·) ⁻¹' (edgePermConfig TriEdge.rot ⁻¹' s) =
      edgePermConfig TriEdge.rot ⁻¹' ((latticeRot w +ᵥ ·) ⁻¹' s) := by
    ext ω
    simp
  rw [hpre]
  exact hT.quasiMeasurePreserving.preimage_ae_eq (hinv (latticeRot w))

end TauCeti
