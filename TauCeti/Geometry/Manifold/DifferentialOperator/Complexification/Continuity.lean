/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of complexified section operators

Let $`D : \Gamma(V) \to \Gamma(W)` be a real-linear operator between the $`C^r` and $`C^{r'}`
sections of real vector bundles, and $`D_{\mathbb{C}}` its complexification
({name}`ContMDiffSection.complexifyLinearMap`), acting on the sections of $`\mathbb{C} \otimes V`
and $`\mathbb{C} \otimes W`. Give the real sections the topologies
{name}`ContMDiffSection.frameTopology` of families of frames, and the complexified sections those of
the complexified frames. Then $`D_{\mathbb{C}}` is continuous exactly when $`D` is
({forward}`ContMDiffSection.continuous_complexifyLinearMap_iff`): $`D` is the real part of
$`D_{\mathbb{C}}` on the real sections included as $`1 \otimes s`, and $`D_{\mathbb{C}}` applies
$`D` to the real and imaginary parts of a section, and these inclusions and projections are
continuous ({name}`ContMDiffSection.oneTmulCLM`, {name}`ContMDiffSection.realPartCLM`).

Analytic properties of complex operators thus transfer to the real operators they complexify:
for instance the continuity of pseudodifferential operators, which are defined on complex
bundles, applies to real operators whose complexifications are pseudodifferential.
-/

public noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, TauCeti.IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, TauCeti.IsComplexificationTopology (W x)]
  {r r' : ℕ∞ω} [ContMDiffVectorBundle r F V I] [ContMDiffVectorBundle r' G W I]
  [IsManifold I r M] [IsManifold I r' M]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {κ : Type*} (e' : κ → Trivialization G (π G W)) [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)

/-- *A section operator is continuous exactly when its complexification is.* For the $`C^r` and
$`C^{r'}` topologies of families of frames of the real bundles, and those of the complexified frames
on the complexified bundles, the complexification $`D_{\mathbb{C}}` of a real-linear operator
{lean}`D` between sections is continuous if and only if {lean}`D` is. -/
theorem continuous_complexifyLinearMap_iff {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯} :
    letI := frameTopology (I := I) (n := r) e U hU
    letI := frameTopology (I := I) (n := r) (fun i ↦ (e i).complexification) U
      (Trivialization.subset_baseSet_complexification e hU)
    letI := frameTopology (I := I) (n := r') e' U' hU'
    letI := frameTopology (I := I) (n := r') (fun j ↦ (e' j).complexification) U'
      (Trivialization.subset_baseSet_complexification e' hU')
    Continuous (complexifyLinearMap D) ↔ Continuous D := by
  let := frameTopology (I := I) (n := r) e U hU
  let := frameTopology (I := I) (n := r) (fun i ↦ (e i).complexification) U
    (Trivialization.subset_baseSet_complexification e hU)
  let := frameTopology (I := I) (n := r') e' U' hU'
  let := frameTopology (I := I) (n := r') (fun j ↦ (e' j).complexification) U'
    (Trivialization.subset_baseSet_complexification e' hU')
  let := isTopologicalAddGroup_frameTopology (I := I) (n := r') (fun j ↦ (e' j).complexification)
    U' (Trivialization.subset_baseSet_complexification e' hU')
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `D s` is the real part of `D_ℂ (1 ⊗ s)`.
    refine ((realPartCLM e' U' hU').continuous.comp
      (h.comp (oneTmulCLM e U hU).continuous)).congr fun s ↦ ?_
    simp
  · -- `D_ℂ σ = 1 ⊗ D (re σ) + i ⊗ D (im σ)`.
    refine (((oneTmulCLM e' U' hU').continuous.comp (h.comp (realPartCLM e U hU).continuous)).add
      ((ITmulCLM e' U' hU').continuous.comp
        (h.comp (imaginaryPartCLM e U hU).continuous))).congr fun σ ↦ ?_
    simp [complexifyLinearMap_apply]

end ContMDiffSection
