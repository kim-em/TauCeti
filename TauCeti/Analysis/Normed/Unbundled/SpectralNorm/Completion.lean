/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.Analysis.Normed.Field.Completion
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebra isomorphisms of algebraic extensions extend to completions

Let $`K` be a complete field with an ultrametric absolute value, and $`E`, $`E'` normed fields over
$`K` with $`E` algebraic over $`K`. Both norms are spectral norms, so every $`K`-algebra isomorphism
$`\varphi : E \simeq_{K} E'` is an isometry ({name}`AlgHom.isometry`), and it extends to a
continuous $`K`-algebra isomorphism {forward}`AlgEquiv.completion` of φ between the uniform
completions. This file develops that extension: it agrees with $`\varphi` on $`E`, is the unique
continuous map doing so, is an isometry, and is functorial in $`\varphi`.

Functoriality gives the transport of automorphisms between completions: completing the conjugate
{name}`AlgEquiv.autCongr` φ σ of an automorphism $`\sigma` of $`E` gives the conjugate of
{forward}`AlgEquiv.completion` of σ by {forward}`AlgEquiv.completion` of φ. Applied to two algebraic
closures of a complete non-archimedean field, this compares the actions of the absolute Galois
group on the two completed algebraic closures.

## Main definitions

* {forward}`AlgEquiv.completion` φ: the extension a continuous $`K`-algebra isomorphism from
  $`\operatorname{Completion}(E)` to $`\operatorname{Completion}(E')` of a $`K`-algebra isomorphism
  $`\varphi : E \simeq_{K} E'` of normed fields with $`E` algebraic over $`K`.

## Main results

* {forward}`AlgEquiv.completion_coe`: {forward}`AlgEquiv.completion` of φ extends $`\varphi`.
* {forward}`AlgEquiv.eq_completion_of_continuous`: it is the unique continuous map extending
  $`\varphi`.
* {forward}`AlgEquiv.isometry_completion`: it is an isometry.
* {forward}`AlgEquiv.completion_refl`, {forward}`AlgEquiv.completion_trans`,
  {forward}`AlgEquiv.completion_symm`: functoriality.
* {forward}`AlgEquiv.completion_autCongr`: completion commutes with conjugation.
* {forward}`AlgEquiv.coe_completion_restrictScalars`: the extension does not depend on the base
  field.
* {forward}`IntermediateField.completionEmbedding_completion`: the embedding intertwines compatible
  completed automorphisms. For normal intermediate fields, this applies to every ambient
  automorphism and its restriction
  ({forward (full := IntermediateField.completionEmbedding_restrictNormal_completion)}`completionEmbedding_restrictNormal_completion`).

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

noncomputable section

open UniformSpace

namespace AlgEquiv

variable {K E E' E'' : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField E] [NormedAlgebra K E] [Algebra.IsAlgebraic K E]
  [NormedField E'] [NormedAlgebra K E'] [NormedField E''] [NormedAlgebra K E'']

/-- The inverse of a {lean}`K`-algebra isomorphism of normed fields, algebraic over a complete
ultrametric field {lean}`K`, is an isometry. -/
theorem isometry_symm_of_isAlgebraic (φ : E ≃ₐ[K] E') : Isometry φ.symm :=
  φ.toAlgHom.isometry.right_inv φ.apply_symm_apply

/-- The extension {lean}`Completion E ≃A[K] Completion E'` of a {lean}`K`-algebra isomorphism
{lean}`φ : E ≃ₐ[K] E'` of normed fields with {lean}`E` algebraic over a complete ultrametric field
{lean}`K`: the completion of {lean}`φ`, which is an isometry ({name}`AlgHom.isometry`). -/
def completion (φ : E ≃ₐ[K] E') : Completion E ≃A[K] Completion E' where
  toAlgEquiv := Completion.mapAlgEquiv φ φ.toAlgHom.isometry.continuous
    φ.isometry_symm_of_isAlgebraic.continuous
  continuous_toFun := Completion.continuous_mapAlgEquiv φ _ _
  continuous_invFun := Completion.continuous_mapAlgEquiv_symm φ _ _

/-- {lean}`φ.completion` is the completion of {lean}`φ`. -/
theorem completion_apply (φ : E ≃ₐ[K] E') (x : Completion E) :
    φ.completion x = Completion.map φ x :=
  Completion.mapAlgEquiv_apply φ _ _ x

/-- The inverse of {lean}`φ.completion` is the completion of {lean}`φ.symm`. -/
theorem completion_symm_apply (φ : E ≃ₐ[K] E') (y : Completion E') :
    φ.completion.symm y = Completion.map φ.symm y :=
  Completion.mapAlgEquiv_symm_apply φ _ _ y

/-- {lean}`φ.completion` extends {lean}`φ`. -/
@[simp]
theorem completion_coe (φ : E ≃ₐ[K] E') (x : E) : φ.completion x = (φ x : Completion E') :=
  Completion.mapAlgEquiv_coe φ _ _ x

/-- The inverse of {lean}`φ.completion` extends {lean}`φ.symm`. -/
@[simp]
theorem completion_symm_coe (φ : E ≃ₐ[K] E') (y : E') :
    φ.completion.symm y = (φ.symm y : Completion E) := by
  rw [ContinuousAlgEquiv.symm_apply_eq, completion_coe, apply_symm_apply]

/-- *Uniqueness of the extension*: a continuous map {lean}`Completion E → Completion E'` extending
{lean}`φ` is {lean}`φ.completion`. -/
theorem eq_completion_of_continuous (φ : E ≃ₐ[K] E') {f : Completion E → Completion E'}
    (hf : Continuous f) (h : ∀ x : E, f x = (φ x : Completion E')) : f = φ.completion :=
  Completion.ext hf φ.completion.continuous fun x ↦ by rw [h, completion_coe]

/-- {lean}`φ.completion` is an isometry. -/
theorem isometry_completion (φ : E ≃ₐ[K] E') : Isometry φ.completion := by
  have h : ⇑φ.completion = Completion.map φ := funext φ.completion_apply
  rw [h]
  exact φ.toAlgHom.isometry.completion_map

/-- {lean}`φ.completion` preserves the norm. -/
@[simp]
theorem norm_completion (φ : E ≃ₐ[K] E') (x : Completion E) : ‖φ.completion x‖ = ‖x‖ := by
  simpa using φ.isometry_completion.norm_map_of_map_zero (map_zero _) x

/-- the map sending φ to {name}`AlgEquiv.completion` of φ is injective:
{forward}`AlgEquiv.completion` of φ restricts to $`\varphi` on {lean}`E`. -/
theorem completion_injective : Function.Injective (completion (K := K) (E := E) (E' := E')) :=
  fun φ ψ h ↦ ext fun x ↦ Completion.coe_injective E' <| by
    rw [← completion_coe, ← completion_coe, h]

/-- The extension of the identity is the identity. -/
@[simp]
theorem completion_refl :
    (AlgEquiv.refl : E ≃ₐ[K] E).completion = ContinuousAlgEquiv.refl K (Completion E) :=
  ContinuousAlgEquiv.ext (eq_completion_of_continuous _ continuous_id fun _ ↦ rfl).symm

/-- *Functoriality*: the extension of {lean}`φ.trans ψ` is {lean}`φ.completion.trans ψ.completion`.
-/
theorem completion_trans [Algebra.IsAlgebraic K E'] (φ : E ≃ₐ[K] E') (ψ : E' ≃ₐ[K] E'') :
    (φ.trans ψ).completion = φ.completion.trans ψ.completion :=
  ContinuousAlgEquiv.ext <| (eq_completion_of_continuous _
    (ψ.completion.continuous.comp φ.completion.continuous) fun x ↦ by
      rw [Function.comp_apply, completion_coe, completion_coe, trans_apply]).symm

/-- {lean}`(φ.trans ψ).completion x = ψ.completion (φ.completion x)`. -/
@[simp]
theorem completion_trans_apply [Algebra.IsAlgebraic K E'] (φ : E ≃ₐ[K] E') (ψ : E' ≃ₐ[K] E'')
    (x : Completion E) : (φ.trans ψ).completion x = ψ.completion (φ.completion x) := by
  rw [completion_trans, ContinuousAlgEquiv.trans_apply]

/-- The inverse of {lean}`φ.completion` is the extension of {lean}`φ.symm`. -/
@[simp]
theorem completion_symm [Algebra.IsAlgebraic K E'] (φ : E ≃ₐ[K] E') :
    φ.completion.symm = φ.symm.completion :=
  ContinuousAlgEquiv.ext <| funext fun y ↦ by
    rw [completion_symm_apply, completion_apply]

/-- *Transport of automorphisms*: the extension of the conjugate $`\varphi \sigma \varphi^{-1}` (an
automorphism of {lean}`E'`) of an automorphism {lean}`σ` of {lean}`E` by {lean}`φ : E ≃ₐ[K] E'` is
the conjugate of {lean}`σ.completion` by {lean}`φ.completion`. -/
theorem completion_autCongr [Algebra.IsAlgebraic K E'] (φ : E ≃ₐ[K] E') (σ : E ≃ₐ[K] E) :
    (autCongr φ σ).completion = φ.completion.symm.trans (σ.completion.trans φ.completion) := by
  rw [autCongr_apply, completion_trans, completion_trans, completion_symm]

/-- {lean}`(autCongr φ σ).completion y = φ.completion (σ.completion (φ.completion.symm y))`. -/
theorem completion_autCongr_apply [Algebra.IsAlgebraic K E'] (φ : E ≃ₐ[K] E') (σ : E ≃ₐ[K] E)
    (y : Completion E') :
    (autCongr φ σ).completion y = φ.completion (σ.completion (φ.completion.symm y)) := by
  rw [completion_autCongr, ContinuousAlgEquiv.trans_apply, ContinuousAlgEquiv.trans_apply]

section Tower

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [Algebra K L]
  [NormedAlgebra L E] [Algebra.IsAlgebraic L E] [NormedAlgebra L E'] [IsScalarTower K L E]
  [IsScalarTower K L E']

/-- *The extension does not depend on the base field.* For a tower $`K \to L \to E`, the extension
of an {lean}`L`-algebra isomorphism {lean}`φ` computed over {lean}`L` is the extension of {lean}`φ`
viewed as a {lean}`K`-algebra isomorphism. -/
@[simp]
theorem coe_completion_restrictScalars (φ : E ≃ₐ[L] E') :
    ⇑((φ.restrictScalars K).completion) = ⇑φ.completion :=
  funext fun x ↦ by rw [completion_apply, completion_apply, coe_restrictScalars]

end Tower

end AlgEquiv

namespace IntermediateField

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

/-- Compatible automorphisms of an intermediate field and its ambient field remain compatible
with the embedding after completion. Normality of the intermediate field is not required. -/
theorem completionEmbedding_completion (E : IntermediateField K L)
    (τ : E ≃ₐ[K] E) (σ : L ≃ₐ[K] L) (h : ∀ y : E, E.val (τ y) = σ (E.val y))
    (x : Completion E) :
    E.completionEmbedding (τ.completion x) = σ.completion (E.completionEmbedding x) := by
  simp only [coe_completionEmbedding, AlgEquiv.completion_apply]
  have hE : Isometry E.val := isometry_subtypeVal
  calc
    _ = Completion.map (E.val ∘ τ) x :=
      congrFun (Completion.map_comp hE.uniformContinuous
        τ.toAlgHom.isometry.uniformContinuous) x
    _ = Completion.map (σ ∘ E.val) x :=
      congrArg (fun f : E → L ↦ Completion.map f x) (funext h)
    _ = _ := (congrFun (Completion.map_comp σ.toAlgHom.isometry.uniformContinuous
      hE.uniformContinuous) x).symm

/-- Completing a restricted automorphism commutes with the intermediate-field embedding. -/
@[simp]
theorem completionEmbedding_restrictNormal_completion (E : IntermediateField K L) [Normal K E]
    (σ : L ≃ₐ[K] L) (x : Completion E) :
    E.completionEmbedding ((σ.restrictNormal E).completion x) =
      σ.completion (E.completionEmbedding x) :=
  E.completionEmbedding_completion (σ.restrictNormal E) σ
    (AlgEquiv.restrictNormal_apply E σ) x

end IntermediateField
