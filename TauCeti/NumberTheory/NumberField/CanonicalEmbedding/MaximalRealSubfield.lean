/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import scripts.DocRoles

set_option doc.verso true

/-!
# The Minkowski space of the maximal real subfield

When $`E` is a CM field, its maximal real subfield $`E^+` is totally real and its infinite places
are the restrictions of those of $`E`, one for each; so the Minkowski space of $`E^+` is,
measure-preservingly, the space $`\mathbb{R}^f` of real functions on the infinite places of $`E`,
with $`a \in E^+` going to $`v \mapsto \operatorname{Re} \Phi_v(a)`; here $`\Phi_v(a)` is itself
real ({name}`NumberField.InfinitePlace.im_embedding_maximalRealSubfield`).

## Main declarations

* {forward}`NumberField.IsCMField.exists_measurePreserving_mixedSpace_maximalRealSubfield`: the
  Minkowski space of $`E^+` is $`\mathbb{R}^f`, measure-preservingly.

## Provenance

Ported from the source project's lemma on the existence of a mixed-embedding equivalence for the
maximal real subfield in
[src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean][EmbeddingsAndDifferent] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[EmbeddingsAndDifferent]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

open scoped Classical in
/-- The Minkowski space of the maximal real subfield $`E^+` of a CM field {lean}`E` is, measure
preservingly, the space of real functions on the infinite places of {lean}`E`, with the image of
$`a \in E^+` going to $`v \mapsto \operatorname{Re} \Phi_v(a)`. -/
theorem exists_measurePreserving_mixedSpace_maximalRealSubfield :
    ∃ e : mixedEmbedding.mixedSpace E⁺ ≃ₗ[ℝ] (InfinitePlace E → ℝ), MeasurePreserving e ∧
      ∀ a : E⁺, e (mixedEmbedding E⁺ a) = fun v ↦ (v.embedding (a : E)).re := by
  -- `E⁺` has no complex place, and its real places are those of `E` restricted to `E⁺`
  have : IsEmpty {w : InfinitePlace E⁺ // w.IsComplex} :=
    ⟨fun w ↦ not_isReal_iff_isComplex.mpr w.property (IsTotallyReal.isReal _)⟩
  let σ : InfinitePlace E ≃ {w : InfinitePlace E⁺ // w.IsReal} :=
    (equivInfinitePlace E).trans (Equiv.subtypeUnivEquiv IsTotallyReal.isReal).symm
  refine ⟨.prodUnique ≪≫ₗ .funCongrLeft ℝ ℝ σ, ?_, fun a ↦ funext fun v ↦ ?_⟩
  · have h_fst : MeasurePreserving (Prod.fst : mixedEmbedding.mixedSpace E⁺ →
        ({w : InfinitePlace E⁺ // w.IsReal} → ℝ)) := by
      rw [Measure.volume_eq_prod,
        Measure.volume_pi_eq_dirac (ι := {w : InfinitePlace E⁺ // w.IsComplex})]
      exact measurePreserving_fst
    exact ((volume_measurePreserving_piCongrLeft _ σ).symm _).comp h_fst
  · -- the real embedding of the restriction of `v` is `Φ_v` on `E⁺`, which is real there
    have h_emb := comap_embedding_of_isReal (algebraMap E⁺ E) (w := v) (IsTotallyReal.isReal _)
    have h_re : v.embedding (algebraMap E⁺ E a) = (v.embedding (a : E)).re := by
      rw [Algebra.algebraMap_ofSubsemiring_apply]
      exact Complex.ext (Complex.ofReal_re _).symm (by
        rw [Complex.ofReal_im]; exact im_embedding_maximalRealSubfield v a)
    apply Complex.ofReal_injective
    simpa [σ, embedding_of_isReal_apply, equivInfinitePlace_apply, h_emb] using h_re

end NumberField.IsCMField
