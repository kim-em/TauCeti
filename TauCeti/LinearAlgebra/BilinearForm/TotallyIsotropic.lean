/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import scripts.DocRoles

set_option doc.verso true

/-!
# Enlarging totally isotropic subspaces of a reflexive form

A submodule $`W` is totally isotropic for a bilinear form $`B` when
$`W \le \operatorname{orthogonal}_B(W)`. This file records how such a $`W` interacts with a single
vector $`v \bot W`. For a reflexive form, if $`v` is itself isotropic then $`W + R v` is again
totally isotropic, the case of scalar values of
{name}`LinearMap.IsRefl.sup_span_singleton_le_orthogonalBilin`. If instead $`B v v \ne 0`, over a
field, the line $`K v` splits off the orthogonal complement: $`(W + K v)^\perp + K v = W^\perp`. In
particular, when $`\dim W^\perp \ge \dim W + 2`, the totally isotropic $`W` is a proper subspace of
$`(W + K v)^\perp`, which is the room needed to look for a second vector there.

These are the linear-algebra steps of building an invariant maximal isotropic subspace for a
symmetric form one vector at a time.

## Main declarations

* {forward}`LinearMap.BilinForm.IsRefl.sup_span_singleton_le_orthogonal`: adjoining an isotropic
  vector orthogonal to a totally isotropic submodule keeps it totally isotropic.
* {forward}`LinearMap.BilinForm.orthogonal_sup_span_singleton_sup_span_singleton`: a non-isotropic
  $`v \bot W` splits $`W^\perp` as $`(W + K v)^\perp + K v`.
* {forward}`LinearMap.BilinForm.IsRefl.lt_orthogonal_sup_span_singleton`: a totally isotropic $`W`
  with $`\dim W + 2 \le \dim W^\perp` is a proper subspace of $`(W + K v)^\perp` for a non-isotropic
  $`v \bot W`.
-/

public section

namespace LinearMap.BilinForm

open Module Submodule

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M}

/-- Adjoining an isotropic vector orthogonal to a totally isotropic submodule keeps it totally
isotropic, for a reflexive form. No nondegeneracy or characteristic assumption is needed. -/
theorem IsRefl.sup_span_singleton_le_orthogonal (hB : B.IsRefl) {W : Submodule R M}
    (hW : W ≤ B.orthogonal W) {v : M} (hv : v ∈ B.orthogonal W) (hvv : B v v = 0) :
    W ⊔ R ∙ v ≤ B.orthogonal (W ⊔ R ∙ v) := by
  simpa only [orthogonal] using LinearMap.IsRefl.sup_span_singleton_le_orthogonalBilin hB hW hv hvv

end CommSemiring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- A non-isotropic vector $`v \bot W` splits the orthogonal complement of {lean}`W`: every vector
orthogonal to {lean}`W` is a multiple of {lean}`v` plus a vector orthogonal to $`W + K v`. No
symmetry of the form is needed. -/
theorem orthogonal_sup_span_singleton_sup_span_singleton {W : Submodule K V} {v : V}
    (hv : v ∈ B.orthogonal W) (hvv : B v v ≠ 0) :
    B.orthogonal (W ⊔ K ∙ v) ⊔ K ∙ v = B.orthogonal W := by
  have hspan : K ∙ v ≤ B.orthogonal W := span_le.mpr (by simpa using hv)
  have hsup : B.orthogonal (W ⊔ K ∙ v) = B.orthogonal W ⊓ B.orthogonal (K ∙ v) :=
    orthogonalBilin_sup _ _
  rw [hsup, inf_sup_assoc_of_le _ hspan, sup_comm, span_singleton_sup_orthogonal_eq_top hvv,
    inf_top_eq]

/-- If $`v \bot W` is not isotropic and $`\dim W + 2 \le \dim W^\perp`, then a totally isotropic
{lean}`W` is a proper subspace of $`(W + K v)^\perp`, for a reflexive form on a finite-dimensional
space. -/
theorem IsRefl.lt_orthogonal_sup_span_singleton [FiniteDimensional K V] (hB : B.IsRefl)
    {W : Submodule K V} (hW : W ≤ B.orthogonal W) {v : V} (hv : v ∈ B.orthogonal W)
    (hvv : B v v ≠ 0) (hdim : finrank K W + 2 ≤ finrank K (B.orthogonal W)) :
    W < B.orthogonal (W ⊔ K ∙ v) := by
  refine lt_of_le_of_ne ?_ fun h ↦ ?_
  · rw [orthogonal, orthogonalBilin_sup, orthogonalBilin_span_singleton]
    exact le_inf hW fun w hw ↦ hB _ _ (hv w hw)
  · have h₁ := finrank_add_le_finrank_add_finrank (B.orthogonal (W ⊔ K ∙ v)) (K ∙ v)
    rw [orthogonal_sup_span_singleton_sup_span_singleton hv hvv, ← h,
      finrank_span_singleton fun h0 ↦ hvv (by simp [h0])] at h₁
    omega

end Field

end LinearMap.BilinForm
