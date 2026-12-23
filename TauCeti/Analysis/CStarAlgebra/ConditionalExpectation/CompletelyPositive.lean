/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import scripts.DocRoles

set_option doc.verso true
/-! # Complete positivity of C⋆-conditional expectations

Every {name (full := TauCeti.CStarConditionalExpectation)}`CStarConditionalExpectation`
$`E : A \to B` onto
{forward_lean (ns := TauCeti)}`fun {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (ι : B →⋆ₐ[ℂ] A) => ι`
is completely positive
({forward_lean (ns := TauCeti)}`∀ {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (ι : B →⋆ₐ[ℂ] A), CompletelyPositiveMapClass (CStarConditionalExpectation ι) A B`),
hence preserves positivity on {forward_lean}`CStarMatrix n n A` (Paulsen, Theorem 3.4; Takesaki,
_Theory of Operator Algebras I_, IV.3.4). -/
public section
open scoped CStarAlgebra
namespace TauCeti.CStarConditionalExpectation
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] A}
/-- Every C⋆-conditional expectation is completely positive. -/
instance instCompletelyPositiveMapClass :
    CompletelyPositiveMapClass (CStarConditionalExpectation ι) A B where
  map_cstarMatrix_nonneg' E k M hM := by
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x ↦ ?_
    simp_rw [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_nonneg fun l _ ↦ E.sum_star_mul_map_mul_nonneg Finset.univ (R l) x
end TauCeti.CStarConditionalExpectation
