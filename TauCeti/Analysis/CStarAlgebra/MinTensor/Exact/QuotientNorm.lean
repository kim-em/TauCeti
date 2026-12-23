/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient-norm formulation of exactness

For a closed ideal $`J` of a C\*-algebra $`B`, write $`q : B \to B/J` for the quotient map. A
C\*-algebra $`A` is exact ({name}`TauCeti.CStarAlgebra.IsExact`) exactly when, for every such $`B`
and $`J`, the norm of the image of $`u \in A \otimes_{\min} B` in $`A \otimes_{\min} (B/J)` is the
distance from $`u` to the image of $`A \otimes_{\min} J`: the canonical map from the quotient of
$`A \otimes_{\min} B` by $`A \otimes_{\min} J` to $`A \otimes_{\min} (B/J)` is isometric (Blackadar
IV.3.4.1–IV.3.4.2). One inequality holds for every $`A`
({forward}`TauCeti.MinTensorProduct.norm_map_mkStarAlgHom_le_infDist`), since the image of
$`A \otimes_{\min} J` lies in the kernel of $`A \otimes_{\min} B \to A \otimes_{\min} (B/J)`.

The proof uses that a star homomorphism $`\varphi` between C\*-algebras satisfies
$`\|\varphi(a)\| = \operatorname{infDist}(a, \ker \varphi)`
({name}`NonUnitalStarAlgHom.norm_apply_eq_infDist_ker`, in
{module}`TauCeti.Analysis.CStarAlgebra.Quotient`).

## Main statements

* {forward}`TauCeti.MinTensorProduct.norm_map_mkStarAlgHom_le_infDist`: the norm of the image in
  $`A \otimes_{\min} (B/J)` is at most the distance to the image of $`A \otimes_{\min} J`, for
  every $`A`.
* {forward}`TauCeti.CStarAlgebra.isExact_iff_norm_map_mkStarAlgHom_eq_infDist`: $`A` is exact iff
  equality holds for every $`B` and $`J`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  IV.3.4.1–IV.3.4.2.
-/

public section

open TensorProduct
open scoped CStarAlgebra

universe u w

namespace TauCeti

namespace MinTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  (J : TwoSidedIdeal B) [IsClosed (J : Set B)]

open TwoSidedIdeal.Quotient (mkStarAlgHom)

/-- For every {lean}`A`, the norm of the image of $`u \in A \otimes\min B` in $`A \otimes\min (B/J)`
is at most the distance from {lean}`u` to the image of $`A \otimes\min J`. Equality for all
{lean}`B` and {lean}`J` is exactness of {lean}`A`
({forward}`TauCeti.CStarAlgebra.isExact_iff_norm_map_mkStarAlgHom_eq_infDist`). -/
theorem norm_map_mkStarAlgHom_le_infDist (u : MinTensorProduct A B) :
    ‖map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom J) u‖ ≤
      Metric.infDist u (Set.range (map (NonUnitalStarAlgHom.id ℂ A) J.starAlgHom)) := by
  rw [NonUnitalStarAlgHom.norm_apply_eq_infDist_ker]
  refine Metric.infDist_le_infDist_of_subset ?_ ⟨0, 0, map_zero _⟩
  rintro _ ⟨v, rfl⟩
  simp [TwoSidedIdeal.mem_ker]

end MinTensorProduct

namespace CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- *The quotient-norm formulation of exactness*: {lean}`A` is exact iff for every $`B` and every
closed ideal $`J` of $`B`, the norm of the image of $`u \in A \otimes\min B` in
$`A \otimes\min (B/J)` is the distance from $`u` to the image of $`A \otimes\min J`. -/
theorem isExact_iff_norm_map_mkStarAlgHom_eq_infDist : IsExact.{w} A ↔
    ∀ (B : Type w) [NonUnitalCStarAlgebra B] (J : TwoSidedIdeal B) [IsClosed (J : Set B)]
      (u : MinTensorProduct A B), ‖map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom J) u‖ =
        Metric.infDist u (Set.range (map (NonUnitalStarAlgHom.id ℂ A) J.starAlgHom)) := by
  refine ⟨fun h B _ J _ u ↦ ?_, fun h ↦ isExact_iff.2 fun B _ J _ u hu ↦ ?_⟩
  · rw [NonUnitalStarAlgHom.norm_apply_eq_infDist_ker]
    congr 1
    ext v
    exact (TwoSidedIdeal.mem_ker _).trans (h.exact_map B J v)
  · have hdist := h B J u
    rw [hu, norm_zero] at hdist
    rw [← (map (NonUnitalStarAlgHom.id ℂ A) J.starAlgHom).isClosed_setRange.closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero (Set.range_nonempty _)).2 hdist.symm

/-- For exact {lean}`A`, the norm of the image of $`u \in A \otimes\min B` in $`A \otimes\min (B/J)`
is the distance from {lean}`u` to the image of $`A \otimes\min J`. -/
theorem IsExact.norm_map_mkStarAlgHom_eq_infDist [IsExact.{w} A] {B : Type w}
    [NonUnitalCStarAlgebra B] (J : TwoSidedIdeal B) [IsClosed (J : Set B)]
    (u : MinTensorProduct A B) :
    ‖map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom J) u‖ =
      Metric.infDist u (Set.range (map (NonUnitalStarAlgHom.id ℂ A) J.starAlgHom)) :=
  isExact_iff_norm_map_mkStarAlgHom_eq_infDist.1 ‹_› B J u

end CStarAlgebra

end TauCeti
