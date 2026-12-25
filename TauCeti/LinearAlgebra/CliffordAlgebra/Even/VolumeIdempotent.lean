/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Center
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import scripts.DocRoles

set_option doc.verso true

/-!
# Volume idempotents in even Clifford algebras

Assume $`2` is invertible and let $`\omega` be the Clifford product of an even-length, pairwise
orthogonal list. If the list spans, $`\tfrac{1}{2}(1 + \omega)` is central in the even Clifford
algebra ({forward}`CliffordAlgebra.halfOneAdd_evenVectorProduct_mem_center_even`). If the signed
product of the quadratic values is $`1`, then $`\tfrac{1}{2}(1 + \omega)` is idempotent
({forward}`CliffordAlgebra.isIdempotentElem_halfOneAdd_evenVectorProduct`), even without spanning.

When $`\omega` is central and $`\omega^2 = 1`, the complementary central idempotents
$`\tfrac{1}{2}(1 \pm \omega)` give a product decomposition of the even Clifford algebra.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]
variable {Q : QuadraticForm R M} {l : List M}

/-- The half-sum of $`1` and the even Clifford product of a pairwise orthogonal spanning list
is central in the even Clifford algebra. -/
theorem halfOneAdd_evenVectorProduct_mem_center_even (hl : Even l.length)
    (horth : l.Pairwise Q.IsOrtho) (hspan : Submodule.span R {v | v ∈ l} = ⊤) :
    TauCeti.halfOneAdd R (evenVectorProduct Q l hl) ∈ Subalgebra.center R (even Q) := by
  rw [TauCeti.halfOneAdd_def]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
    (evenVectorProduct_mem_center_even horth hl hspan)) _

/-- The half-sum of $`1` and the even Clifford product of a pairwise orthogonal list is
idempotent if the signed product of its quadratic values is $`1`. -/
theorem isIdempotentElem_halfOneAdd_evenVectorProduct (hl : Even l.length)
    (horth : l.Pairwise Q.IsOrtho) (hval : (-1 : R) ^ l.length.choose 2 * (l.map Q).prod = 1) :
    IsIdempotentElem (TauCeti.halfOneAdd R (evenVectorProduct Q l hl)) := by
  apply TauCeti.isIdempotentElem_halfOneAdd
  apply Subtype.ext
  simpa only [Subalgebra.coe_mul, coe_evenVectorProduct, Subalgebra.coe_one,
    hval, map_one] using prod_map_ι_sq_scalar horth

end CliffordAlgebra
