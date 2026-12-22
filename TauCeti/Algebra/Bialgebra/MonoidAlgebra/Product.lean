/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The monoid algebra of a product is the tensor product of monoid algebras

For two monoids $`G` and $`H`, the canonical map
$`\operatorname{single}((g, h), 1) \mapsto \operatorname{single}(g, 1) \otimes \operatorname{single}(h, 1)`
is an isomorphism of $`R`-bialgebras $`R[G \times H] \simeq_{\mathrm{ac}[R]} R[G] \otimes_R R[H]`.

The underlying linear equivalence is Mathlib's {name}`MonoidAlgebra.tensorEquiv` (inverted); this
file shows that it is multiplicative and compatible with the counits and comultiplications.

This is generic monoid-algebra API used by the diagonalizable-group product calculation.

## Main definitions

* {forward}`TauCeti.MonoidAlgebra.prodTensorBialgEquiv`: the bialgebra isomorphism
  $`R[G \times H] \simeq_{\mathrm{ac}[R]} R[G] \otimes_R R[H]`.

## References

The linear equivalence {name}`MonoidAlgebra.tensorEquiv` is from Mathlib's
{module}`Mathlib.RingTheory.TensorProduct.MonoidAlgebra`; the tensor-product bialgebra structure is
from {module}`Mathlib.RingTheory.Bialgebra.TensorProduct`, and the monoid-algebra bialgebra
structure from {module}`Mathlib.RingTheory.Bialgebra.MonoidAlgebra`.
-/

public section

open TensorProduct MonoidAlgebra

namespace TauCeti

universe u v w

namespace MonoidAlgebra

variable (R : Type u) [CommSemiring R]
variable {G : Type v} {H : Type w} [Monoid G] [Monoid H]

/-- *The monoid algebra of a product is the tensor product of monoid algebras*, as a bialgebra
isomorphism. Its underlying linear equivalence is {lean}`(MonoidAlgebra.tensorEquiv R).symm`. -/
noncomputable def prodTensorBialgEquiv :
    MonoidAlgebra R (G × H) ≃ₐc[R] MonoidAlgebra R G ⊗[R] MonoidAlgebra R H :=
  .ofAlgEquiv
    (.ofLinearEquiv (tensorEquiv R).symm
      ((LinearMap.map_mul_iff _).2 <| by ext; simp [tensorEquiv_symm_single_eq_single_one_tmul]))
    (by ext; simp [tensorEquiv_symm_single_eq_single_one_tmul])
    (by ext; simp [tensorEquiv_symm_single_eq_single_one_tmul])

/-- The forward product bialgebra equivalence sends $`\operatorname{single}((g, h), r)` to
$`\operatorname{single}(g, 1) \otimes \operatorname{single}(h, r)`. -/
@[simp]
theorem prodTensorBialgEquiv_single (p : G × H) (r : R) :
    prodTensorBialgEquiv R (single p r) = single p.1 1 ⊗ₜ[R] single p.2 r :=
  tensorEquiv_symm_single_eq_single_one_tmul p r

/-- The inverse product bialgebra equivalence sends {lean}`single g r ⊗ₜ[R] single h s` to
{lean}`single (g, h) (r * s)`. -/
@[simp]
theorem prodTensorBialgEquiv_symm_single_tmul_single (g : G) (h : H) (r s : R) :
    (prodTensorBialgEquiv R).symm (single g r ⊗ₜ[R] single h s) = single (g, h) (r * s) :=
  tensorEquiv_single_tmul_single g r h s

end MonoidAlgebra

end TauCeti
