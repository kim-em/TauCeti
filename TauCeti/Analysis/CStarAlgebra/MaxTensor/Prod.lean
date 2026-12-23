/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Map
import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

set_option doc.verso true

/-!
# The maximal C\*-norm distributes over direct sums

For C\*-algebras $`A`, $`A'` and $`B`, an element $`x` of $`(A \times A') \otimes_{\mathbb{C}} B`
has the components $`x_1 = (\mathrm{fst} \otimes \mathrm{id})(x) \in A \otimes_{\mathbb{C}} B` and
$`x_2 = (\mathrm{snd} \otimes \mathrm{id})(x) \in A' \otimes_{\mathbb{C}} B`, and its maximal norm
is $`\|x\|_{\max} = \max(\|x_1\|_{\max}, \|x_2\|_{\max})` ({forward}`TauCeti.maxTensorNorm_prod`).

The inequality $`\ge` is functoriality ({name}`TauCeti.maxTensorNorm_mapNonUnitalStarAlgHom_le`).
For $`\le`, $`x = (\mathrm{inl} \otimes \mathrm{id})(x_1) + (\mathrm{inr} \otimes \mathrm{id})(x_2)`
in $`(A \times A') \otimes_{\mathbb{C}} B`, and the two summands are star-orthogonal there, since
$`(a, 0)(0, a') = 0`
({name}`Algebra.TensorProduct.isStarOrtho_mapNonUnitalStarAlgHom_inl_inr`). The integrated form
of a commuting pair of $`A \times A'` and $`B` keeps them star-orthogonal, so the norm of its value
at $`x` is the maximum of the norms of the two summands, which are the values of the pulled-back
commuting pairs of $`A` and $`B` and of $`A'` and $`B` at $`x_1` and $`x_2`.

## Main declarations

* {forward}`TauCeti.maxTensorNorm_prod`: $`\|x\|_{\max} = \max(\|x_1\|_{\max}, \|x_2\|_{\max})`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.5–II.9.2.6 (functoriality of C\*-tensor products).
-/

public section

noncomputable section

open TensorProduct Algebra.TensorProduct

universe u v

namespace TauCeti

variable {A A' : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B]

/-- *Distributivity of the maximal norm over direct sums*: for
$`x \in (A \times A') \otimes_{\mathbb{C}} B`,
$`\|x\|_{\max} = \max\left(\|(\operatorname{fst} \otimes \operatorname{id})(x)\|_{\max}, \|(\operatorname{snd} \otimes \operatorname{id})(x)\|_{\max}\right)`.
-/
theorem maxTensorNorm_prod (x : (A × A') ⊗[ℂ] B) :
    maxTensorNorm (A × A') B x =
      max (maxTensorNorm A B
          (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.fst ℂ A A') (NonUnitalStarAlgHom.id ℂ B) x))
        (maxTensorNorm A' B
          (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.snd ℂ A A') (NonUnitalStarAlgHom.id ℂ B)
            x)) := by
  refine le_antisymm (maxTensorNorm_le_of_forall fun p ↦ ?_)
    (max_le (maxTensorNorm_mapNonUnitalStarAlgHom_le _ _ x)
      (maxTensorNorm_mapNonUnitalStarAlgHom_le _ _ x))
  conv_lhs => rw [← mapNonUnitalStarAlgHom_inl_fst_add_inr_snd x, map_add]
  rw [((isStarOrtho_mapNonUnitalStarAlgHom_inl_inr _ _).map p.tensorHom).norm_add,
    ← p.tensorHom_comp (NonUnitalStarAlgHom.inl ℂ A A') (NonUnitalStarAlgHom.id ℂ B),
    ← p.tensorHom_comp (NonUnitalStarAlgHom.inr ℂ A A') (NonUnitalStarAlgHom.id ℂ B)]
  exact max_le_max (norm_tensorHom_le_maxTensorNorm _ _) (norm_tensorHom_le_maxTensorNorm _ _)

end TauCeti
