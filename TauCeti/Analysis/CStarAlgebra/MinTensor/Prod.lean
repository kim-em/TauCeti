/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Analysis.CStarAlgebra.TensorProduct.Prod
import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import TauCeti.Analysis.CStarAlgebra.SpatialNorm.Map

set_option doc.verso true

/-!
# The minimal C\*-tensor product distributes over direct sums

For C\*-algebras $`A`, $`A'` and $`B`, an element $`x` of $`(A \times A') \otimes_{\mathbb{C}} B`
has the components $`x_1 = (\mathrm{fst} \otimes \mathrm{id})(x) \in A \otimes_{\mathbb{C}} B` and
$`x_2 = (\mathrm{snd} \otimes \mathrm{id})(x) \in A' \otimes_{\mathbb{C}} B`, and its minimal norm
is $`\|x\|_{\min} = \max(\|x_1\|_{\min}, \|x_2\|_{\min})` ({forward}`TauCeti.minTensorNorm_prod`).
Consequently the star homomorphism
$`(\mathrm{fst} \otimes \mathrm{id}, \mathrm{snd} \otimes \mathrm{id})` is a star isomorphism
{forward}`TauCeti.MinTensorProduct.prodLeft`$`\colon (A \times A') \otimes_{\min} B \simeq
(A \otimes_{\min} B) \times (A' \otimes_{\min} B)`.

The inequality $`\ge` is functoriality ({name}`TauCeti.minTensorNorm_mapNonUnitalStarAlgHom_le`).
For $`\le`, $`x = (\mathrm{inl} \otimes \mathrm{id})(x_1) + (\mathrm{inr} \otimes \mathrm{id})(x_2)`
in $`(A \times A') \otimes_{\mathbb{C}} B`, and the two summands are star-orthogonal there
({name}`Algebra.TensorProduct.isStarOrtho_mapNonUnitalStarAlgHom_inl_inr`). A spatial tensor
homomorphism $`\sigma \otimes \tau` keeps them star-orthogonal, so the norm of its value at $`x`
is the maximum of the norms of the two summands, which are the values of
$`(\sigma \circ \mathrm{inl}) \otimes \tau` at $`x_1` and of
$`(\sigma \circ \mathrm{inr}) \otimes \tau` at $`x_2`. The isomorphism is the instance of
{name}`TauCeti.CStarTensorProduct.prodLeft` for this norm formula.

## Main declarations

* {forward}`TauCeti.minTensorNorm_prod`: $`\|x\|_{\min} = \max(\|x_1\|_{\min}, \|x_2\|_{\min})`.
* {forward}`TauCeti.MinTensorProduct.prodLeft`: the star algebra isomorphism
  $`(A \times A') \otimes_{\min} B \simeq_{\star\mathrm{a}[\mathbb{C}]}
  (A \otimes_{\min} B) \times (A' \otimes_{\min} B)`, with inverse
  {forward}`TauCeti.MinTensorProduct.prodLeft_symm_apply`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.5–II.9.2.6 (functoriality of C\*-tensor products).
-/

public section

noncomputable section

open TensorProduct Algebra.TensorProduct
open scoped CStarAlgebra

namespace TauCeti

variable {A A' B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B]

/-- *Distributivity of the minimal norm over direct sums*: for
$`x \in (A \times A') \otimes_{\mathbb{C}} B`,
$`\|x\|_{\min} = \max(\|(\operatorname{fst} \otimes \operatorname{id})(x)\|_{\min}, \|(\operatorname{snd} \otimes \operatorname{id})(x)\|_{\min})`.
-/
theorem minTensorNorm_prod (x : (A × A') ⊗[ℂ] B) :
    minTensorNorm (A × A') B x =
      max (minTensorNorm A B
          (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.fst ℂ A A') (NonUnitalStarAlgHom.id ℂ B) x))
        (minTensorNorm A' B
          (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.snd ℂ A A') (NonUnitalStarAlgHom.id ℂ B)
            x)) := by
  refine le_antisymm (minTensorNorm_le_of_forall fun p ↦ ?_)
    (max_le (minTensorNorm_mapNonUnitalStarAlgHom_le _ _ x)
      (minTensorNorm_mapNonUnitalStarAlgHom_le _ _ x))
  conv_lhs => rw [← mapNonUnitalStarAlgHom_inl_fst_add_inr_snd x, map_add]
  rw [((isStarOrtho_mapNonUnitalStarAlgHom_inl_inr _ _).map
      (p.left.spatialTensorHom p.right)).norm_add,
    NonUnitalStarAlgHom.spatialTensorHom_mapNonUnitalStarAlgHom p.left p.right
      (NonUnitalStarAlgHom.inl ℂ A A'),
    NonUnitalStarAlgHom.spatialTensorHom_mapNonUnitalStarAlgHom p.left p.right
      (NonUnitalStarAlgHom.inr ℂ A A')]
  exact max_le_max (norm_spatialTensorHom_le_minTensorNorm _ _ _)
    (norm_spatialTensorHom_le_minTensorNorm _ _ _)

namespace MinTensorProduct

open CStarTensorProduct

variable (A A' B) in
/-- The star homomorphism
$`(A \times A') \otimes\min B \to (A \otimes\min B) \times (A' \otimes\min B)` with components
$`\operatorname{fst} \otimes \operatorname{id}` and $`\operatorname{snd} \otimes \operatorname{id}`.
-/
def prodLeftHom :
    MinTensorProduct (A × A') B →⋆ₙₐ[ℂ] MinTensorProduct A B × MinTensorProduct A' B :=
  (map (NonUnitalStarAlgHom.fst ℂ A A') (NonUnitalStarAlgHom.id ℂ B)).prod
    (map (NonUnitalStarAlgHom.snd ℂ A A') (NonUnitalStarAlgHom.id ℂ B))

/-- The components of {name}`TauCeti.MinTensorProduct.prodLeftHom` are
$`\operatorname{fst} \otimes \operatorname{id}` and $`\operatorname{snd} \otimes \operatorname{id}`.
-/
@[simp]
theorem prodLeftHom_apply (u : MinTensorProduct (A × A') B) :
    prodLeftHom A A' B u =
      (map (NonUnitalStarAlgHom.fst ℂ A A') (NonUnitalStarAlgHom.id ℂ B) u,
        map (NonUnitalStarAlgHom.snd ℂ A A') (NonUnitalStarAlgHom.id ℂ B) u) :=
  (rfl)

theorem prodLeftHom_of_tmul (a : A × A') (b : B) :
    prodLeftHom A A' B (of (minCStarTensorNorm (A × A') B) (a ⊗ₜ b)) =
      (of (minCStarTensorNorm A B) (a.1 ⊗ₜ b), of (minCStarTensorNorm A' B) (a.2 ⊗ₜ b)) := by
  simp

variable (A A' B) in
/-- *Distributivity of the minimal tensor product over direct sums*: the star isomorphism
$`(A \times A') \otimes\min B \simeq (A \otimes\min B) \times (A' \otimes\min B)` sending
$`(a, a') \otimes b` to $`(a \otimes b, a' \otimes b)`, the instance of
{name}`TauCeti.CStarTensorProduct.prodLeft` for the norm formula {name}`TauCeti.minTensorNorm_prod`.
-/
def prodLeft : MinTensorProduct (A × A') B ≃⋆ₐ[ℂ] MinTensorProduct A B × MinTensorProduct A' B :=
  CStarTensorProduct.prodLeft fun x ↦ by simpa using minTensorNorm_prod x

@[simp]
theorem prodLeft_apply (u : MinTensorProduct (A × A') B) :
    prodLeft A A' B u = prodLeftHom A A' B u :=
  congrFun (prodLeft_eq_of_of (F := prodLeftHom A A' B) _ (map_continuous _) fun x ↦ by
    simp [map_of]) u

/-- {name}`TauCeti.MinTensorProduct.prodLeftHom` is bijective. -/
theorem prodLeftHom_bijective : Function.Bijective (prodLeftHom A A' B) :=
  (funext prodLeft_apply : ⇑(prodLeft A A' B) = prodLeftHom A A' B) ▸ (prodLeft A A' B).bijective

/-- {name}`TauCeti.MinTensorProduct.prodLeftHom` is isometric. -/
theorem norm_prodLeftHom (u : MinTensorProduct (A × A') B) : ‖prodLeftHom A A' B u‖ = ‖u‖ :=
  NonUnitalStarAlgHom.norm_map _ prodLeftHom_bijective.injective u

/-- The isomorphism sends $`(a, a') \otimes b` to $`(a \otimes b, a' \otimes b)`. -/
theorem prodLeft_of_tmul (a : A × A') (b : B) :
    prodLeft A A' B (of (minCStarTensorNorm (A × A') B) (a ⊗ₜ b)) =
      (of (minCStarTensorNorm A B) (a.1 ⊗ₜ b), of (minCStarTensorNorm A' B) (a.2 ⊗ₜ b)) := by
  rw [prodLeft_apply, prodLeftHom_of_tmul]

/-- On the algebraic tensor products, the inverse isomorphism sends $`(y, z)` to
$`(\operatorname{inl} \otimes \operatorname{id})(y) + (\operatorname{inr} \otimes \operatorname{id})(z)`.
-/
theorem prodLeft_symm_of (y : A ⊗[ℂ] B) (z : A' ⊗[ℂ] B) :
    (prodLeft A A' B).symm (of (minCStarTensorNorm A B) y, of (minCStarTensorNorm A' B) z) =
      of (minCStarTensorNorm (A × A') B)
        (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl ℂ A A') (NonUnitalStarAlgHom.id ℂ B) y +
          mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr ℂ A A') (NonUnitalStarAlgHom.id ℂ B)
            z) :=
  CStarTensorProduct.prodLeft_symm_of _ y z

/-- The inverse isomorphism sends $`(y, z)` to
$`(\operatorname{inl} \otimes \operatorname{id})(y) + (\operatorname{inr} \otimes \operatorname{id})(z)`.
-/
@[simp]
theorem prodLeft_symm_apply (y : MinTensorProduct A B) (z : MinTensorProduct A' B) :
    (prodLeft A A' B).symm (y, z) =
      map (NonUnitalStarAlgHom.inl ℂ A A') (NonUnitalStarAlgHom.id ℂ B) y +
        map (NonUnitalStarAlgHom.inr ℂ A A') (NonUnitalStarAlgHom.id ℂ B) z :=
  prodLeft_symm_eq (A := A) (A' := A') (B := B) _ (map_continuous _) (map_continuous _)
    (map_of _ _) (map_of _ _) y z

/-- The inverse isomorphism sends $`(a \otimes b, a' \otimes b')` to
$`(a, 0) \otimes b + (0, a') \otimes b'`. -/
theorem prodLeft_symm_of_tmul (a : A) (b : B) (a' : A') (b' : B) :
    (prodLeft A A' B).symm
        (of (minCStarTensorNorm A B) (a ⊗ₜ b), of (minCStarTensorNorm A' B) (a' ⊗ₜ b')) =
      of (minCStarTensorNorm (A × A') B) ((a, 0) ⊗ₜ b + (0, a') ⊗ₜ b') := by
  simp

end MinTensorProduct

end TauCeti
