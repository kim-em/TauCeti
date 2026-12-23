/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Prod
public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Product.Map
public import TauCeti.Analysis.CStarAlgebra.TensorProduct.Prod

set_option doc.verso true

/-!
# The maximal C\*-tensor product distributes over direct sums

For C\*-algebras $`A`, $`A'` and $`B`, the star homomorphism
$`(\operatorname{fst} \otimes \operatorname{id}, \operatorname{snd} \otimes \operatorname{id})` is a
star isomorphism {forward}`TauCeti.MaxTensorProduct.prodLeft`, namely
$`(A \times A') \otimes_{\max} B \simeq (A \otimes_{\max} B) \times (A' \otimes_{\max} B)`.
It is the instance of {name}`TauCeti.CStarTensorProduct.prodLeft` for the norm formula
$`\|x\|_{\max} = \max(\|x_1\|_{\max}, \|x_2\|_{\max})` ({name}`TauCeti.maxTensorNorm_prod`).

## Main declarations

* {forward}`TauCeti.MaxTensorProduct.prodLeft`: the star algebra isomorphism over $`\mathbb{C}`
  $`(A \times A') \otimes_{\max} B \simeq_{\star\mathrm{a}[\mathbb{C}]} (A \otimes_{\max} B) \times (A' \otimes_{\max} B)`,
  with inverse {forward}`TauCeti.MaxTensorProduct.prodLeft_symm_apply`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.5–II.9.2.6 (functoriality of C\*-tensor products).
-/

public section

noncomputable section

open TensorProduct Algebra.TensorProduct
open scoped CStarAlgebra

universe u v

namespace TauCeti

namespace MaxTensorProduct

open CStarTensorProduct

variable {A A' : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B]

variable (A A' B) in
/-- The star homomorphism
$`(A \times A') \otimes\max B \to (A \otimes\max B) \times (A' \otimes\max B)` with components
$`\operatorname{fst} \otimes \operatorname{id}` and $`\operatorname{snd} \otimes \operatorname{id}`.
-/
def prodLeftHom :
    MaxTensorProduct (A × A') B →⋆ₙₐ[ℂ] MaxTensorProduct A B × MaxTensorProduct A' B :=
  (map (NonUnitalStarAlgHom.fst ℂ A A') (NonUnitalStarAlgHom.id ℂ B)).prod
    (map (NonUnitalStarAlgHom.snd ℂ A A') (NonUnitalStarAlgHom.id ℂ B))

/-- The components of {name}`TauCeti.MaxTensorProduct.prodLeftHom` are
$`\operatorname{fst} \otimes \operatorname{id}` and $`\operatorname{snd} \otimes \operatorname{id}`.
-/
@[simp]
theorem prodLeftHom_apply (u : MaxTensorProduct (A × A') B) :
    prodLeftHom A A' B u =
      (map (NonUnitalStarAlgHom.fst ℂ A A') (NonUnitalStarAlgHom.id ℂ B) u,
        map (NonUnitalStarAlgHom.snd ℂ A A') (NonUnitalStarAlgHom.id ℂ B) u) :=
  (rfl)

theorem prodLeftHom_of_tmul (a : A × A') (b : B) :
    prodLeftHom A A' B (of (maxCStarTensorNorm (A × A') B) (a ⊗ₜ b)) =
      (of (maxCStarTensorNorm A B) (a.1 ⊗ₜ b), of (maxCStarTensorNorm A' B) (a.2 ⊗ₜ b)) := by
  simp

variable (A A' B) in
/-- *Distributivity of the maximal tensor product over direct sums*: the star isomorphism
$`(A \times A') \otimes\max B \simeq (A \otimes\max B) \times (A' \otimes\max B)` sending
$`(a, a') \otimes b` to $`(a \otimes b, a' \otimes b)`, the instance of
{name}`TauCeti.CStarTensorProduct.prodLeft` for the norm formula {name}`TauCeti.maxTensorNorm_prod`.
-/
def prodLeft : MaxTensorProduct (A × A') B ≃⋆ₐ[ℂ] MaxTensorProduct A B × MaxTensorProduct A' B :=
  CStarTensorProduct.prodLeft fun x ↦ by simpa using maxTensorNorm_prod x

@[simp]
theorem prodLeft_apply (u : MaxTensorProduct (A × A') B) :
    prodLeft A A' B u = prodLeftHom A A' B u :=
  congrFun (prodLeft_eq_of_of (F := prodLeftHom A A' B) _ (map_continuous _) fun x ↦ by
    simp [map_of]) u

/-- {name}`TauCeti.MaxTensorProduct.prodLeftHom` is bijective. -/
theorem prodLeftHom_bijective : Function.Bijective (prodLeftHom A A' B) :=
  (funext prodLeft_apply : ⇑(prodLeft A A' B) = prodLeftHom A A' B) ▸ (prodLeft A A' B).bijective

/-- {name}`TauCeti.MaxTensorProduct.prodLeftHom` is isometric. -/
theorem norm_prodLeftHom (u : MaxTensorProduct (A × A') B) : ‖prodLeftHom A A' B u‖ = ‖u‖ :=
  NonUnitalStarAlgHom.norm_map _ prodLeftHom_bijective.injective u

/-- The isomorphism sends $`(a, a') \otimes b` to $`(a \otimes b, a' \otimes b)`. -/
theorem prodLeft_of_tmul (a : A × A') (b : B) :
    prodLeft A A' B (of (maxCStarTensorNorm (A × A') B) (a ⊗ₜ b)) =
      (of (maxCStarTensorNorm A B) (a.1 ⊗ₜ b), of (maxCStarTensorNorm A' B) (a.2 ⊗ₜ b)) := by
  rw [prodLeft_apply, prodLeftHom_of_tmul]

/-- On the algebraic tensor products, the inverse isomorphism sends $`(y, z)` to
$`(\operatorname{inl} \otimes \operatorname{id})(y) + (\operatorname{inr} \otimes \operatorname{id})(z)`.
-/
theorem prodLeft_symm_of (y : A ⊗[ℂ] B) (z : A' ⊗[ℂ] B) :
    (prodLeft A A' B).symm (of (maxCStarTensorNorm A B) y, of (maxCStarTensorNorm A' B) z) =
      of (maxCStarTensorNorm (A × A') B)
        (mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl ℂ A A') (NonUnitalStarAlgHom.id ℂ B) y +
          mapNonUnitalStarAlgHom (NonUnitalStarAlgHom.inr ℂ A A') (NonUnitalStarAlgHom.id ℂ B)
            z) :=
  CStarTensorProduct.prodLeft_symm_of _ y z

/-- The inverse isomorphism sends $`(y, z)` to
$`(\operatorname{inl} \otimes \operatorname{id})(y) + (\operatorname{inr} \otimes \operatorname{id})(z)`.
-/
@[simp]
theorem prodLeft_symm_apply (y : MaxTensorProduct A B) (z : MaxTensorProduct A' B) :
    (prodLeft A A' B).symm (y, z) =
      map (NonUnitalStarAlgHom.inl ℂ A A') (NonUnitalStarAlgHom.id ℂ B) y +
        map (NonUnitalStarAlgHom.inr ℂ A A') (NonUnitalStarAlgHom.id ℂ B) z :=
  prodLeft_symm_eq (A := A) (A' := A') (B := B) _ (map_continuous _) (map_continuous _)
    (map_of _ _) (map_of _ _) y z

/-- The inverse isomorphism sends $`(a \otimes b, a' \otimes b')` to
$`(a, 0) \otimes b + (0, a') \otimes b'`. -/
theorem prodLeft_symm_of_tmul (a : A) (b : B) (a' : A') (b' : B) :
    (prodLeft A A' B).symm
        (of (maxCStarTensorNorm A B) (a ⊗ₜ b), of (maxCStarTensorNorm A' B) (a' ⊗ₜ b')) =
      of (maxCStarTensorNorm (A × A') B) ((a, 0) ⊗ₜ b + (0, a') ⊗ₜ b') := by
  simp [map_of]

end MaxTensorProduct

end TauCeti
