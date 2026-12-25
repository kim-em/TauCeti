/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of hermitian vector bundles commutes with tensor products

Let $`L/K` be an extension of fields and $`E`, $`F` hermitian vector bundles over
$`\operatorname{Spec} \mathcal{O} K`. Base change to $`\mathcal{O} L` commutes with the tensor
product: Mathlib's {name}`TensorProduct.AlgebraTensorModule.distribBaseChange`,
$`\mathcal{O} L \otimes_{\mathcal{O} K} (E \otimes_{\mathcal{O} K} F) \cong (\mathcal{O} L \otimes_{\mathcal{O} K} E) \otimes_{\mathcal{O} L} (\mathcal{O} L \otimes_{\mathcal{O} K} F)`,
$`a \otimes (x \otimes y) \mapsto (a \otimes x) \otimes (1 \otimes y)`, is an isometry from
$`(E \otimes F)_{\mathcal{O} L}` to $`E_{\mathcal{O} L} \otimes F_{\mathcal{O} L}`
({forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeTmul`,
{forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeTmul`): at a complex embedding $`\tau` of
$`L` both forms are $`h_{\tau|K} \otimes h'_{\tau|K}` (Bost, Appendice A.2–A.3).

## Main declarations

* {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeTmul`: the isometry
  $`(E \otimes F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \otimes F_{\mathcal{O} L}` of hermitian
  metrics, with its values {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeTmul_tmul` and
  {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeTmul_symm_tmul`.
* {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeTmul`: the same for hermitian vector
  bundles.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField

namespace HermitianMetric

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
variable (h : HermitianMetric K E) (h' : HermitianMetric K F)

/-- *Base change commutes with tensor products*: the isometry
$`(E \otimes F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \otimes F_{\mathcal{O} L}`,
$`a \otimes (x \otimes y) \mapsto (a \otimes x) \otimes (1 \otimes y)`. -/
def isometryEquivBaseChangeTmul :
    IsometryEquiv ((h.tmul h').baseChange (L := L)) (h.baseChange.tmul h'.baseChange) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.distribBaseChange (𝓞 K) (𝓞 L) E F
  form_tmul τ z w := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, h₁, h₂]
    | tmul a t =>
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul x y =>
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul b s =>
          induction s using TensorProduct.inductionOn with
          | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul x' y' =>
            simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
              tmul_form_tmul_tmul, baseChange_form_tmul_tmul, map_one, mul_one, one_mul]
            ring

@[simp]
theorem isometryEquivBaseChangeTmul_tmul (a : 𝓞 L) (x : E) (y : F) :
    h.isometryEquivBaseChangeTmul h' (a ⊗ₜ (x ⊗ₜ y)) = (a ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange_tmul _ _ _ _ _

@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeTmul :
    (h.isometryEquivBaseChangeTmul h' (L := L)).toLinearEquiv =
      TensorProduct.AlgebraTensorModule.distribBaseChange (𝓞 K) (𝓞 L) E F :=
  (rfl)

/-- The inverse isometry sends $`(a \otimes x) \otimes (b \otimes y)` to
$`(a b) \otimes (x \otimes y)`. -/
@[simp]
theorem isometryEquivBaseChangeTmul_symm_tmul (a b : 𝓞 L) (x : E) (y : F) :
    (h.isometryEquivBaseChangeTmul h').symm ((a ⊗ₜ x) ⊗ₜ (b ⊗ₜ y)) = (a * b) ⊗ₜ (x ⊗ₜ y) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, IsometryEquiv.toLinearEquiv_symm,
    toLinearEquiv_isometryEquivBaseChangeTmul]
  exact TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul _ _ _ _ _ _

end HermitianMetric

namespace HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [Field L] [Algebra K L]

/-- *Base change commutes with tensor products* of hermitian vector bundles:
$`(E \otimes F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \otimes F_{\mathcal{O} L}` isometrically. -/
def isometryEquivBaseChangeTmul (E F : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv ((E.tmul F).baseChange (L := L)).metric
      ((E.baseChange (L := L)).tmul (F.baseChange (L := L))).metric :=
  E.metric.isometryEquivBaseChangeTmul F.metric

@[simp]
theorem isometryEquivBaseChangeTmul_tmul (E F : HermitianBundle.{u, v} K) (a : 𝓞 L) (x : E)
    (y : F) :
    E.isometryEquivBaseChangeTmul F (a ⊗ₜ (x ⊗ₜ y)) = (a ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y) :=
  E.metric.isometryEquivBaseChangeTmul_tmul F.metric a x y

@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeTmul (E F : HermitianBundle.{u, v} K) :
    (E.isometryEquivBaseChangeTmul F (L := L)).toLinearEquiv =
      TensorProduct.AlgebraTensorModule.distribBaseChange (𝓞 K) (𝓞 L) E F :=
  (rfl)

/-- The inverse isometry sends $`(a \otimes x) \otimes (b \otimes y)` to
$`(a b) \otimes (x \otimes y)`. -/
@[simp]
theorem isometryEquivBaseChangeTmul_symm_tmul (E F : HermitianBundle.{u, v} K) (a b : 𝓞 L)
    (x : E) (y : F) :
    (E.isometryEquivBaseChangeTmul F).symm ((a ⊗ₜ x) ⊗ₜ (b ⊗ₜ y)) = (a * b) ⊗ₜ (x ⊗ₜ y) :=
  E.metric.isometryEquivBaseChangeTmul_symm_tmul F.metric a b x y

end HermitianBundle

end TauCeti
