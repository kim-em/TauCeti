/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of hermitian vector bundles commutes with orthogonal sums

Let $`L/K` be an extension of fields and $`E`, $`F` hermitian vector bundles over
$`\operatorname{Spec} \mathcal{O} K`. Base change to $`\mathcal{O} L` commutes with the orthogonal
sum: Mathlib's {name}`TensorProduct.prodRight`,
$`\mathcal{O} L \otimes_{\mathcal{O} K} (E \times F) \cong (\mathcal{O} L \otimes_{\mathcal{O} K} E) \times (\mathcal{O} L \otimes_{\mathcal{O} K} F)`,
$`a \otimes (x, y) \mapsto (a \otimes x, a \otimes y)`, is an isometry from
$`(E \oplus F)_{\mathcal{O} L}` to $`E_{\mathcal{O} L} \oplus F_{\mathcal{O} L}`
({forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeProd`,
{forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeProd`): at a complex embedding $`\tau` of
$`L` both forms are the orthogonal sum of $`h_{\tau|K}` and $`h'_{\tau|K}` (Bost, Appendice
A.2–A.3).

## Main declarations

* {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeProd`: the isometry
  $`(E \oplus F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \oplus F_{\mathcal{O} L}` of hermitian
  metrics, with its value {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeProd_tmul` (resp.
  {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeProd_tmul`) and that of its inverse
  {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeProd_symm_tmul` (resp.
  {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeProd_symm_tmul`).
* {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeProd`: the same for hermitian vector
  bundles, with the values {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeProd_tmul`
  (resp. {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeProd_tmul`) and
  {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeProd_symm_tmul` (resp.
  {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeProd_symm_tmul`).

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

/-- *Base change commutes with orthogonal sums*: the isometry
$`(E \oplus F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \oplus F_{\mathcal{O} L}`,
$`a \otimes (x, y) \mapsto (a \otimes x, a \otimes y)`. -/
def isometryEquivBaseChangeProd :
    IsometryEquiv ((h.prod h').baseChange (L := L)) (h.baseChange.prod h'.baseChange) where
  toLinearEquiv := TensorProduct.prodRight (𝓞 K) (𝓞 L) (𝓞 L) E F
  form_tmul τ z w := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, h₁, h₂]
    | tmul a m =>
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
      | tmul b m' =>
        obtain ⟨x, y⟩ := m
        obtain ⟨x', y'⟩ := m'
        simp only [TensorProduct.prodRight_tmul, prod_form_tmul, baseChange_form_tmul_tmul]
        ring

@[simp]
theorem isometryEquivBaseChangeProd_tmul (a : 𝓞 L) (m : E × F) :
    h.isometryEquivBaseChangeProd h' (a ⊗ₜ m) = (a ⊗ₜ m.1, a ⊗ₜ m.2) :=
  TensorProduct.prodRight_tmul _ _ _ _ _ _ _

/-- The inverse isometry sends $`(a \otimes x, a \otimes y)` to $`a \otimes (x, y)`. -/
@[simp]
theorem isometryEquivBaseChangeProd_symm_tmul (a : 𝓞 L) (x : E) (y : F) :
    (h.isometryEquivBaseChangeProd h').symm (a ⊗ₜ x, a ⊗ₜ y) = a ⊗ₜ (x, y) :=
  (IsometryEquiv.symm_apply_eq _).2 (h.isometryEquivBaseChangeProd_tmul h' a (x, y)).symm

end HermitianMetric

namespace HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [Field L] [Algebra K L]

/-- *Base change commutes with orthogonal sums* of hermitian vector bundles:
$`(E \oplus F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \oplus F_{\mathcal{O} L}` isometrically. -/
def isometryEquivBaseChangeProd (E F : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv ((E.prod F).baseChange (L := L)).metric
      ((E.baseChange (L := L)).prod (F.baseChange (L := L))).metric :=
  E.metric.isometryEquivBaseChangeProd F.metric

/-- The isometry $`(E \oplus F)_{\mathcal{O} L} \cong E_{\mathcal{O} L} \oplus F_{\mathcal{O} L}`
sends $`a \otimes (x, y)` to $`(a \otimes x, a \otimes y)`. -/
@[simp]
theorem isometryEquivBaseChangeProd_tmul (E F : HermitianBundle.{u, v} K) (a : 𝓞 L) (m : E × F) :
    E.isometryEquivBaseChangeProd F (a ⊗ₜ m) = (a ⊗ₜ m.1, a ⊗ₜ m.2) :=
  E.metric.isometryEquivBaseChangeProd_tmul F.metric a m

/-- The inverse isometry
$`E_{\mathcal{O} L} \oplus F_{\mathcal{O} L} \cong (E \oplus F)_{\mathcal{O} L}` sends
$`(a \otimes x, a \otimes y)` to $`a \otimes (x, y)`. -/
@[simp]
theorem isometryEquivBaseChangeProd_symm_tmul (E F : HermitianBundle.{u, v} K) (a : 𝓞 L) (x : E)
    (y : F) : (E.isometryEquivBaseChangeProd F).symm (a ⊗ₜ x, a ⊗ₜ y) = a ⊗ₜ (x, y) :=
  E.metric.isometryEquivBaseChangeProd_symm_tmul F.metric a x y

end HermitianBundle

end TauCeti
