/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
public import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.TensorProduct.FractionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# A constant field extension as a tensor product

Let $`F' = F \cdot k'` be the compositum of a field $`F` over $`k` with an algebraic extension $`k'`
of $`k`. Multiplication $`F \otimes_{k} k' \to F'` is onto, because the constants generate $`F'` as
an $`F`-algebra. When $`F \otimes_{k} k'` is a domain it is a field, $`k'` being algebraic, so
multiplication is an isomorphism $`F \otimes_{k} k' \simeq F'`. For a function field $`F` this is
the case when the curve with function field $`F` is geometrically integral over $`k`, and it holds
for inseparable $`k' / k` as well.

If moreover $`F` is the fraction field of a $`k`-algebra $`A`, for instance the coordinate ring of
an affine open of such a curve, then $`F'` is the fraction field of $`A \otimes_{k} k'`, the
coordinate ring of the base change of that affine open: $`F \otimes_{k} k'` is the localization of
$`A \otimes_{k} k'` at the nonzero elements of $`A`. This identifies the function field of the base
change of a geometrically integral curve with the constant field extension of its function field.

## Main results

* {forward}`TauCeti.productMap_surjective_of_constantCompositum_eq_top`: multiplication
  $`F \otimes_{k} k' \to F \cdot k'` is onto for algebraic $`k' / k`.
* {forward}`TauCeti.productMap_bijective_of_constantCompositum_eq_top`: multiplication
  $`F \otimes_{k} k' \to F \cdot k'` is bijective when $`F \otimes_{k} k'` is a domain and $`k' / k`
  is algebraic.
* {forward}`TauCeti.finrank_eq_finrank_of_constantCompositum_eq_top`: then
  $`[F \cdot k' : F] = [k' : k]`.
* {forward}`TauCeti.isFractionRing_tensorProduct_of_constantCompositum_eq_top`: then $`F \cdot k'`
  is the fraction field of $`A \otimes_{k} k'` for every $`A` with fraction field $`F`.
* {forward}`TauCeti.exists_ringEquiv_of_constantCompositum_eq_top`: then the constant field
  extension is unique up to isomorphism: $`k`-isomorphic constant fields
  $`k_1 \simeq_{k\text{-alg}} k_2` (a $`k`-algebra isomorphism) give isomorphic compositums
  $`F \cdot k_1 \simeq_{+*} F \cdot k_2` (a ring isomorphism) over $`F`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, second edition, Section III.6.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- Multiplication $`F \otimes_{k} k' \to F \cdot k'` is onto for an algebraic extension $`k' / k`:
the constants generate the compositum as an {lean}`F`-algebra. -/
theorem productMap_surjective_of_constantCompositum_eq_top [Algebra.IsIntegral k k']
    (h : constantCompositum F k' F' = ⊤) :
    Function.Surjective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
      (IsScalarTower.toAlgHom k k' F')) := by
  rw [← AlgHom.range_eq_top, Algebra.TensorProduct.productMap_range,
    ← Algebra.adjoin_eq (IsScalarTower.toAlgHom k k' F').range, AlgHom.coe_range,
    IsScalarTower.coe_toAlgHom', ← Algebra.Subalgebra.restrictScalars_adjoin,
    adjoin_range_algebraMap_of_constantCompositum_eq_top (k := k) h, Subalgebra.restrictScalars_top]

/-- *A constant field extension is a tensor product.* If $`k' / k` is algebraic and
$`F \otimes_{k} k'` is a domain, then multiplication $`F \otimes_{k} k' \to F \cdot k'` is
bijective. -/
theorem productMap_bijective_of_constantCompositum_eq_top [Algebra.IsAlgebraic k k']
    [IsDomain (F ⊗[k] k')] (h : constantCompositum F k' F' = ⊤) :
    Function.Bijective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
      (IsScalarTower.toAlgHom k k' F')) := by
  -- `F ⊗[k] k'` is a field, since `k'` is algebraic over `k`
  let _ : Field (F ⊗[k] k') :=
    (Algebra.TensorProduct.isField_of_isAlgebraic k F k' (.inr inferInstance)).toField
  have : Algebra.IsIntegral k k' := Algebra.IsAlgebraic.isIntegral
  exact ⟨RingHom.injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
      (IsScalarTower.toAlgHom k k' F') : F ⊗[k] k' →+* F'),
    productMap_surjective_of_constantCompositum_eq_top h⟩

/-- *The degree of a constant field extension that is a tensor product.* If $`k' / k` is
algebraic and $`F \otimes_{k} k'` is a domain, then $`[F \cdot k' : F] = [k' : k]`. -/
theorem finrank_eq_finrank_of_constantCompositum_eq_top [Algebra.IsAlgebraic k k']
    [IsDomain (F ⊗[k] k')] (h : constantCompositum F k' F' = ⊤) :
    Module.finrank F F' = Module.finrank k k' := by
  -- multiplication `F ⊗[k] k' → F'` is `F`-linear for the left `F`-module structure
  let φ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F F')
    (IsScalarTower.toAlgHom k k' F')
  have hφ : Function.Bijective φ := by
    convert productMap_bijective_of_constantCompositum_eq_top (k := k) (F' := F') h using 1
    exact congrArg DFunLike.coe (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [φ] :
      φ.restrictScalars k = _)
  rw [← (LinearEquiv.ofBijective φ.toLinearMap hφ).finrank_eq, Module.finrank_baseChange]

/-- *The constant field extension is the fraction field of the base change.* Let {lean}`F` be the
fraction field of a {lean}`k`-algebra {lean}`A`, let $`k' / k` be algebraic with $`F \otimes_{k} k'`
a domain, and let $`F' = F \cdot k'`. Then {lean}`F'` is the fraction field of $`A \otimes_{k} k'`,
through the map $`a \otimes c \mapsto a \cdot c`. -/
theorem isFractionRing_tensorProduct_of_constantCompositum_eq_top {A : Type*} [CommRing A]
    [Algebra k A] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [Algebra.IsAlgebraic k k'] [IsDomain (F ⊗[k] k')] (h : constantCompositum F k' F' = ⊤) :
    letI := (((Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
      (IsScalarTower.toAlgHom k k' F')).comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A F) (AlgHom.id k k'))) :
        A ⊗[k] k' →+* F').toAlgebra
    IsFractionRing (A ⊗[k] k') F' := by
  set π := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
    (IsScalarTower.toAlgHom k k' F')
  set ρ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A F) (AlgHom.id k k')
  let _ := ((π.comp ρ : A ⊗[k] k' →ₐ[k] F') : A ⊗[k] k' →+* F').toAlgebra
  let _ : Field (F ⊗[k] k') :=
    (Algebra.TensorProduct.isField_of_isAlgebraic k F k' (.inr inferInstance)).toField
  let _ : Algebra (F ⊗[k] k') F' := (π : F ⊗[k] k' →+* F').toAlgebra
  have : IsFractionRing (F ⊗[k] k') F' := .of_algEquiv
    (AlgEquiv.ofBijective (Algebra.ofId (F ⊗[k] k') F')
      (productMap_bijective_of_constantCompositum_eq_top (k := k) (F' := F') h))
  exact isFractionRing_base_tensorProduct_of_isFractionRing_tensorProduct
    (k := k) (F := F) (K := k') fun _ _ ↦ by simp [RingHom.algebraMap_toAlgebra, ρ]

section Uniqueness

variable {k₁ k₂ F₁ F₂ : Type*} [Field k₁] [Field k₂] [Field F₁] [Field F₂]
  [Algebra k k₁] [Algebra k k₂]
  [Algebra k F₁] [Algebra k₁ F₁] [Algebra F F₁] [IsScalarTower k k₁ F₁] [IsScalarTower k F F₁]
  [Algebra k F₂] [Algebra k₂ F₂] [Algebra F F₂] [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]

/-- *The constant field extension is unique up to isomorphism.* Let $`F_1 = F \cdot k_1` and
$`F_2 = F \cdot k_2` be constant field extensions of $`F / k` by algebraic extensions {lean}`k₁` and
{lean}`k₂` of {lean}`k`, and let {lean}`e : k₁ ≃ₐ[k] k₂`. If $`F \otimes_{k} k_1` is a domain, then
some ring isomorphism {lean}`F₁ ≃+* F₂` is the identity on {lean}`F` and restricts to {lean}`e` on
the constants. -/
theorem exists_ringEquiv_of_constantCompositum_eq_top [Algebra.IsAlgebraic k k₁]
    [IsDomain (F ⊗[k] k₁)] (h₁ : constantCompositum F k₁ F₁ = ⊤)
    (h₂ : constantCompositum F k₂ F₂ = ⊤) (e : k₁ ≃ₐ[k] k₂) :
    ∃ τ : F₁ ≃+* F₂, (∀ a : F, τ (algebraMap F F₁ a) = algebraMap F F₂ a) ∧
      ∀ c : k₁, τ (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (e c) := by
  have : Algebra.IsAlgebraic k k₂ := e.isAlgebraic
  -- Both extensions are the tensor product `F ⊗[k] kᵢ`, and `e` identifies the tensor products.
  let t := Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[k] F) e
  have : IsDomain (F ⊗[k] k₂) := t.symm.toMulEquiv.isDomain _
  let E₁ := AlgEquiv.ofBijective _ (productMap_bijective_of_constantCompositum_eq_top (k := k) h₁)
  let E₂ := AlgEquiv.ofBijective _ (productMap_bijective_of_constantCompositum_eq_top (k := k) h₂)
  refine ⟨(E₁.symm.trans (t.trans E₂)).toRingEquiv, fun a ↦ ?_, fun c ↦ ?_⟩
  · have : E₁.symm (algebraMap F F₁ a) = a ⊗ₜ 1 := E₁.symm_apply_eq.2 (by simp [E₁])
    simp [this, t, E₂]
  · have : E₁.symm (algebraMap k₁ F₁ c) = 1 ⊗ₜ c := E₁.symm_apply_eq.2 (by simp [E₁])
    simp [this, t, E₂]

end Uniqueness

end TauCeti
