/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of sesquilinear forms

Let $`K \to K'` be a map of commutative semirings carrying ring endomorphisms $`\sigma` of $`K` and
$`\sigma'` of $`K'` that are compatible:
$`\sigma'(\operatorname{algebraMap}(k)) = \operatorname{algebraMap}(\sigma(k))`. A
$`\sigma`-sesquilinear form $`h` on a $`K`-module $`V` extends to a $`\sigma'`-sesquilinear form
$`h_{K'}` on $`K' \otimes_{K} V`, determined on pure tensors by
$`h_{K'}(a \otimes x, b \otimes y) = \sigma'(a) \cdot b \cdot h(x, y)`. In the basis
$`1 \otimes b_i` its Gram matrix is the image of the Gram matrix of $`h` in a basis $`b` of $`V`.

The construction is the semilinear lift {name}`LinearMap.liftBaseChangeSemilinear` of
$`x \mapsto (h x)_{K'}`, built from Mathlib's {name}`Module.Dual.baseChange`, since Mathlib's
{name (scope := "Mathlib.LinearAlgebra.BilinearForm.TensorProduct")}`LinearMap.BilinMap.baseChange`
covers bilinear forms only.

## Main definitions

* {forward}`LinearMap.baseChangeSesq`: the base change of a sesquilinear form.

## Main statements

* {forward}`LinearMap.baseChangeSesq_tmul`: the value on pure tensors.
* {forward}`LinearMap.eq_baseChangeSesq_iff`: the universal property of the base change.
* {forward}`LinearMap.toMatrix₂_baseChangeSesq`: the Gram matrix in the base-changed basis is the
  image of the Gram matrix.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {K K' V : Type*} [CommSemiring K] [CommSemiring K'] [Algebra K K'] {σ : K →+* K}
  {σ' : K' →+* K'} [AddCommMonoid V] [Module K V]

variable (K' σ') in
/-- The *base change* $`h_{K'}` of a {lean}`σ`-sesquilinear form $`h` on {lean}`V` to
$`K' \otimes_{K} V`, for an endomorphism {lean}`σ'` of {lean}`K'` compatible with {lean}`σ`: the
{lean}`σ'`-sesquilinear form with
$`h_{K'}(a \otimes x, b \otimes y) = \sigma'(a) \cdot b \cdot h(x, y)`
({forward}`LinearMap.baseChangeSesq_tmul`). -/
noncomputable def baseChangeSesq
    (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k)) (B : V →ₛₗ[σ] V →ₗ[K] K) :
    K' ⊗[K] V →ₛₗ[σ'] K' ⊗[K] V →ₗ[K'] K' :=
  liftBaseChangeSemilinear (R := K) (σ := σ')
    { toFun x := Dual.baseChange K' (B x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' k x := by
        rw [map_smulₛₗ, map_smul, RingHom.comp_apply, hσ, algebraMap_smul] }

variable (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k)) (B : V →ₛₗ[σ] V →ₗ[K] K)

/-- The base-changed form on pure tensors:
$`h_{K'}(a \otimes x, b \otimes y) = \sigma'(a) \cdot b \cdot h(x, y)`. -/
@[simp]
theorem baseChangeSesq_tmul (a b : K') (x y : V) :
    B.baseChangeSesq K' σ' hσ (a ⊗ₜ x) (b ⊗ₜ y) = σ' a * b * algebraMap K K' (B x y) := by
  simp [baseChangeSesq, Algebra.smul_def]
  ring

/-- The base-changed form on vectors $`1 \otimes x`, $`1 \otimes y` is the image of the form. -/
theorem baseChangeSesq_one_tmul (x y : V) :
    B.baseChangeSesq K' σ' hσ (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap K K' (B x y) := by
  rw [baseChangeSesq_tmul, map_one, one_mul, one_mul]

/-- *Universal property of the base change*: a {lean}`σ'`-sesquilinear form on $`K' \otimes_{K} V`
is the base change of $`h` exactly when it takes the value $`h(x, y)` on $`1 \otimes x`,
$`1 \otimes y`. -/
theorem eq_baseChangeSesq_iff {g : K' ⊗[K] V →ₛₗ[σ'] K' ⊗[K] V →ₗ[K'] K'} :
    g = B.baseChangeSesq K' σ' hσ ↔ ∀ x y, g (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap K K' (B x y) :=
  ⟨fun hg x y ↦ by rw [hg, baseChangeSesq_one_tmul],
    fun h ↦ ext_one_tmul₂ fun x y ↦ by rw [h, baseChangeSesq_one_tmul]⟩

/-- *Naturality of the base change.* If a linear map {lean}`f` carries {lean}`B₁` to {lean}`B₂`,
then its base change $`1 \otimes f` carries the base change of {lean}`B₁` to that of {lean}`B₂`. -/
theorem baseChangeSesq_baseChange_apply_baseChange {V₁ V₂ : Type*} [AddCommMonoid V₁]
    [Module K V₁] [AddCommMonoid V₂] [Module K V₂] {B₁ : V₁ →ₛₗ[σ] V₁ →ₗ[K] K}
    {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[K] K} {f : V₁ →ₗ[K] V₂} (hf : ∀ x y, B₂ (f x) (f y) = B₁ x y)
    (u v : K' ⊗[K] V₁) :
    B₂.baseChangeSesq K' σ' hσ (f.baseChange K' u) (f.baseChange K' v) =
      B₁.baseChangeSesq K' σ' hσ u v :=
  congr_fun₂ (ext_one_tmul₂ (g₁ := ((B₂.baseChangeSesq K' σ' hσ).comp (f.baseChange K')).compl₂
    (f.baseChange K')) (g₂ := B₁.baseChangeSesq K' σ' hσ) fun x y ↦ by simp [hf]) u v

/-- *The Gram matrix of the base-changed form* in the basis $`1 \otimes b_i` is the image of the
Gram matrix of the form in the basis {lean}`b`. -/
theorem toMatrix₂_baseChangeSesq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V) :
    toMatrix₂ (b.baseChange K') (b.baseChange K') (B.baseChangeSesq K' σ' hσ) =
      (toMatrix₂ b b B).map (algebraMap K K') := by
  ext i j
  simp [toMatrix₂_apply, Basis.baseChange_apply]

end LinearMap
