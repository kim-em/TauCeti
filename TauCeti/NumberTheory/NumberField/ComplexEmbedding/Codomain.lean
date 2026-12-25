/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars

import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Torsion.GenericRankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{C}` as an algebra over a number field through a complex embedding

For a complex embedding $`\sigma : K \to \mathbb{C}`,
{forward}`NumberField.ComplexEmbedding.Codomain` σ is a copy of $`\mathbb{C}` carrying the
$`K`-algebra (and $`\mathcal{O} K`-algebra) structure given by $`\sigma`, identified with
$`\mathbb{C}` by {forward}`NumberField.ComplexEmbedding.Codomain.equiv`. This lets the scalar
extension $`\operatorname{Codomain}(\sigma) \otimes_{\mathcal{O} K} E` of an $`\mathcal{O} K`-module
$`E` along $`\sigma`, its complex fibre $`E \otimes_{O_K,\sigma} \mathbb{C}`, be formed for every
$`\sigma` at once. When $`E` is torsion-free of generic rank one and $`s \ne 0`, the complex fibre
is the line spanned by $`1 \otimes s`
({forward}`NumberField.ComplexEmbedding.Codomain.exists_eq_smul_one_tmul`). The complex fibres of
$`E \times F` and of $`E \otimes_{\mathcal{O} K} F` are the product and the complex tensor product
of those of $`E` and $`F`
({forward (full := NumberField.ComplexEmbedding.Codomain.prodEquiv)}`Codomain.prodEquiv`,
{forward (full := NumberField.ComplexEmbedding.Codomain.tensorProductEquiv)}`Codomain.tensorProductEquiv`),
and the complex fibre of $`\bigwedge^n E` is the complex exterior power of that of $`E`
({forward (full := NumberField.ComplexEmbedding.Codomain.exteriorPowerEquiv)}`Codomain.exteriorPowerEquiv`).
The complex fibre of $`E` has complex dimension the rank of $`E`
({forward (full := NumberField.ComplexEmbedding.Codomain.finrank_baseChange)}`Codomain.finrank_baseChange`).

Complex conjugation is $`\mathcal{O} K`-linear from $`\operatorname{Codomain}(\sigma)` to
$`\operatorname{Codomain}(\operatorname{conjugate}(\sigma))`
({forward}`NumberField.ComplexEmbedding.Codomain.conj`), and $`\operatorname{Codomain}(\sigma)` is
flat over $`\mathcal{O} K` when $`K` is a number field, so the complex fibres of injective maps are
injective ({forward}`NumberField.ComplexEmbedding.Codomain.baseChange_injective`).
-/

public noncomputable section

open scoped TensorProduct

namespace NumberField.ComplexEmbedding

variable {K : Type*} [Field K]

/-- The field $`\mathbb{C}`, regarded as an algebra over {lean}`K` (and over its ring of integers)
through the complex embedding $`\sigma`. The complex fibre of an {lean}`𝓞 K`-module $`E` at
$`\sigma` is the scalar extension $`\operatorname{Codomain}(\sigma) \otimes_{\mathcal{O} K} E`, a
complex vector space. -/
@[expose] def Codomain (_σ : K →+* ℂ) : Type := ℂ

namespace Codomain

variable (σ : K →+* ℂ)

instance : Field (Codomain σ) := inferInstanceAs (Field ℂ)

instance : Algebra ℂ (Codomain σ) := inferInstanceAs (Algebra ℂ ℂ)

instance : Algebra K (Codomain σ) := σ.toAlgebra

instance : Algebra (𝓞 K) (Codomain σ) := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra

instance : IsScalarTower (𝓞 K) K (Codomain σ) := .of_algebraMap_eq fun _ ↦ rfl

instance : SMulCommClass (𝓞 K) ℂ (Codomain σ) where
  smul_comm a c z := mul_left_comm (G := ℂ) (σ (algebraMap (𝓞 K) K a)) c z

instance : FaithfulSMul (𝓞 K) (Codomain σ) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (σ.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))

/-- The identification of {lean}`Codomain σ` with $`\mathbb{C}`, as $`\mathbb{C}`-algebras. -/
def equiv : Codomain σ ≃ₐ[ℂ] ℂ := AlgEquiv.refl

instance : Module.Finite ℂ (Codomain σ) := .equiv (equiv σ).symm.toLinearEquiv

@[simp]
theorem algebraMap_equiv (c : Codomain σ) : algebraMap ℂ (Codomain σ) (equiv σ c) = c := (rfl)

@[simp]
theorem equiv_algebraMap (x : K) : equiv σ (algebraMap K (Codomain σ) x) = σ x := (rfl)

@[simp]
theorem equiv_algebraMap_ringOfIntegers (x : 𝓞 K) :
    equiv σ (algebraMap (𝓞 K) (Codomain σ) x) = σ x := (rfl)

/-- In the complex fibre {lean}`Codomain σ ⊗[𝓞 K] E`, a pure tensor $`c \otimes x` is the complex
multiple $`c \cdot (1 \otimes x)`. -/
theorem tmul_eq_smul {E : Type*} [AddCommGroup E] [Module (𝓞 K) E] (c : Codomain σ) (x : E) :
    c ⊗ₜ[𝓞 K] x = equiv σ c • (1 ⊗ₜ[𝓞 K] x : Codomain σ ⊗[𝓞 K] E) := by
  -- `equiv σ` is the identity of `ℂ`, and `ℂ` acts on `Codomain σ` by multiplication.
  rw [TensorProduct.smul_tmul']
  exact congrArg (· ⊗ₜ[𝓞 K] x) (mul_one (M := ℂ) c).symm

/-- Complex conjugation $`\mathbb{C} \to \mathbb{C}` from {lean}`Codomain σ` to
{lean}`Codomain (conjugate σ)`; it is {lean}`𝓞 K`-linear since
$`\operatorname{conj}(\sigma(a) \cdot z) = (\operatorname{conj} \sigma)(a) \cdot \operatorname{conj}(z)`.
-/
def conj : Codomain σ →ₗ[𝓞 K] Codomain (conjugate σ) where
  toFun z := (equiv (conjugate σ)).symm (starRingEnd ℂ (equiv σ z))
  map_add' z w := by simp only [map_add]
  map_smul' a z := by
    apply (equiv (conjugate σ)).injective
    simp only [AlgEquiv.apply_symm_apply, Algebra.smul_def, map_mul, RingHom.id_apply,
      equiv_algebraMap_ringOfIntegers, conjugate_coe_eq]

/-- {lean}`Codomain.conj σ` is complex conjugation. -/
@[simp]
theorem equiv_conj (z : Codomain σ) :
    equiv (conjugate σ) (conj σ z) = starRingEnd ℂ (equiv σ z) :=
  AlgEquiv.apply_symm_apply _ _

@[simp]
theorem conj_one : conj σ 1 = 1 := by
  apply (equiv (conjugate σ)).injective
  simp

/-- The complex fibre $`f_{\sigma}` of an injective {lean}`𝓞 K`-linear map is injective, since
$`\mathbb{C}` is flat over {lean}`𝓞 K`. -/
theorem baseChange_injective [NumberField K] {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E]
    [AddCommGroup F] [Module (𝓞 K) F] {f : F →ₗ[𝓞 K] E} (hf : Function.Injective f) :
    Function.Injective (f.baseChange (Codomain σ)) := by
  have : Module.Flat (𝓞 K) (Codomain σ) := Module.Flat.trans (𝓞 K) K (Codomain σ)
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- A nonzero element of a flat {lean}`𝓞 K`-module stays nonzero in the complex fibre at {lean}`σ`,
since {lean}`𝓞 K → ℂ` is injective. -/
theorem one_tmul_ne_zero {E : Type*} [AddCommGroup E] [Module (𝓞 K) E] [Module.Flat (𝓞 K) E]
    {x : E} (hx : x ≠ 0) : (1 : Codomain σ) ⊗ₜ[𝓞 K] x ≠ 0 := fun h =>
  hx (Module.Flat.tensorProduct_mk_injective (𝓞 K) E (Codomain σ) (by simpa using h))

variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]

/-- An integer {lean}`a` of {lean}`K` acts on the complex fibre at {lean}`σ` as the complex number
{lean}`σ a`. -/
theorem tmul_smul (c : Codomain σ) (a : 𝓞 K) (x : E) :
    c ⊗ₜ[𝓞 K] (a • x) = σ a • (c ⊗ₜ[𝓞 K] x) := by
  -- Both sides are `(σ a * c) ⊗ x`: `𝓞 K` acts on `Codomain σ` through `σ`, and `ℂ` by
  -- multiplication.
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rfl

/-- If {lean}`E` is torsion-free of generic rank one and $`s \ne 0`, the complex fibre at {lean}`σ`
is the line spanned by $`1 \otimes s`: every vector is a complex multiple of $`1 \otimes s`. -/
theorem exists_eq_smul_one_tmul [NumberField K] [Module.IsTorsionFree (𝓞 K) E]
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s : E} (hs : s ≠ 0) (u : Codomain σ ⊗[𝓞 K] E) :
    ∃ c : ℂ, u = c • (1 ⊗ₜ[𝓞 K] s) := by
  induction u using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨a, b, ha, hab⟩ := Module.exists_smul_eq_smul_of_finrank_eq_one hE hs x
    have hσa : σ a ≠ 0 := by simpa using ha
    have h : σ a • (c ⊗ₜ[𝓞 K] x) = σ b • (c ⊗ₜ[𝓞 K] s) := by
      rw [← tmul_smul, ← tmul_smul, hab]
    refine ⟨equiv σ c * σ b / σ a, ?_⟩
    rw [← inv_smul_smul₀ hσa (c ⊗ₜ[𝓞 K] x), h, tmul_eq_smul σ c s, smul_smul, smul_smul]
    congr 1
    field_simp
  | add u v hu hv =>
    obtain ⟨c, rfl⟩ := hu
    obtain ⟨d, rfl⟩ := hv
    exact ⟨c + d, (add_smul c d _).symm⟩

/-- Elements of {lean}`Codomain σ` pass between the factors of a complex tensor product of complex
fibres, since they act as complex numbers. -/
instance compatibleSMul :
    TensorProduct.CompatibleSMul ℂ (Codomain σ) (Codomain σ ⊗[𝓞 K] E) (Codomain σ ⊗[𝓞 K] F) :=
  .of_algebraMap_surjective _ _ fun c ↦ ⟨c, rfl⟩

variable (E F)

/-- The complex fibre of $`E \times F` at {lean}`σ` is the product of the complex fibres of
{lean}`E` and {lean}`F`. -/
def prodEquiv :
    Codomain σ ⊗[𝓞 K] (E × F) ≃ₗ[ℂ] (Codomain σ ⊗[𝓞 K] E) × (Codomain σ ⊗[𝓞 K] F) :=
  (TensorProduct.prodRight (𝓞 K) (Codomain σ) (Codomain σ) E F).restrictScalars ℂ

/-- The complex fibre of {lean}`E ⊗[𝓞 K] F` at {lean}`σ` is the complex tensor product of the
complex fibres of {lean}`E` and {lean}`F`. -/
def tensorProductEquiv :
    Codomain σ ⊗[𝓞 K] (E ⊗[𝓞 K] F) ≃ₗ[ℂ] (Codomain σ ⊗[𝓞 K] E) ⊗[ℂ] (Codomain σ ⊗[𝓞 K] F) :=
  ((TensorProduct.AlgebraTensorModule.distribBaseChange (𝓞 K) (Codomain σ) E F).restrictScalars
    ℂ).trans (TensorProduct.equivOfCompatibleSMul ℂ (Codomain σ) ℂ _ _)

variable {E F}

@[simp]
theorem prodEquiv_tmul (c : Codomain σ) (x : E × F) :
    prodEquiv σ E F (c ⊗ₜ x) = (c ⊗ₜ x.1, c ⊗ₜ x.2) :=
  (rfl)

@[simp]
theorem tensorProductEquiv_tmul (c : Codomain σ) (x : E) (y : F) :
    tensorProductEquiv σ E F (c ⊗ₜ (x ⊗ₜ y)) = (c ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y) :=
  (rfl)

/-- $`\mathbb{C}` and {lean}`Codomain σ` are the same ring. -/
theorem bijective_algebraMap : Function.Bijective (algebraMap ℂ (Codomain σ)) :=
  ⟨(algebraMap ℂ (Codomain σ)).injective, fun c ↦ ⟨equiv σ c, algebraMap_equiv σ c⟩⟩

variable (E) in
/-- The complex fibre of an {lean}`𝓞 K`-module has complex dimension its rank. -/
theorem finrank_baseChange :
    Module.finrank ℂ (Codomain σ ⊗[𝓞 K] E) = Module.finrank (𝓞 K) E := by
  rw [← (TensorProduct.isBaseChange (𝓞 K) E (Codomain σ)).finrank_eq,
    ← Module.finrank_mul_finrank ℂ (Codomain σ) (Codomain σ ⊗[𝓞 K] E),
    (equiv σ).toLinearEquiv.finrank_eq, Module.finrank_self, one_mul]

variable (E) in
/-- The complex fibre of $`\bigwedge^n E` at {lean}`σ` is the {lean}`n`-th complex exterior power of
the complex fibre of {lean}`E`, by
$`c \otimes (x_1 \land \cdots \land x_n) \mapsto c \cdot ((1 \otimes x_1) \land \cdots \land (1 \otimes x_n))`.
-/
def exteriorPowerEquiv (n : ℕ) :
    Codomain σ ⊗[𝓞 K] ⋀[𝓞 K]^n E ≃ₗ[ℂ] ⋀[ℂ]^n (Codomain σ ⊗[𝓞 K] E) :=
  ((exteriorPower.baseChangeEquiv (𝓞 K) E (Codomain σ) n).restrictScalars ℂ).trans
    (exteriorPower.restrictScalarsEquiv (bijective_algebraMap σ) n).symm

@[simp]
theorem exteriorPowerEquiv_tmul_ιMulti {n : ℕ} (c : Codomain σ) (x : Fin n → E) :
    exteriorPowerEquiv σ E n (c ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) =
      equiv σ c • exteriorPower.ιMulti ℂ n (fun i ↦ (1 : Codomain σ) ⊗ₜ[𝓞 K] x i) := by
  -- Write the scalar `c` as a complex number, which the comparison over `ℂ` commutes with.
  obtain ⟨c, rfl⟩ := (bijective_algebraMap σ).2 c
  simp [exteriorPowerEquiv, exteriorPower.baseChangeEquiv_tmul_ιMulti,
    algebraMap_smul]

end Codomain

end NumberField.ComplexEmbedding
