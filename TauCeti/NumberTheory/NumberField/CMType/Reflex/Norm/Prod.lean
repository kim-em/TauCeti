/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.ProdRing
public import TauCeti.LinearAlgebra.Determinant.SMul.ProdRing
public import TauCeti.NumberTheory.NumberField.CMType.Prod
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.Etale.Idempotent
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm of a product of CM types

Let $`\Phi_1` and $`\Phi_2` be CM types on number fields $`E_1` and $`E_2`, and
$`k \subseteq \mathbb{C}` a subfield of finite degree containing both reflex fields, so that it
contains the reflex field $`E_1^* \sqcup E_2^*` of the product type $`\Phi = \Phi_1 \times \Phi_2`
on the CM algebra $`E_1 \times E_2` ({name}`TauCeti.CMType.reflexField_prod`). The reflex norm of
$`\Phi` is the pair of the reflex norms of its components
({forward}`TauCeti.CMType.reflexNorm_prod`):

$`N_{k,\Phi}(a) = (N_{k,\Phi_1}(a), N_{k,\Phi_2}(a))`, for $`a \in k`,

as Milne states for $`E = \prod_j E_j` (_Complex Multiplication_, p.16).

If $`V_j` is the representation of $`E_j` over $`k` with the type trace of $`\Phi_j`, then
$`V_1 \times V_2`, with $`E_1 \times E_2` acting componentwise, has the type trace of $`\Phi`. Both
$`V_j` have dimension $`[k : \mathbb{Q}] / 2` over $`E_j`: $`V_j` has dimension $`|\Phi_j|` over
$`k` and $`2 |\Phi_j| = [E_j : \mathbb{Q}]` ({name}`TauCeti.CMType.finrank_mul_two_eq_finrank`). So
$`V_1 \times V_2` is free over $`E_1 \times E_2` and its determinant is computed componentwise
({name}`TauCeti.smulDet_prodModule`).

The same holds on $`R`-points for every commutative $`\mathbb{Q}`-algebra $`R`
({forward}`TauCeti.CMType.prodLeft_reflexNormBaseChange_prod`): under
$`(E_1 \times E_2) \otimes_{\mathbb{Q}} R \simeq (E_1 \otimes_{\mathbb{Q}} R) \times (E_2 \otimes_{\mathbb{Q}} R)`,
for $`a \in k \otimes_{\mathbb{Q}} R`,

$`N_{k,\Phi}(a) = (N_{k,\Phi_1}(a), N_{k,\Phi_2}(a))`,

since the determinant after base change on $`V_1 \times V_2` is computed componentwise
({name}`TauCeti.prodLeft_smulDetBaseChange_prodModule`).

## Main results

* {forward}`TauCeti.CMType.trace_prodModule_eq_typeTrace_prod`: $`V_1 \times V_2` has the type trace
  of the product type.
* {forward}`TauCeti.CMType.finrank_eq_finrank_of_trace_eq_typeTrace`: $`V_1` and $`V_2` have the
  same rank.
* {forward}`TauCeti.CMType.reflexNorm_prod`: the reflex norm of a product type is the pair of the
  reflex norms of its components.
* {forward}`TauCeti.CMType.prodLeft_reflexNormBaseChange_prod`: the same on $`R`-points.

## References

* J. S. Milne, _Complex Multiplication_, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

-- Number fields are étale over `ℚ`, hence so is `E₁ × E₂` (`TauCeti.Algebra.Etale.prod`), and the
-- reflex norms below are defined.
attribute [local instance] Algebra.Etale.of_isSeparable Algebra.FormallyUnramified.of_isSeparable

attribute [local instance] prodModule smulCommClass_prodModule isScalarTower_prodModule

section Representation

variable {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
  {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} {k : IntermediateField ℚ ℂ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E₁ V₁] [Module k V₁] [SMulCommClass E₁ k V₁]
  [AddCommGroup V₂] [Module E₂ V₂] [Module k V₂] [SMulCommClass E₂ k V₂]

/-- If {lean}`V₁` and {lean}`V₂` are representations of {lean}`E₁` and {lean}`E₂` over {lean}`k`
with the type traces of {lean}`Φ₁` and {lean}`Φ₂`, then $`V_1 \times V_2`, with $`E_1 \times E_2`
acting componentwise, has the type trace of $`\Phi_1 \times \Phi_2`. -/
theorem trace_prodModule_eq_typeTrace_prod [Module.Finite k V₁] [Module.Free k V₁]
    [Module.Finite k V₂] [Module.Free k V₂]
    (hV₁ : ∀ c : E₁, (LinearMap.trace k V₁ (DistribSMul.toLinearMap k V₁ c) : ℂ) = Φ₁.typeTrace c)
    (hV₂ : ∀ c : E₂, (LinearMap.trace k V₂ (DistribSMul.toLinearMap k V₂ c) : ℂ) = Φ₂.typeTrace c)
    (c : E₁ × E₂) :
    (LinearMap.trace k (V₁ × V₂) (DistribSMul.toLinearMap k (V₁ × V₂) c) : ℂ) =
      (prod Φ₁ Φ₂).typeTrace c := by
  obtain ⟨c₁, c₂⟩ := c
  have h : DistribSMul.toLinearMap k (V₁ × V₂) (c₁, c₂) =
      (DistribSMul.toLinearMap k V₁ c₁).prodMap (DistribSMul.toLinearMap k V₂ c₂) :=
    LinearMap.ext fun v ↦ prodModule_smul (c₁, c₂) v
  simp [h, LinearMap.trace_prodMap', typeTrace_prod, hV₁, hV₂]

/-- Representations {lean}`V₁` and {lean}`V₂` of {lean}`E₁` and {lean}`E₂` over the same {lean}`k`
of finite degree, with the type traces of {lean}`Φ₁` and {lean}`Φ₂`, have the same rank
$`[k : \mathbb{Q}] / 2` over {lean}`E₁` and {lean}`E₂`. -/
theorem finrank_eq_finrank_of_trace_eq_typeTrace [FiniteDimensional ℚ k] [FiniteDimensional k V₁]
    [Module ℚ V₁] [IsScalarTower ℚ E₁ V₁] [IsScalarTower ℚ k V₁] [FiniteDimensional k V₂]
    [Module ℚ V₂] [IsScalarTower ℚ E₂ V₂] [IsScalarTower ℚ k V₂]
    (hV₁ : ∀ c : E₁, (LinearMap.trace k V₁ (DistribSMul.toLinearMap k V₁ c) : ℂ) = Φ₁.typeTrace c)
    (hV₂ : ∀ c : E₂, (LinearMap.trace k V₂ (DistribSMul.toLinearMap k V₂ c) : ℂ) = Φ₂.typeTrace c) :
    Module.finrank E₁ V₁ = Module.finrank E₂ V₂ := by
  have := Φ₁.finrank_mul_two_eq_finrank hV₁
  have := Φ₂.finrank_mul_two_eq_finrank hV₂
  omega

end Representation

/-- *The reflex norm of a product of CM types* is the pair of the reflex norms of the components:
for CM types {lean}`Φ₁`, {lean}`Φ₂` on number fields and a subfield $`k \subseteq \mathbb{C}` of
finite degree containing the reflex field of $`\Phi_1 \times \Phi_2`,
$`N_{k,\Phi_1\times\Phi_2}(a) = (N_{k,\Phi_1}(a), N_{k,\Phi_2}(a))`. -/
theorem reflexNorm_prod {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (a : k) :
    (prod Φ₁ Φ₂).reflexNorm hk a =
      (Φ₁.reflexNorm ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk) a,
        Φ₂.reflexNorm ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk) a) := by
  -- Representations `V₁`, `V₂` of `E₁`, `E₂` over `k` with the type traces of `Φ₁`, `Φ₂`, on which
  -- the reflex norms are the determinants.
  obtain ⟨V₁, _, _, _, _, _, _, _, hV₁, hfin₁, hN₁⟩ := Φ₁.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk)
  obtain ⟨V₂, _, _, _, _, _, _, _, hV₂, hfin₂, hN₂⟩ := Φ₂.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk)
  have := hfin₁.2 ‹_›
  have := hfin₂.2 ‹_›
  rw [reflexNorm_eq_smulDet _ hk (V₁ × V₂) (trace_prodModule_eq_typeTrace_prod hV₁ hV₂),
    smulDet_prodModule (finrank_eq_finrank_of_trace_eq_typeTrace hV₁ hV₂), hN₁, hN₂]

/-- *The reflex norm of a product of CM types on {lean}`R`-points* is the pair of the reflex norms
of the components: for CM types {lean}`Φ₁`, {lean}`Φ₂` on number fields, a subfield
$`k \subseteq \mathbb{C}` of finite degree containing the reflex field of $`\Phi_1 \times \Phi_2`, a
commutative $`\mathbb{Q}`-algebra {lean}`R` and $`a \in k \otimes_{\mathbb{Q}} R`,
$`N_{k,\Phi_1\times\Phi_2}(a) = (N_{k,\Phi_1}(a), N_{k,\Phi_2}(a))` under
$`(E_1 \times E_2) \otimes_{\mathbb{Q}} R \simeq (E_1 \otimes_{\mathbb{Q}} R) \times (E_2 \otimes_{\mathbb{Q}} R)`.
On $`R = \mathbb{Q}` this is {name}`TauCeti.CMType.reflexNorm_prod`. -/
theorem prodLeft_reflexNormBaseChange_prod {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ k] (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (R : Type*) [CommRing R]
    [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    TensorProduct.prodLeft ℚ ℚ E₁ E₂ R ((prod Φ₁ Φ₂).reflexNormBaseChange hk R a) =
      (Φ₁.reflexNormBaseChange ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk) R a,
        Φ₂.reflexNormBaseChange ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk) R a) := by
  obtain ⟨V₁, _, _, _, _, _, _, _, hV₁, hfin₁, -⟩ := Φ₁.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk)
  obtain ⟨V₂, _, _, _, _, _, _, _, hV₂, hfin₂, -⟩ := Φ₂.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk)
  have := hfin₁.2 ‹_›
  have := hfin₂.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange _ hk R (V₁ × V₂)
      (trace_prodModule_eq_typeTrace_prod hV₁ hV₂),
    reflexNormBaseChange_eq_smulDetBaseChange _ _ R V₁ hV₁,
    reflexNormBaseChange_eq_smulDetBaseChange _ _ R V₂ hV₂,
    prodLeft_smulDetBaseChange_prodModule (finrank_eq_finrank_of_trace_eq_typeTrace hV₁ hV₂)]

end TauCeti.CMType
