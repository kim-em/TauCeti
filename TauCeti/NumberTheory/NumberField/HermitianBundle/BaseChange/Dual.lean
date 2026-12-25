/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of hermitian vector bundles commutes with duals

Let $`L/K` be an extension of fields and $`E` a hermitian vector bundle over
$`\operatorname{Spec} \mathcal{O} K`. Base change to $`\mathcal{O} L` commutes with the dual: the
scalar-extended evaluation {name}`TauCeti.Module.Dual.baseChangeEvaluationEquiv`,
$`\mathcal{O} L \otimes_{\mathcal{O} K} \operatorname{Hom}(E, \mathcal{O} K) \cong \operatorname{Hom}_{\mathcal{O} L}(\mathcal{O} L \otimes_{\mathcal{O} K} E, \mathcal{O} L)`,
$`a \otimes f \mapsto (b \otimes x \mapsto a b f(x))`, an equivalence because $`E` is finitely
generated projective, is an isometry from $`(E^\vee)_{\mathcal{O} L}` to $`(E_{\mathcal{O} L})^\vee`
({forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeDual`,
{forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeDual`) (Bost, Appendice A.2–A.3).

At a complex embedding $`\tau` of $`L` with restriction $`\sigma = \tau|K`, both fibres are
identified with the fibre of $`E` at $`\sigma`
({name}`TauCeti.HermitianMetric.baseChangeFiberEquiv`), and under these identifications the pairing
of the dual of the base change with the base change is the pairing of $`E^\vee` with $`E` at
$`\sigma` ({forward}`TauCeti.HermitianMetric.dualPairing_baseChangeEvaluation`). So the Riesz
vectors of the base-changed metric are the Riesz vectors of $`h_{\sigma}`
({forward}`TauCeti.HermitianMetric.baseChangeFiberEquiv_dualVector_baseChange`), and both dual forms
are $`h^\vee_{\sigma}`.

## Main declarations

* {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeDual`: the isometry
  $`(E^\vee)_{\mathcal{O} L} \cong (E_{\mathcal{O} L})^\vee` of hermitian metrics, with its value
  {forward}`TauCeti.HermitianMetric.isometryEquivBaseChangeDual_tmul_tmul`.
* {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeDual`: the same for hermitian vector
  bundles, with its value {forward}`TauCeti.HermitianBundle.isometryEquivBaseChangeDual_tmul_tmul`.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

namespace HermitianMetric

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]

/-- Under the fibre identifications of {name}`TauCeti.HermitianMetric.baseChangeFiberEquiv`, the
pairing at {lean}`τ` of the base change of $`E^\vee` with the base change of {lean}`E`, through the
scalar-extended evaluation, is the pairing of $`E^\vee` with {lean}`E` at $`\tau|K`. -/
theorem dualPairing_baseChangeEvaluation (τ : L →+* ℂ)
    (z : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] Module.Dual (𝓞 K) E))
    (v : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] E)) :
    dualPairing (𝓞 L ⊗[𝓞 K] E) τ
        ((TauCeti.Module.Dual.baseChangeEvaluation (R := 𝓞 K) (M := E) (A := 𝓞 L)).lTensor
          (Codomain τ) z) v =
      dualPairing E (τ.comp (algebraMap K L)) (baseChangeFiberEquiv K (Module.Dual (𝓞 K) E) τ z)
        (baseChangeFiberEquiv K E τ v) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul c w =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul a f =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul d u =>
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul b x =>
          simp [TauCeti.Module.Dual.baseChangeEvaluation_tmul, RingOfIntegers.coe_eq_algebraMap,
            ← IsScalarTower.algebraMap_apply]
          ring

variable [Module.Finite (𝓞 K) E] (h : HermitianMetric K E)

/-- The Riesz vector, for the base-changed metric, of the image of {lean}`z` under the
scalar-extended evaluation is, through the fibre identification, the Riesz vector for $`h_{\tau|K}`
of the image of {lean}`z`. -/
theorem baseChangeFiberEquiv_dualVector_baseChange (τ : L →+* ℂ)
    (z : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] Module.Dual (𝓞 K) E)) :
    baseChangeFiberEquiv K E τ (h.baseChange.dualVector τ
        ((TauCeti.Module.Dual.baseChangeEvaluation (R := 𝓞 K) (M := E) (A := 𝓞 L)).lTensor
          (Codomain τ) z)) =
      h.dualVector (τ.comp (algebraMap K L))
        (baseChangeFiberEquiv K (Module.Dual (𝓞 K) E) τ z) := by
  rw [← LinearEquiv.eq_symm_apply, dualVector_eq_iff]
  ext v
  rw [baseChange_form_apply, LinearEquiv.apply_symm_apply, form_dualVector,
    dualPairing_baseChangeEvaluation]

variable [Module.Projective (𝓞 K) E]

/-- *Base change commutes with duals*: the isometry
$`(E^\vee)_{\mathcal{O} L} \cong (E_{\mathcal{O} L})^\vee`,
$`a \otimes f \mapsto (b \otimes x \mapsto a b f(x))`. -/
def isometryEquivBaseChangeDual :
    IsometryEquiv (h.dual.baseChange (L := L)) h.baseChange.dual where
  toLinearEquiv := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := 𝓞 K) (M := E) (A := 𝓞 L)
  form_tmul τ x y := by
    have hx := h.baseChangeFiberEquiv_dualVector_baseChange τ (1 ⊗ₜ x)
    have hy := h.baseChangeFiberEquiv_dualVector_baseChange τ (1 ⊗ₜ y)
    rw [LinearMap.lTensor_tmul] at hx hy
    rw [TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
      TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply, dual_form_apply, baseChange_form_apply,
      hx, hy, baseChange_form_apply, dual_form_apply]

@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeDual :
    (h.isometryEquivBaseChangeDual (L := L)).toLinearEquiv =
      TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := 𝓞 K) (M := E) (A := 𝓞 L) :=
  (rfl)

/-- The isometry sends $`a \otimes f` to the functional $`b \otimes x \mapsto a b f(x)`. -/
@[simp]
theorem isometryEquivBaseChangeDual_tmul_tmul (a b : 𝓞 L) (f : Module.Dual (𝓞 K) E) (x : E) :
    h.isometryEquivBaseChangeDual (a ⊗ₜ f) (b ⊗ₜ x) = a * b * algebraMap (𝓞 K) (𝓞 L) (f x) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, toLinearEquiv_isometryEquivBaseChangeDual,
    TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
    TauCeti.Module.Dual.baseChangeEvaluation_tmul]

end HermitianMetric

namespace HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [Field L] [Algebra K L]

/-- *Base change commutes with duals* of hermitian vector bundles:
$`(E^\vee)_{\mathcal{O} L} \cong (E_{\mathcal{O} L})^\vee` isometrically. -/
def isometryEquivBaseChangeDual (E : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv (E.dual.baseChange (L := L)).metric
      (E.baseChange (L := L)).dual.metric :=
  E.metric.isometryEquivBaseChangeDual

@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeDual (E : HermitianBundle.{u, v} K) :
    (E.isometryEquivBaseChangeDual (L := L)).toLinearEquiv =
      TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := 𝓞 K) (M := E) (A := 𝓞 L) :=
  (rfl)

/-- The isometry sends $`a \otimes f` to the functional $`b \otimes x \mapsto a b f(x)`. The image,
an element of the carrier of $`(E_{\mathcal{O} L})^\vee`, is applied as an element of
{name}`Module.Dual`. -/
@[simp]
theorem isometryEquivBaseChangeDual_tmul_tmul (E : HermitianBundle.{u, v} K) (a b : 𝓞 L)
    (f : Module.Dual (𝓞 K) E) (x : E) :
    DFunLike.coe (F := Module.Dual (𝓞 L) (𝓞 L ⊗[𝓞 K] E)) (E.isometryEquivBaseChangeDual (a ⊗ₜ f))
        (b ⊗ₜ x) =
      a * b * algebraMap (𝓞 K) (𝓞 L) (f x) :=
  E.metric.isometryEquivBaseChangeDual_tmul_tmul a b f x

end HermitianBundle

end TauCeti
