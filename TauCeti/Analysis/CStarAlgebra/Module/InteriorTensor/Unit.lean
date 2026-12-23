/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The right unit unitary $`E \otimes_B B \cong E`

Let $`E` be a right Hilbert $`B`-module and regard $`B` as a $`B`–$`B` correspondence: the right
Hilbert $`B`-module $`B` ({name}`CStarModule.instMulOpposite`) with left action by left
multiplication ({name}`TauCeti.AdjointableMap.mulLeftStarHom`). The interior tensor product
$`E \otimes_B B` is identified with $`E` by the module unitary $`x \otimes b \mapsto x b`
(Raeburn–Williams, Chapter 2). The map preserves inner products because
$`\langle x \otimes b, x' \otimes b'\rangle = b^* \langle x, x'\rangle b' = \langle x b, x' b'\rangle`,
and it is onto because the action of $`B` on $`E` is essential
({name}`CStarModule.tendsto_op_smul`).

## Main declarations

* {forward}`TauCeti.InteriorTensor.smulMap`: $`x \otimes b \mapsto x b` on the algebraic tensor
  product, with
  {forward (full := TauCeti.InteriorTensor.innerForm_eq_inner_smulMap)}`innerForm_eq_inner_smulMap`.
* {forward}`TauCeti.InteriorTensorProduct.unop_inner_tmul_tmul_mulLeftStarHom`: the inner product of
  elementary tensors in $`E \otimes_B B`,
  $`\langle x \otimes b, x' \otimes b'\rangle = b^* \langle x, x'\rangle b'`.
* {forward}`TauCeti.InteriorTensorProduct.rightUnitor`: for $`B` and $`E`, a
  {name}`TauCeti.CStarModuleUnitary` over $`B^{\mathrm{op}}` from $`E \otimes_B B` to $`E`, with
  {forward (full := TauCeti.InteriorTensorProduct.rightUnitor_ofTensor)}`rightUnitor_ofTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.rightUnitor_tmul)}`rightUnitor_tmul` and
  {forward (full := TauCeti.InteriorTensorProduct.rightUnitor_symm_op_smul)}`rightUnitor_symm_op_smul`.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct Filter Topology

namespace TauCeti

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

namespace InteriorTensor

variable (E) in
/-- The action map $`x \otimes b \mapsto x b` from the algebraic tensor product
$`E \otimes_{\mathbb{C}} B` to {lean}`E`. -/
noncomputable def smulMap : E ⊗[ℂ] B →ₗ[ℂ] E :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x b => op b • x)
    (fun x₁ x₂ b => by
      simpa only [CStarModule.smulCLM_apply] using
        (CStarModule.smulCLM (E := E) (op b)).map_add x₁ x₂)
    (fun c x b => by
      simpa only [CStarModule.smulCLM_apply] using
        (CStarModule.smulCLM (E := E) (op b)).map_smul c x)
    (fun x b₁ b₂ => by rw [op_add, CStarModule.add_smul])
    (fun c x b => by
      have := CStarModule.isScalarTower Bᵐᵒᵖ E
      rw [op_smul, smul_assoc])

@[simp] theorem smulMap_tmul (x : E) (b : B) : smulMap E (x ⊗ₜ b) = op b • x := by
  simp [smulMap]

/-- The form of $`E \otimes_B B` is the inner product of {lean}`E` transported along
$`x \otimes b \mapsto x b`:
$`\langle x \otimes b, x' \otimes b'\rangle = b^* \langle x, x'\rangle b' = \langle x b, x' b'\rangle`.
-/
theorem innerForm_eq_inner_smulMap (t t' : E ⊗[ℂ] B) :
    innerForm (AdjointableMap.mulLeftStarHom B) t t' =
      inner Bᵐᵒᵖ (smulMap E t) (smulMap E t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, CStarModule.inner_add_left]
  | tmul x b =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, CStarModule.inner_add_right]
    | tmul x' b' =>
      rw [smulMap_tmul, smulMap_tmul, CStarModule.inner_smul_left,
        CStarModule.inner_smul_right]
      apply unop_injective
      simp [mul_assoc]

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

/-- The inner product of elementary tensors in $`E \otimes_B B`:
$`\langle x \otimes b, x' \otimes b'\rangle = b^* \langle x, x'\rangle b'`. -/
theorem unop_inner_tmul_tmul_mulLeftStarHom (x x' : E) (b b' : B) :
    unop (inner Bᵐᵒᵖ (tmul E (AdjointableMap.mulLeftStarHom B) x b)
      (tmul E (AdjointableMap.mulLeftStarHom B) x' b')) = star b * unop (inner Bᵐᵒᵖ x x') * b' := by
  simp [mul_assoc]

/-- $`x \otimes b \mapsto x b` on the algebraic interior tensor product. -/
private noncomputable def preSMulMap : Pre E (AdjointableMap.mulLeftStarHom B) →ₗ[ℂ] E :=
  smulMap E ∘ₗ (Pre.linearEquivTensor E (AdjointableMap.mulLeftStarHom B)).toLinearMap

private theorem inner_preSMulMap (t t' : Pre E (AdjointableMap.mulLeftStarHom B)) :
    inner Bᵐᵒᵖ (preSMulMap t) (preSMulMap t') = inner Bᵐᵒᵖ t t' := by
  simp [preSMulMap, innerForm_eq_inner_smulMap]

/-- $`x \otimes b \mapsto x b` has dense range, since $`x e \to x` along an approximate unit $`e` of
{lean}`B`. -/
private theorem denseRange_preSMulMap : DenseRange (preSMulMap (B := B) (E := E)) := by
  intro x
  have hl := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  exact mem_closure_of_tendsto (CStarModule.tendsto_op_smul (fun b => hl.tendsto_mul_left b) x)
    (Eventually.of_forall fun e => ⟨Pre.ofTensor (x ⊗ₜ e), by simp [preSMulMap]⟩)

variable [CompleteSpace E]

variable (B E) in
/-- *The right unit unitary* $`E \otimes_B B \cong E`, $`x \otimes b \mapsto x b`, for a right
Hilbert {lean}`B`-module {lean}`E` and {lean}`B` the {lean}`B`–{lean}`B` correspondence given by
left multiplication. -/
noncomputable def rightUnitor :
    CStarModuleUnitary Bᵐᵒᵖ (InteriorTensorProduct E (AdjointableMap.mulLeftStarHom B)) E :=
  unitaryOfInner preSMulMap inner_preSMulMap denseRange_preSMulMap

/-- On the algebraic tensor product, the right unit unitary is the action map
{name}`TauCeti.InteriorTensor.smulMap`. -/
@[simp] theorem rightUnitor_ofTensor (t : E ⊗[ℂ] B) :
    rightUnitor B E (ofTensor E (AdjointableMap.mulLeftStarHom B) t) = smulMap E t := by
  simp [rightUnitor, preSMulMap]

/-- The right unit unitary sends $`x \otimes b` to $`x b`. -/
@[simp] theorem rightUnitor_tmul (x : E) (b : B) :
    rightUnitor B E (tmul E (AdjointableMap.mulLeftStarHom B) x b) = op b • x := by
  rw [← ofTensor_tmul, rightUnitor_ofTensor, smulMap_tmul]

/-- The inverse of the right unit unitary sends $`x b` to $`x \otimes b`. -/
theorem rightUnitor_symm_op_smul (x : E) (b : B) :
    (rightUnitor B E).symm (op b • x) = tmul E (AdjointableMap.mulLeftStarHom B) x b :=
  (rightUnitor B E).symm_apply_eq.2 (rightUnitor_tmul x b).symm

end InteriorTensorProduct

end TauCeti
