/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The left unit unitary $`B \otimes_B F \cong F`

Let $`(F, \varphi)` be a Hilbert $`A`-module with a left action $`\varphi`, a non-unital
$`\star`-algebra homomorphism over $`\mathbb{C}` from $`B` to the adjointable operators on $`F`, and
regard $`B` as a right Hilbert $`B`-module over itself ({name}`CStarModule.instMulOpposite`). The
map $`b \otimes y \mapsto \varphi b y` preserves inner products,
$`\langle b \otimes y, b' \otimes y'\rangle = \langle y, \varphi (b^* b') y'\rangle = \langle\varphi b y, \varphi b' y'\rangle`,
so it is an isometry of the interior tensor product $`B \otimes_B F` into $`F`. When the action is
nondegenerate, that is, the span of the $`\varphi b y` is dense in $`F`, it is onto, and
$`B \otimes_B F \cong F` as Hilbert $`A`-modules (Raeburn–Williams, Chapter 2). For the zero action,
$`B \otimes_B F` is the zero module, so nondegeneracy cannot be dropped.

## Main declarations

* {forward}`TauCeti.InteriorTensor.actionLift`: $`b \otimes y \mapsto \varphi b y` on the algebraic
  tensor product, with
  {forward (full := TauCeti.InteriorTensor.innerForm_eq_inner_actionLift)}`innerForm_eq_inner_actionLift`.
* {forward}`TauCeti.InteriorTensorProduct.leftUnitor`: for a nondegenerate action $`\varphi`
  ({name}`NonUnitalStarAlgHom.IsNondegenerateAction`), a
  {name (full := TauCeti.CStarModuleUnitary)}`CStarModuleUnitary` over $`A` from $`B \otimes_B F`
  to $`F`, with
  {forward (full := TauCeti.InteriorTensorProduct.leftUnitor_ofTensor)}`leftUnitor_ofTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.leftUnitor_tmul)}`leftUnitor_tmul` and
  {forward (full := TauCeti.InteriorTensorProduct.leftUnitor_symm_apply)}`leftUnitor_symm_apply`.
* {forward}`TauCeti.InteriorTensorProduct.subsingleton_zero`: for the zero action, $`B \otimes_B F`
  is zero.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

namespace InteriorTensor

/-- The map $`b \otimes y \mapsto \varphi b y` from the algebraic tensor product
$`B \otimes_{\mathbb{C}} F` to {lean}`F`. -/
noncomputable def actionLift (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) : B ⊗[ℂ] F →ₗ[ℂ] F :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun b y => φ b y)
    (fun b₁ b₂ y => by rw [map_add, add_apply])
    (fun c b y => by rw [map_smul, smul_apply])
    (fun b y₁ y₂ => map_add (φ b) y₁ y₂)
    (fun c b y => map_smul (φ b) c y)

omit [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem actionLift_tmul (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) (b : B) (y : F) :
    actionLift φ (b ⊗ₜ y) = φ b y := by
  simp [actionLift]

omit [StarOrderedRing A] in
/-- The form of $`B \otimes_B F` is the inner product of {lean}`F` transported along
$`b \otimes y \mapsto \varphi b y`:
$`\langle b \otimes y, b' \otimes y'\rangle = \langle y, \varphi (b^* b') y'\rangle = \langle\varphi b y, \varphi b' y'\rangle`.
-/
theorem innerForm_eq_inner_actionLift (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) (t t' : B ⊗[ℂ] F) :
    innerForm φ t t' = inner A (actionLift φ t) (actionLift φ t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, CStarModule.inner_add_left]
  | tmul b y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, CStarModule.inner_add_right]
    | tmul b' y' =>
      rw [innerForm_tmul_tmul, actionLift_tmul, actionLift_tmul,
        AdjointableMap.inner_map_apply_left]
      simp [AdjointableMap.mul_def, CStarModule.unop_inner_mulOpposite]

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

/-- $`b \otimes y \mapsto \varphi b y` on the algebraic interior tensor product, an isometry. -/
private noncomputable def preLeftUnitor (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) :
    Pre B φ →L[ℂ] F :=
  LinearMap.mkContinuous (actionLift φ ∘ₗ (Pre.linearEquivTensor B φ).toLinearMap) 1
    fun t => by
      rw [one_mul, PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A) t,
        Pre.inner_def, innerForm_eq_inner_actionLift,
        ← CStarModule.norm_eq_sqrt_norm_inner_self (A := A)]
      simp

variable [CompleteSpace F] (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- $`b \otimes y \mapsto \varphi b y` on $`B \otimes_B F`, as a continuous linear map. -/
private noncomputable def leftUnitorCLM : InteriorTensorProduct B φ →L[ℂ] F :=
  liftCLM (preLeftUnitor φ)

private theorem leftUnitorCLM_ofTensor (t : B ⊗[ℂ] F) :
    leftUnitorCLM φ (ofTensor B φ t) = actionLift φ t := by
  simp [leftUnitorCLM, preLeftUnitor]

private theorem inner_leftUnitorCLM (z w : InteriorTensorProduct B φ) :
    inner A (leftUnitorCLM φ z) (leftUnitorCLM φ w) = inner A z w := by
  refine induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun t => ?_
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun t' => ?_
  rw [leftUnitorCLM_ofTensor, leftUnitorCLM_ofTensor, inner_ofTensor_ofTensor,
    innerForm_eq_inner_actionLift]

private theorem leftUnitorCLM_surjective (hφ : φ.IsNondegenerateAction) :
    Function.Surjective (leftUnitorCLM φ) := by
  let i : InteriorTensorProduct B φ →ₗᵢ[ℂ] F := ⟨leftUnitorCLM φ, fun z =>
    (CStarModule.norm_eq_of_inner_self_eq (A := A) (inner_leftUnitorCLM φ z z).symm).symm⟩
  have hspan : Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) ≤
      LinearMap.range i.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨b, y⟩, rfl⟩
    exact ⟨ofTensor B φ (b ⊗ₜ y), by
      simp only [i, ContinuousLinearMap.coe_coe, leftUnitorCLM_ofTensor, actionLift_tmul]⟩
  exact i.surjective_of_denseRange <|
    (NonUnitalStarAlgHom.isNondegenerateAction_iff_dense.1 hφ).mono fun _ hy =>
      LinearMap.mem_range.1 (hspan hy)

/-- *The left unit unitary* $`B \otimes_B F \cong F`, $`b \otimes y \mapsto \varphi b y`, for a
nondegenerate left action {lean}`φ` of {lean}`B` on a Hilbert {lean}`A`-module {lean}`F`. -/
noncomputable def leftUnitor (hφ : φ.IsNondegenerateAction) :
    CStarModuleUnitary A (InteriorTensorProduct B φ) F :=
  CStarModuleUnitary.ofSurjective (leftUnitorCLM φ) (leftUnitorCLM_surjective φ hφ)
    (inner_leftUnitorCLM φ)

/-- On the algebraic tensor product, the left unit unitary is {name}`InteriorTensor.actionLift`. -/
@[simp] theorem leftUnitor_ofTensor (hφ : φ.IsNondegenerateAction) (t : B ⊗[ℂ] F) :
    leftUnitor φ hφ (ofTensor B φ t) = actionLift φ t := by
  rw [leftUnitor, CStarModuleUnitary.ofSurjective_apply, leftUnitorCLM_ofTensor]

@[simp] theorem leftUnitor_tmul (hφ : φ.IsNondegenerateAction) (b : B) (y : F) :
    leftUnitor φ hφ (tmul B φ b y) = φ b y := by
  rw [← ofTensor_tmul, leftUnitor_ofTensor, actionLift_tmul]

@[simp] theorem leftUnitor_symm_apply (hφ : φ.IsNondegenerateAction) (b : B) (y : F) :
    (leftUnitor φ hφ).symm (φ b y) = tmul B φ b y :=
  (leftUnitor φ hφ).symm_apply_eq.2 (leftUnitor_tmul φ hφ b y).symm

omit [CompleteSpace F] in
/-- For the zero action, $`B \otimes_B F` is the zero module: every inner product of elementary
tensors vanishes. So the left unit unitary needs nondegeneracy. -/
theorem subsingleton_zero : Subsingleton (InteriorTensorProduct B (0 : B →⋆ₙₐ[ℂ]
    AdjointableMap A F F)) :=
  subsingleton_of_forall_eq 0 fun z =>
    induction_on z (isClosed_eq continuous_id continuous_const) fun t => by
      rw [ofTensor_eq_zero_iff, innerForm_eq_inner_actionLift]
      have : actionLift (0 : B →⋆ₙₐ[ℂ] AdjointableMap A F F) = 0 :=
        TensorProduct.ext' fun _ _ => by simp
      simp [this]

end InteriorTensorProduct

end TauCeti
