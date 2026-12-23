/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of the interior tensor product for bilinear maps

Let $`E \otimes_B F` be the interior tensor product
{name}`TauCeti.InteriorTensorProduct` (applied to $`E` and $`\varphi`) of a right
Hilbert $`B`-module $`E` and a Hilbert $`A`-module $`F` with left action $`\varphi`. A
complex-bilinear map $`f` from $`E` and $`F` to $`G` into a Banach space is _bounded in the interior
tensor seminorm_ with constant $`C` when
$`\left\|\sum_i f(x_i, y_i)\right\| \le C \left\|\sum_i x_i \otimes y_i\right\|_{E \otimes_B F}` for
every element $`\sum_i x_i \otimes y_i` of the algebraic tensor product. Such a map is automatically
balanced, $`f(x b, y) = f(x, \varphi(b)\, y)`, and it extends uniquely to a continuous linear map
from $`E \otimes_B F` to $`G` sending $`x \otimes y` to $`f(x, y)`, of norm at most $`C` when
$`0 \le C`. Conversely every continuous linear map out of $`E \otimes_B F` arises this way from its
values on elementary tensors.

## Main declarations

* {forward}`TauCeti.InteriorTensorProduct.lift` applied to $`f`, $`C` and a proof of the bound: the
  continuous extension of a bilinear map bounded in the interior tensor seminorm, with
  {forward (full := TauCeti.InteriorTensorProduct.lift_tmul)}`lift_tmul`,
  {forward (full := TauCeti.InteriorTensorProduct.lift_ofTensor)}`lift_ofTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.norm_lift_le)}`norm_lift_le` and the uniqueness
  statement {forward (full := TauCeti.InteriorTensorProduct.lift_unique)}`lift_unique`.
* {forward}`TauCeti.InteriorTensorProduct.map_op_smul_left_eq`: a bounded bilinear map is balanced.
* {forward}`TauCeti.InteriorTensorProduct.curry` of $`g`: the bilinear map
  $`(x, y) \mapsto g (x \otimes y)` of a continuous linear map $`g`, bounded with constant $`\|g\|`
  ({forward (full := TauCeti.InteriorTensorProduct.norm_tensorProductLift_curry_le)}`norm_tensorProductLift_curry_le`),
  and the inverse correspondences
  {forward (full := TauCeti.InteriorTensorProduct.lift_curry)}`lift_curry` ($`g` is recovered by
  {forward (full := TauCeti.InteriorTensorProduct.lift)}`lift`) and
  {forward (full := TauCeti.InteriorTensorProduct.curry_lift)}`curry_lift`.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti

namespace InteriorTensorProduct

open InteriorTensor

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- *Bounded bilinear maps are balanced.* A complex-bilinear map {lean}`f` bounded in the interior
tensor seminorm satisfies $`f(x b, y) = f(x, \varphi(b)\, y)`. -/
theorem map_op_smul_left_eq (f : E →ₗ[ℂ] F →ₗ[ℂ] G) {C : ℝ}
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖) (b : B) (x : E)
    (y : F) : f (op b • x) y = f x (φ b y) := by
  have h := hf ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y)
  simp only [map_sub, ofTensor_tmul, op_smul_tmul, sub_self, norm_zero, mul_zero,
    norm_le_zero_iff, TensorProduct.lift.tmul] at h
  exact sub_eq_zero.1 h

section Lift

variable [CompleteSpace G]

/-- *The universal property of the interior tensor product.* A complex-bilinear map
{lean}`f : E →ₗ[ℂ] F →ₗ[ℂ] G` into a Banach space with
$`\left\|\sum_i f(x_i, y_i)\right\| \le C \left\|\sum_i x_i \otimes y_i\right\|` extends to a
continuous linear map from $`E \otimes_B F` to $`G` sending $`x \otimes y` to $`f(x, y)`. -/
noncomputable def lift (f : E →ₗ[ℂ] F →ₗ[ℂ] G) (C : ℝ)
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖) :
    InteriorTensorProduct E φ →L[ℂ] G :=
  liftCLM <|
    (TensorProduct.lift f ∘ₗ (Pre.linearEquivTensor E φ).toLinearMap).mkContinuous C fun p ↦ by
      simpa [norm_ofTensor] using hf p.toTensor

variable (f : E →ₗ[ℂ] F →ₗ[ℂ] G) {C : ℝ}
  (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖)

/-- {name}`TauCeti.InteriorTensorProduct.lift` on the algebraic tensor product. -/
@[simp] theorem lift_ofTensor (t : E ⊗[ℂ] F) :
    lift f C hf (ofTensor E φ t) = TensorProduct.lift f t := by
  simp [lift]

/-- {name}`TauCeti.InteriorTensorProduct.lift` on elementary tensors: $`x \otimes y \mapsto f x y`.
-/
@[simp] theorem lift_tmul (x : E) (y : F) : lift f C hf (tmul E φ x y) = f x y := by
  rw [← ofTensor_tmul, lift_ofTensor, TensorProduct.lift.tmul]

/-- {lean}`TauCeti.InteriorTensorProduct.lift f C hf` is the only continuous linear map sending
$`x \otimes y` to $`f(x, y)`. -/
theorem lift_unique (g : InteriorTensorProduct E φ →L[ℂ] G)
    (hg : ∀ x y, g (tmul E φ x y) = f x y) : lift f C hf = g :=
  ext fun x y ↦ by rw [lift_tmul, hg]

/-- The extension has norm at most the bound {lean}`C`, provided $`0 \le C`. -/
theorem norm_lift_le (hC : 0 ≤ C) : ‖lift f C hf‖ ≤ C :=
  (norm_liftCLM _).trans_le (LinearMap.mkContinuous_norm_le _ hC _)

end Lift

section Curry

/-- The bilinear map $`(x, y) \mapsto g (x \otimes y)` of a continuous linear map out of
$`E \otimes_B F`.
-/
noncomputable def curry (g : InteriorTensorProduct E φ →L[ℂ] G) : E →ₗ[ℂ] F →ₗ[ℂ] G :=
  TensorProduct.curry (g.toLinearMap ∘ₗ ofTensor E φ)

@[simp] theorem curry_apply (g : InteriorTensorProduct E φ →L[ℂ] G) (x : E) (y : F) :
    curry g x y = g (tmul E φ x y) := by
  simp [curry]

/-- {lean}`TensorProduct.lift (curry g)` is {lean}`g` on the algebraic tensor product. -/
@[simp] theorem tensorProductLift_curry_apply (g : InteriorTensorProduct E φ →L[ℂ] G)
    (t : E ⊗[ℂ] F) : TensorProduct.lift (curry g) t = g (ofTensor E φ t) :=
  LinearMap.congr_fun (TensorProduct.lift_mk_compr₂ (g.toLinearMap ∘ₗ ofTensor E φ)) t

/-- The bilinear map of a continuous linear map {lean}`g` is bounded with constant $`\|g\|`. -/
theorem norm_tensorProductLift_curry_le (g : InteriorTensorProduct E φ →L[ℂ] G)
    (t : E ⊗[ℂ] F) : ‖TensorProduct.lift (curry g) t‖ ≤ ‖g‖ * ‖ofTensor E φ t‖ := by
  rw [tensorProductLift_curry_apply]
  exact g.le_opNorm _

/-- Every continuous linear map out of $`E \otimes_B F` is the extension of its bilinear map. -/
@[simp] theorem lift_curry [CompleteSpace G] (g : InteriorTensorProduct E φ →L[ℂ] G) {C : ℝ}
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift (curry g) t‖ ≤ C * ‖ofTensor E φ t‖) :
    lift (curry g) C hf = g :=
  lift_unique _ _ g fun _ _ ↦ (curry_apply g _ _).symm

/-- Every bounded bilinear map is the bilinear map of its extension. -/
@[simp] theorem curry_lift [CompleteSpace G] (f : E →ₗ[ℂ] F →ₗ[ℂ] G) {C : ℝ}
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖) :
    curry (lift f C hf) = f :=
  LinearMap.ext₂ fun x y ↦ by simp

end Curry

end InteriorTensorProduct

end TauCeti
