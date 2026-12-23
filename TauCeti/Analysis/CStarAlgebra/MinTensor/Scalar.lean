/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# The minimal tensor product with $`\mathbb{C}`

The maps {forward}`TauCeti.MinTensorProduct.lidCLM`, $`\mathbb{C} \otimes\min B \to B`,
$`z \otimes b \mapsto z \cdot b`, and {forward}`TauCeti.MinTensorProduct.ridCLM`,
$`A \otimes\min \mathbb{C} \to A`, $`a \otimes z \mapsto z \cdot a`, which absorb the scalar factor,
are isometric ({forward}`TauCeti.MinTensorProduct.norm_lidCLM_apply`,
{forward}`TauCeti.MinTensorProduct.norm_ridCLM_apply`), since every element of
$`\mathbb{C} \otimes_{\mathbb{C}} B` is an elementary tensor $`1 \otimes b` and the minimal norm is
a cross norm. The map {forward (full := TauCeti.MinTensorProduct.ridCLM)}`ridCLM` is
{forward (full := TauCeti.MinTensorProduct.lidCLM)}`lidCLM` after the flip
$`A \otimes\min \mathbb{C} \simeq \mathbb{C} \otimes\min A`.

## Main declarations

* {forward}`TauCeti.MinTensorProduct.lidCLM`, {forward}`TauCeti.MinTensorProduct.ridCLM`: the maps
  absorbing the scalar factor on the left and on the right.

## Main statements

* {forward}`TauCeti.MinTensorProduct.norm_lidCLM_apply`,
  {forward}`TauCeti.MinTensorProduct.norm_ridCLM_apply`: these maps are isometric.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every element of $`\mathbb{C} \otimes_{\mathbb{C}} B` is $`1 \otimes b`, so its minimal norm is
the norm of $`b`. -/
private theorem norm_lid_eq (x : ℂ ⊗[ℂ] B) :
    ‖TensorProduct.lid ℂ B x‖ = minCStarTensorNorm ℂ B x := by
  have hx : x = 1 ⊗ₜ TensorProduct.lid ℂ B x := by
    rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
  conv_rhs => rw [hx]
  rw [minCStarTensorNorm_apply, minTensorNorm_tmul, norm_one, one_mul]

variable (B) in
/-- The map $`\mathbb{C} \otimes\min B \to B`, $`z \otimes b \mapsto z \cdot b`; it is isometric
({forward}`TauCeti.MinTensorProduct.norm_lidCLM_apply`). -/
def lidCLM : MinTensorProduct ℂ B →L[ℂ] B :=
  extendLinear _ (TensorProduct.lid ℂ B).toLinearMap

/-- On $`\mathbb{C} \otimes_{\mathbb{C}} B`, {name}`lidCLM` is {name}`TensorProduct.lid`. -/
@[simp]
theorem lidCLM_of (x : ℂ ⊗[ℂ] B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) x) = TensorProduct.lid ℂ B x :=
  extendLinear_of (c := 1) (fun x ↦ by simp [norm_lid_eq]) x

/-- {name}`lidCLM` sends $`z \otimes b` to $`z \cdot b`. -/
theorem lidCLM_of_tmul (z : ℂ) (b : B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) (z ⊗ₜ b)) = z • b := by
  rw [lidCLM_of, TensorProduct.lid_tmul]

/-- $`\mathbb{C} \otimes\min B \to B` is isometric. -/
@[simp]
theorem norm_lidCLM_apply (u : MinTensorProduct ℂ B) : ‖lidCLM B u‖ = ‖u‖ := by
  induction u using CStarTensorProduct.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (lidCLM B).continuous) continuous_norm
  | ih x => rw [lidCLM_of, norm_of, norm_lid_eq]

/-- {name}`lidCLM` is a contraction. -/
theorem norm_lidCLM_le : ‖lidCLM B‖ ≤ 1 :=
  (lidCLM B).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_lidCLM_apply, one_mul]

variable (A) in
/-- The map $`A \otimes\min \mathbb{C} \to A`, $`a \otimes z \mapsto z \cdot a`:
{name}`TauCeti.MinTensorProduct.lidCLM` after the flip
$`A \otimes\min \mathbb{C} \to \mathbb{C} \otimes\min A`. It is isometric
({forward}`TauCeti.MinTensorProduct.norm_ridCLM_apply`). -/
def ridCLM : MinTensorProduct A ℂ →L[ℂ] A :=
  (lidCLM A).comp (commHom (minCStarTensorNorm_comm (A := A) (B := ℂ))).toContinuousLinearMap

/-- On $`A \otimes_{\mathbb{C}} \mathbb{C}`, {name}`ridCLM` is {name}`TensorProduct.rid`. -/
@[simp]
theorem ridCLM_of (x : A ⊗[ℂ] ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) x) = TensorProduct.rid ℂ A x := by
  simp [ridCLM]

/-- {name}`ridCLM` sends $`a \otimes z` to $`z \cdot a`. -/
theorem ridCLM_of_tmul (a : A) (z : ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) (a ⊗ₜ z)) = z • a := by
  rw [ridCLM_of, TensorProduct.rid_tmul]

/-- $`A \otimes\min \mathbb{C} \to A` is isometric. -/
@[simp]
theorem norm_ridCLM_apply (u : MinTensorProduct A ℂ) : ‖ridCLM A u‖ = ‖u‖ := by
  simp [ridCLM]

/-- {name}`ridCLM` is a contraction. -/
theorem norm_ridCLM_le : ‖ridCLM A‖ ≤ 1 :=
  (ridCLM A).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_ridCLM_apply, one_mul]

end MinTensorProduct

end TauCeti
