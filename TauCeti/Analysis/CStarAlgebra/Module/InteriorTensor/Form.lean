/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
public import TauCeti.Analysis.CStarAlgebra.Module.Gram
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The inner product on the algebraic interior tensor product

Let $`E` be a right Hilbert $`B`-module, written $`\operatorname{CStarModule}(B^{mop}, E)`, let $`F`
be a Hilbert C⋆-module over $`A`, written $`\operatorname{CStarModule}(A, F)` (for a right Hilbert
$`C`-module take $`A = C^{mop}`), and let $`\varphi`, a non-unital $`\star`-algebra homomorphism
over $`\mathbb{C}` from $`B` to the adjointable maps $`\operatorname{AdjointableMap}(A, F, F)`, be a
left action of $`B` on $`F` by adjointable operators, so that $`(F, \varphi)` is a $`B`–$`C`
correspondence. The interior tensor product $`E \otimes_B F` is built from the complex algebraic
tensor product $`E \otimes_{\mathbb{C}} F` with the $`A`-valued form

$`\langle x \otimes y, x' \otimes y'\rangle = \langle y, \varphi (\langle x, x'\rangle_B) y'\rangle_A`

(Raeburn–Williams, Chapter 2). This file constructs the form and proves that it is a
conjugate-symmetric positive $`A`-valued sesquilinear form: conjugate-linear in the first variable,
linear in the second, conjugate symmetric, and positive. Compatibility with a right $`A`-action is
not established in this file. Positivity is deduced from Gram-matrix positivity (Raeburn–Williams,
Lemma 2.65): for $`t = \sum_i x_i \otimes y_i` the Gram matrix $`(\langle x_i, x_j\rangle_B)` is
positive ({name}`CStarMatrix.gram_nonneg`), so it is $`R^{\star} R`, and then
$`\langle t, t\rangle = \sum_k \langle z_k, z_k\rangle_A` with $`z_k = \sum_j \varphi(R(k, j)) y_j`.
The form also satisfies the balancing identity
$`\langle x b \otimes y, t\rangle = \langle x \otimes \varphi b y, t\rangle`, so
$`x b \otimes y - x \otimes \varphi b y` is a null vector.

## Main declarations

* {forward}`TauCeti.InteriorTensor.innerForm` φ: the $`A`-valued form on
  $`E \otimes_{\mathbb{C}} F`, bundled as a sesquilinear map
  $`E \otimes_{\mathbb{C}} F \to_{\ell\star}^{\mathbb{C}} (E \otimes_{\mathbb{C}} F \to_{\ell}^{\mathbb{C}} A)`
  (conjugate-linear in the first argument, $`\mathbb{C}`-linear in the second),
  with {forward (full := TauCeti.InteriorTensor.innerForm_tmul_tmul)}`innerForm_tmul_tmul` and
  {forward (full := TauCeti.InteriorTensor.innerForm_sum_tmul_sum_tmul)}`innerForm_sum_tmul_sum_tmul`.
* {forward}`TauCeti.InteriorTensor.star_innerForm`: conjugate symmetry.
* {forward}`TauCeti.InteriorTensor.innerForm_self_nonneg`: positivity.
* {forward}`TauCeti.InteriorTensor.innerForm_smul_tmul_left`,
  {forward (full := TauCeti.InteriorTensor.innerForm_smul_tmul_right)}`innerForm_smul_tmul_right`,
  {forward (full := TauCeti.InteriorTensor.innerForm_smul_tmul_sub_tmul_apply_left)}`innerForm_smul_tmul_sub_tmul_apply_left`,
  {forward (full := TauCeti.InteriorTensor.innerForm_smul_tmul_sub_tmul_apply_right)}`innerForm_smul_tmul_sub_tmul_apply_right`:
  the balancing identity.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2 (Lemma 2.65 for positivity of Gram matrices).
-/

public section

open MulOpposite TensorProduct

namespace TauCeti.InteriorTensor

variable {A B E F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The form $`x' \otimes y' \mapsto \langle y, \varphi (\langle x, x'\rangle_B) y'\rangle_A` for
fixed {lean}`x` and {lean}`y`. -/
private noncomputable def rightLift (x : E) (y : F) : E ⊗[ℂ] F →ₗ[ℂ] A :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun x' y' => inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y'))
    (fun _ _ _ => by simp [CStarModule.inner_add_right])
    (fun _ _ _ => by simp [CStarModule.inner_smul_right_complex])
    (fun _ _ _ => by simp [CStarModule.inner_add_right])
    (fun _ _ _ => by simp [CStarModule.inner_smul_right_complex])

@[simp] private theorem rightLift_tmul (x x' : E) (y y' : F) :
    rightLift φ x y (x' ⊗ₜ y') = inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y') := by
  simp [rightLift]

private theorem rightLift_add_left (x₁ x₂ : E) (y : F) :
    rightLift φ (x₁ + x₂) y = rightLift φ x₁ y + rightLift φ x₂ y :=
  TensorProduct.ext' fun _ _ => by simp [CStarModule.inner_add_left, CStarModule.inner_add_right]

private theorem rightLift_smul_left (c : ℂ) (x : E) (y : F) :
    rightLift φ (c • x) y = star c • rightLift φ x y :=
  TensorProduct.ext' fun _ _ => by
    simp [CStarModule.inner_smul_left_complex, CStarModule.inner_smul_right_complex]

private theorem rightLift_add_right (x : E) (y₁ y₂ : F) :
    rightLift φ x (y₁ + y₂) = rightLift φ x y₁ + rightLift φ x y₂ :=
  TensorProduct.ext' fun _ _ => by simp [CStarModule.inner_add_left]

private theorem rightLift_smul_right (c : ℂ) (x : E) (y : F) :
    rightLift φ x (c • y) = star c • rightLift φ x y :=
  TensorProduct.ext' fun _ _ => by simp [CStarModule.inner_smul_left_complex]

/-- The conjugate-symmetric positive {lean}`A`-valued sesquilinear form
$`\langle x \otimes y, x' \otimes y'\rangle = \langle y, \varphi (\langle x, x'\rangle_B) y'\rangle_A`
on the algebraic tensor product $`E \otimes_{\mathbb{C}} F`, conjugate-linear in the first variable
and linear in the second. Compatibility with a right {lean}`A`-action is not established here. -/
noncomputable def innerForm : E ⊗[ℂ] F →ₗ⋆[ℂ] E ⊗[ℂ] F →ₗ[ℂ] A :=
  TensorProduct.lift <| LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (rightLift φ)
    (rightLift_add_left φ) (rightLift_smul_left φ) (rightLift_add_right φ)
    (rightLift_smul_right φ)

@[simp] theorem innerForm_tmul_tmul (x x' : E) (y y' : F) :
    innerForm φ (x ⊗ₜ y) (x' ⊗ₜ y') = inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y') := by
  simp [innerForm]

/-- The form on finite sums of elementary tensors:
$`\langle \sum_i x_i \otimes y_i, \sum_j x'_j \otimes y'_j\rangle = \sum_i \sum_j \langle y_i, \varphi(\langle x_i, x'_j\rangle_B) y'_j\rangle_A`.
-/
theorem innerForm_sum_tmul_sum_tmul {m n : Type*} [Fintype m] [Fintype n] (x : m → E) (y : m → F)
    (x' : n → E) (y' : n → F) :
    innerForm φ (∑ i, x i ⊗ₜ y i) (∑ j, x' j ⊗ₜ y' j) =
      ∑ i, ∑ j, inner A (y i) (φ (unop (inner Bᵐᵒᵖ (x i) (x' j))) (y' j)) := by
  simp only [map_sum, LinearMap.sum_apply, innerForm_tmul_tmul]
  exact Finset.sum_comm

/-- Conjugate symmetry $`\operatorname{star}\langle t, t'\rangle = \langle t', t\rangle`. -/
@[simp] theorem star_innerForm (t t' : E ⊗[ℂ] F) : star (innerForm φ t t') = innerForm φ t' t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, star_add, h₁, h₂, map_add]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, star_add, h₁, h₂, map_add, LinearMap.add_apply]
    | tmul x' y' =>
      -- `← unop_star` turns `star (unop ⟨x, x'⟩)` back into `unop ⟨x', x⟩` via `star_inner`.
      simp [CStarModule.star_inner, AdjointableMap.inner_map_apply_left, ← unop_star]

variable [StarOrderedRing A] [StarOrderedRing B] in
/-- Positivity of the interior tensor product form, deduced from Gram-matrix positivity
(Raeburn–Williams, Lemma 2.65). -/
theorem innerForm_self_nonneg (t : E ⊗[ℂ] F) : 0 ≤ innerForm φ t t := by
  obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CStarMatrix.gram_nonneg (A := B) x)
  have hG (i j : Fin n) : unop (inner Bᵐᵒᵖ (x i) (x j)) = ∑ k, star (R k i) * R k j := by
    rw [← CStarMatrix.gram_apply, hR, CStarMatrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [CStarMatrix.star_apply]
  have h : innerForm φ (∑ i, x i ⊗ₜ y i) (∑ j, x j ⊗ₜ y j) =
      ∑ k, inner A (∑ i, φ (R k i) (y i)) (∑ j, φ (R k j) (y j)) := by
    rw [innerForm_sum_tmul_sum_tmul]
    simp_rw [hG, map_sum, sum_apply, CStarModule.inner_sum_left, CStarModule.inner_sum_right,
      map_mul, mul_apply_eq_comp]
    simp_rw [← AdjointableMap.inner_map_apply_left]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => CStarModule.inner_self_nonneg

/-- The balancing identity in the first variable:
$`\langle x b \otimes y, t\rangle = \langle x \otimes \varphi b y, t\rangle`. -/
theorem innerForm_smul_tmul_left (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ ((op b • x) ⊗ₜ y) t = innerForm φ (x ⊗ₜ φ b y) t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul x' y' =>
    simp [CStarModule.inner_smul_left, mul_apply_eq_comp, AdjointableMap.inner_map_apply_left]

/-- The balancing identity: $`x b \otimes y - x \otimes \varphi b y` is orthogonal to every vector,
in particular it is a null vector of the form. -/
theorem innerForm_smul_tmul_sub_tmul_apply_left (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y) t = 0 := by
  rw [map_sub, LinearMap.sub_apply, innerForm_smul_tmul_left, sub_self]

/-- The balancing identity in the second variable:
$`\langle t, x b \otimes y\rangle = \langle t, x \otimes \varphi b y\rangle`. -/
theorem innerForm_smul_tmul_right (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ t ((op b • x) ⊗ₜ y) = innerForm φ t (x ⊗ₜ φ b y) := by
  rw [← star_innerForm, innerForm_smul_tmul_left, star_innerForm]

/-- The balancing identity in the second variable: $`x b \otimes y - x \otimes \varphi b y` is
orthogonal to every vector. -/
theorem innerForm_smul_tmul_sub_tmul_apply_right (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ t ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y) = 0 := by
  rw [← star_innerForm, innerForm_smul_tmul_sub_tmul_apply_left, star_zero]

end TauCeti.InteriorTensor
