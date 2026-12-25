/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Algebra.BigOperators.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Balanced tensor products with a finite free left module

Tensoring a right module $`M` with the free left module $`P \to A` on a finite set $`P` returns the
module $`P \to M` of $`M`-valued functions on $`P`: the identification sends $`m \otimes g` to
$`y \mapsto m \cdot g(y)`, and its inverse sends $`f` to $`\sum_x f(x) \otimes e_x` with $`e_x` the
coordinate functions. It is the finite specialization of
{forward_lean (ns := TauCeti.BalancedTensorProduct)}`finsuppScalarRight` through
{name}`Finsupp.linearEquivFunOnFinite`. For $`P` a point this is the unit identification
{name (scope := "TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit")}`TauCeti.BalancedTensorProduct.rid`.

Symmetrically, tensoring the free right module $`P \to A^{mop}` with a left module $`N` returns
$`P \to N`, through $`g \otimes n \mapsto (y \mapsto g(y) \cdot n)`.

For {forward (full := TauCeti.BalancedTensorProduct.piRight)}`piRight`, the ground-ring action on
$`A` only needs to be compatible with its right action on $`M`: the two actions on $`M` commute and
form a scalar tower, and an algebra structure on $`A` is not required.
{forward (full := TauCeti.BalancedTensorProduct.piLeft)}`piLeft` uses one, so that the ground ring
acts compatibly on $`A^{mop}`.

## Main definitions

* {forward}`TauCeti.BalancedTensorProduct.piRight`: the linear equivalence
  $`\operatorname{BalancedTensorProduct}(k, A, M, P \to A) \simeq_{k} (P \to M)`, with
  {forward (full := TauCeti.BalancedTensorProduct.piRight_tmul)}`piRight_tmul`,
  {forward (full := TauCeti.BalancedTensorProduct.piRight_tmul_single)}`piRight_tmul_single` and
  {forward (full := TauCeti.BalancedTensorProduct.piRight_symm_apply)}`piRight_symm_apply`.
* {forward}`TauCeti.BalancedTensorProduct.piLeft`: the linear equivalence
  $`\operatorname{BalancedTensorProduct}(k, A, P \to A^{mop}, N) \simeq_{k} (P \to N)`, natural in
  $`N` ({forward (full := TauCeti.BalancedTensorProduct.piLeft_lTensor)}`piLeft_lTensor` and
  {forward (full := TauCeti.BalancedTensorProduct.piLeft_symm_comp)}`piLeft_symm_comp`).

## References

* B. Keller, _Deriving DG categories_, Section 6.1.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable (k A : Type*) [CommRing k] [Ring A] [Module k A]
  (M : Type*) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  (P : Type*) [Fintype P]

variable [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]

open scoped Classical in
/-- *Tensoring a right module with a finite free left module gives the functions into it*:
$`m \otimes g \mapsto (y \mapsto m \cdot g(y))`, with inverse $`f \mapsto \sum_x f(x) \otimes e_x`.
This is
{name (scope := "TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit")}`TauCeti.BalancedTensorProduct.rid`
with a finite set of coordinates. -/
noncomputable def piRight : BalancedTensorProduct k A M (P → A) ≃ₗ[k] (P → M) :=
  (congr (LinearEquiv.refl k M) (Finsupp.linearEquivFunOnFinite k A P)
      (by intros; rfl) (by intros; rfl)).symm ≪≫ₗ
    finsuppScalarRight k A M P ≪≫ₗ Finsupp.linearEquivFunOnFinite k M P

open scoped Classical in
/-- {name}`piRight` is the finite specialization of {name}`finsuppScalarRight` through the
finite-support/function equivalences. -/
theorem piRight_eq_finsuppScalarRight :
    piRight k A M P =
      (congr (LinearEquiv.refl k M) (Finsupp.linearEquivFunOnFinite k A P)
        (by intros; rfl) (by intros; rfl)).symm ≪≫ₗ
        finsuppScalarRight k A M P ≪≫ₗ Finsupp.linearEquivFunOnFinite k M P := (rfl)

/-- A pure tensor $`m \otimes g` goes to the function $`y \mapsto m \cdot g y`. -/
@[simp]
theorem piRight_tmul (m : M) (g : P → A) :
    piRight k A M P (tmul k A m g) = fun y ↦ op (g y) • m := by
  ext y
  simp only [piRight, LinearEquiv.trans_apply]
  -- Reduce the identity equivalence in the equivariance proof when matching `congr`.
  erw [congr_symm_tmul]
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    Finsupp.linearEquivFunOnFinite_apply, finsuppScalarRight_tmul_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- A tensor with a coordinate function is the function supported at that coordinate.  Not a
{tactic}`simp` lemma: {name}`piRight_tmul` already normalizes its left-hand side. -/
theorem piRight_tmul_single [DecidableEq P] (x : P) (m : M) :
    piRight k A M P (tmul k A m (Pi.single x 1)) = Pi.single x m := by
  ext y
  simp +contextual [piRight_tmul, Pi.single_apply, apply_ite]

/-- The inverse of {name}`piRight` sends {lean}`f` to the sum $`\sum_x f(x) \otimes e_x` over the
coordinate functions. -/
@[simp]
theorem piRight_symm_apply [DecidableEq P] (f : P → M) :
    (piRight k A M P).symm f = ∑ x : P, tmul k A (f x) (Pi.single x 1) := by
  rw [LinearEquiv.symm_apply_eq, map_sum]
  simp only [piRight_tmul_single]
  exact (Finset.univ_sum_single f).symm

end TauCeti.BalancedTensorProduct

namespace TauCeti.BalancedTensorProduct

open MulOpposite

section Left

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
  (N : Type*) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  (P : Type*)

/-- The balanced bilinear map $`g \otimes n \mapsto (y \mapsto g(y) \cdot n)` underlying
{forward}`piLeft`. -/
private def piLeftBilinear : (P → Aᵐᵒᵖ) →ₗ[k] N →ₗ[k] (P → N) :=
  LinearMap.mk₂ k (fun g n y ↦ (g y).unop • n)
    (fun g g' n ↦ by ext y; simp [add_smul])
    (fun c g n ↦ by ext y; simp [smul_assoc])
    (fun g n n' ↦ by ext y; simp)
    (fun c g n ↦ by ext y; exact smul_comm (g y).unop c n)

private theorem piLeftBilinear_apply (g : P → Aᵐᵒᵖ) (n : N) (y : P) :
    piLeftBilinear k A N P g n y = (g y).unop • n :=
  (rfl)

private theorem piLeftBilinear_balanced (a : A) (g : P → Aᵐᵒᵖ) (n : N) :
    piLeftBilinear k A N P (op a • g) n = piLeftBilinear k A N P g (a • n) := by
  ext y
  simp [piLeftBilinear_apply, mul_smul]

variable [Fintype P]

open scoped Classical in
/-- *Tensoring a finite free right module with a left module gives the functions into it*:
$`g \otimes n \mapsto (y \mapsto g(y) \cdot n)`, with inverse $`f \mapsto \sum_x e_x \otimes f(x)`.
The free right {lean}`A`-module on {lean}`P` is $`P \to A^{mop}`, on which $`A^{mop}` acts by left
multiplication. For {lean}`P` a point this is the unit identification
{name (scope := "TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit")}`TauCeti.BalancedTensorProduct.lid`.
-/
noncomputable def piLeft : BalancedTensorProduct k A (P → Aᵐᵒᵖ) N ≃ₗ[k] (P → N) :=
  LinearEquiv.ofLinearMap
    (lift (piLeftBilinear k A N P) (piLeftBilinear_balanced k A N P))
    (∑ x : P, (mk k A (Pi.single x 1)).comp (LinearMap.proj x))
    (by
      ext f y
      simp [piLeftBilinear_apply, Pi.single_apply, apply_ite unop])
    (by
      apply hom_ext
      intro g n
      have h (x : P) : tmul k A (Pi.single x 1 : P → Aᵐᵒᵖ) ((g x).unop • n) =
          tmul k A (Pi.single x (g x) : P → Aᵐᵒᵖ) n := by
        rw [← balance, ← Pi.single_smul', smul_eq_mul, op_unop, mul_one]
      simp only [LinearMap.comp_apply, lift_tmul, LinearMap.sum_apply, LinearMap.proj_apply,
        mk_apply, piLeftBilinear_apply, h, ← sum_tmul, Finset.univ_sum_single, LinearMap.id_apply])

/-- A pure tensor $`g \otimes n` goes to the function $`y \mapsto g y \cdot n`. -/
@[simp]
theorem piLeft_tmul (g : P → Aᵐᵒᵖ) (n : N) :
    piLeft k A N P (tmul k A g n) = fun y ↦ (g y).unop • n := by
  ext y
  simp [piLeft, piLeftBilinear_apply]

/-- The inverse of {name}`piLeft` sends {lean}`f` to the sum $`\sum_x e_x \otimes f(x)` over the
coordinate functions. -/
@[simp]
theorem piLeft_symm_apply [DecidableEq P] (f : P → N) :
    (piLeft k A N P).symm f = ∑ x : P, tmul k A (Pi.single x 1 : P → Aᵐᵒᵖ) (f x) := by
  rw [LinearEquiv.symm_apply_eq, map_sum]
  ext y
  simp [Pi.single_apply, apply_ite unop]

variable {k A N P} in
/-- {name}`piLeft` is natural in the left module: an {lean}`A`-linear map {lean}`φ` acts on the
functions by postcomposition. -/
theorem piLeft_lTensor {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N']
    [IsScalarTower k A N'] (φ : N →ₗ[A] N') (x : BalancedTensorProduct k A (P → Aᵐᵒᵖ) N) :
    piLeft k A N' P (lTensor k (P → Aᵐᵒᵖ) φ x) = φ ∘ piLeft k A N P x := by
  induction x using induction_on with
  | ht g n => ext y; simp [lTensor_tmul]
  | ha x x' hx hx' => rw [map_add, map_add, hx, hx', map_add]; ext y; simp

variable {k A N P} in
/-- The inverse of {name}`piLeft` is natural in the left module: postcomposition of the functions
with an {lean}`A`-linear map {lean}`φ` corresponds to $`1 \otimes \varphi`. -/
theorem piLeft_symm_comp {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N']
    [IsScalarTower k A N'] (φ : N →ₗ[A] N') (v : P → N) :
    (piLeft k A N' P).symm (φ ∘ v) = lTensor k (P → Aᵐᵒᵖ) φ ((piLeft k A N P).symm v) := by
  rw [LinearEquiv.symm_apply_eq, piLeft_lTensor, LinearEquiv.apply_symm_apply]

end Left

end TauCeti.BalancedTensorProduct
