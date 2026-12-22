/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# An abelian group with an automorphism, as a Laurent module

A module over $`\mathbb{Z}[T,T^{-1}]` is the same thing as an abelian group together with an
automorphism, the action of $`T`. For an additive automorphism $`\sigma` of an abelian group $`G`,
the type $`\operatorname{LaurentAEval}(\sigma)` ({forward}`TauCeti.LaurentAEval`) is $`G` with the
$`\mathbb{Z}[T,T^{-1}]`-module structure in which $`T` acts by $`\sigma`. It is the Laurent
counterpart of Mathlib's
{name (scope := "Mathlib.Algebra.Polynomial.Module.AEval")}`Module.AEval'`, which turns a single
endomorphism into a module over the polynomial ring; here the endomorphism is invertible, so
$`T^{-1}` acts too.

The action is evaluation {name}`TauCeti.laurentEval` of a Laurent polynomial at $`\sigma`, viewed as
a unit of the endomorphism ring of $`G`. Its defining property is
{forward}`TauCeti.LaurentAEval.T_smul_of`: $`T^n` acts by $`n \cdot \sigma`, the $`n`-th power of
$`\sigma` in the additive group $`\operatorname{AddAut}(G)`, whose addition is composition.

The universal property {forward}`TauCeti.LaurentAEval.liftEquiv` identifies the
$`\mathbb{Z}[T,T^{-1}]`-linear maps out of $`\operatorname{LaurentAEval}(\sigma)` into a
$`\mathbb{Z}[T,T^{-1}]`-module $`N` with the additive maps $`f` from $`G` to $`N` satisfying
$`f(\sigma(x)) = T \cdot f(x)`.

Graded exact and graded triangulated $`K_0` become modules over $`\mathbb{Z}[q,q^{-1}]` in this way,
{name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Basic")}`TauCeti.LaurentK0` and
{name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Triangulated")}`TauCeti.LaurentTriangulatedK0`,
with $`\sigma` the automorphism induced by the grading shift.

## Main definitions

* {forward}`TauCeti.LaurentAEval`: the group $`G` as a {lean}`LaurentPolynomial ℤ`-module, with $`T`
  acting by $`\sigma`.
* {forward}`TauCeti.LaurentAEval.of`: the additive equivalence
  $`G \simeq_{+} \operatorname{LaurentAEval}(\sigma)`.
* {forward}`TauCeti.LaurentAEval.lift`: the {lean}`LaurentPolynomial ℤ`-linear map induced by an
  additive map turning $`\sigma` into multiplication by $`T`.
* {forward}`TauCeti.LaurentAEval.liftEquiv`: the universal property.

## Main results

* {forward}`TauCeti.LaurentAEval.T_smul_of`: $`T^n \cdot x = (n \cdot \sigma) x`, with the
  generating cases {forward}`TauCeti.LaurentAEval.T_one_smul_of` and
  {forward}`TauCeti.LaurentAEval.T_neg_one_smul_of`.
* {forward}`TauCeti.LaurentAEval.hom_ext`: a {lean}`LaurentPolynomial ℤ`-linear map out of
  $`\operatorname{LaurentAEval}(\sigma)` is determined by the underlying additive map out of $`G`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {G : Type*} [AddCommGroup G]

/-- *An abelian group with an automorphism, as a {lean}`ℤ[T;T⁻¹]`-module.* This is a copy of
{lean}`G`, and the Laurent variable {name}`T` acts by the automorphism {lean}`σ`. Use
{forward}`TauCeti.LaurentAEval.of` to move elements of {lean}`G` into it. -/
structure LaurentAEval (σ : AddAut G) where
  /-- An element of {lean}`G`, viewed in {lean}`TauCeti.LaurentAEval σ`; prefer
  {forward}`TauCeti.LaurentAEval.of`. -/
  mk ::
  /-- The underlying element of {lean}`G`; prefer {lean}`(TauCeti.LaurentAEval.of σ).symm`. -/
  val : G

namespace LaurentAEval

variable (σ : AddAut G)

instance : AddCommGroup (LaurentAEval σ) :=
  Equiv.addCommGroup ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

/-- The identification of {lean}`G` with the underlying group of {lean}`TauCeti.LaurentAEval σ`. -/
def of : G ≃+ LaurentAEval σ where
  toFun := mk
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The automorphism {lean}`σ` as a unit of the endomorphism ring of {lean}`TauCeti.LaurentAEval σ`.
-/
private noncomputable def unit : (Module.End ℤ (LaurentAEval σ))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    ((of σ).symm.trans (σ.trans (of σ))).toIntLinearEquiv

/-- *{lean}`ℤ[T;T⁻¹]` acts on {lean}`TauCeti.LaurentAEval σ`* by evaluating a Laurent polynomial at
{lean}`σ`. -/
noncomputable instance : Module (LaurentPolynomial ℤ) (LaurentAEval σ) :=
  Module.compHom (LaurentAEval σ)
    (laurentEval (LinearMap.GeneralLinearGroup.ofLinearEquiv
      ((of σ).symm.trans (σ.trans (of σ))).toIntLinearEquiv)).toRingHom

private lemma smul_def (p : LaurentPolynomial ℤ) (x : LaurentAEval σ) :
    p • x = laurentEval (unit σ) p x :=
  (rfl)

private lemma unit_zpow_apply (n : ℤ) (x : G) :
    ((unit σ ^ n : (Module.End ℤ (LaurentAEval σ))ˣ) : Module.End ℤ (LaurentAEval σ)) (of σ x) =
      of σ ((n • σ) x) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
      rw [zpow_add_one, Units.val_mul, mul_apply_eq_comp, add_zsmul, one_zsmul,
        AddAut.add_apply]
      exact ih (σ x)
  | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, mul_apply_eq_comp, sub_zsmul, one_zsmul,
        AddAut.add_apply, AddAut.neg_apply]
      exact ih (σ.symm x)

/-- *$`T^n` acts by the {lean}`n`-th power of {lean}`σ`.* This is the defining property of the
module structure, and it determines it. -/
@[simp]
theorem T_smul_of (n : ℤ) (x : G) :
    (T n : LaurentPolynomial ℤ) • of σ x = of σ ((n • σ) x) := by
  rw [smul_def, laurentEval_T, unit_zpow_apply]

/-- *{name}`T` acts by {lean}`σ`.* -/
theorem T_one_smul_of (x : G) : (T 1 : LaurentPolynomial ℤ) • of σ x = of σ (σ x) := by
  simp

/-- *$`T^{-1}` acts by the inverse of {lean}`σ`.* -/
theorem T_neg_one_smul_of (x : G) :
    (T (-1) : LaurentPolynomial ℤ) • of σ x = of σ (σ.symm x) := by
  simp

variable {σ} {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]

/-- *A {lean}`ℤ[T;T⁻¹]`-linear map out of {lean}`TauCeti.LaurentAEval σ` is determined by the
underlying additive map out of {lean}`G`.* -/
theorem hom_ext {f g : LaurentAEval σ →ₗ[LaurentPolynomial ℤ] N}
    (h : f.toAddMonoidHom.comp (of σ).toAddMonoidHom =
      g.toAddMonoidHom.comp (of σ).toAddMonoidHom) :
    f = g :=
  LinearMap.ext fun x => by simpa using DFunLike.congr_fun h ((of σ).symm x)

/-- *The {lean}`ℤ[T;T⁻¹]`-linear map induced by an additive map turning {lean}`σ` into
multiplication by {name}`T`.* -/
noncomputable def lift (f : G →+ N) (hf : ∀ x, f (σ x) = (T 1 : LaurentPolynomial ℤ) • f x) :
    LaurentAEval σ →ₗ[LaurentPolynomial ℤ] N where
  toFun x := f ((of σ).symm x)
  map_add' x y := by simp
  map_smul' p x := by
    let g : LaurentAEval σ →ₗ[ℤ] N := (f.comp (of σ).symm.toAddMonoidHom).toIntLinearMap
    have hg : ∀ y, g ((T 1 : LaurentPolynomial ℤ) • y) =
        ((genericUnit ℤ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) • g y := fun y => by
      obtain ⟨z, rfl⟩ := (of σ).surjective y
      simpa [g, genericUnit_val] using hf z
    have hid : laurentEval (genericUnit ℤ) = AlgHom.id ℤ (LaurentPolynomial ℤ) :=
      (laurentEval_unique _ _ (by simp [genericUnit_val])).symm
    simpa [g, hid] using map_smul_eq_laurentEval_smul (genericUnit ℤ) g hg p x

@[simp]
lemma lift_of (f : G →+ N) (hf : ∀ x, f (σ x) = (T 1 : LaurentPolynomial ℤ) • f x) (x : G) :
    lift f hf (of σ x) = f x :=
  congrArg f ((of σ).symm_apply_apply x)

variable (σ N) in
/-- *The universal property of {lean}`TauCeti.LaurentAEval σ`*: its {lean}`ℤ[T;T⁻¹]`-linear maps to
{lean}`N` are the additive maps out of {lean}`G` which turn {lean}`σ` into multiplication by
{name}`T`. -/
noncomputable def liftEquiv :
    {f : G →+ N // ∀ x, f (σ x) = (T 1 : LaurentPolynomial ℤ) • f x} ≃
      (LaurentAEval σ →ₗ[LaurentPolynomial ℤ] N) where
  toFun f := lift f.val f.property
  invFun g := ⟨g.toAddMonoidHom.comp (of σ).toAddMonoidHom, fun x => by
    simpa using map_smul g (T 1 : LaurentPolynomial ℤ) (of σ x)⟩
  left_inv f := Subtype.ext <| AddMonoidHom.ext fun x => by simp
  right_inv g := hom_ext <| AddMonoidHom.ext fun x => by simp

@[simp]
lemma liftEquiv_apply (f : {f : G →+ N // ∀ x, f (σ x) = (T 1 : LaurentPolynomial ℤ) • f x}) :
    liftEquiv σ N f = lift f.val f.property :=
  (rfl)

@[simp]
lemma liftEquiv_symm_apply_coe (g : LaurentAEval σ →ₗ[LaurentPolynomial ℤ] N) :
    ((liftEquiv σ N).symm g : G →+ N) = g.toAddMonoidHom.comp (of σ).toAddMonoidHom :=
  (rfl)

end LaurentAEval

end TauCeti
