/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Curry
public import TauCeti.RingTheory.HochschildCohomology.Coboundary
import TauCeti.Data.Fin.Tuple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hochschild cochains with coefficients in the dual bimodule

Let $`A` be an algebra over a commutative semiring $`R` and $`N` an $`R`-module. The linear maps
$`\operatorname{Hom}_R(A, N)` form an $`A`-bimodule under $`(x \cdot f)(y) = f(y \cdot x)` and
$`(op x \cdot f)(y) = f(x \cdot y)`. For $`N = R` this is the algebraic dual $`A^*` with
$`(x \varphi x')(y) = \varphi(x' y x)`. Whenever $`N` is itself an $`A`-module,
$`\operatorname{Hom}_R(A, N)` also carries the pointwise action $`(x \cdot f) y = x \cdot f y`, so
the dual actions are scoped instances in {forward}`TauCeti.DualBimodule`, as for Mathlib's the
namespace TensorProduct.RightActions.

Currying the first argument ({name}`TauCeti.multilinearCurryFirstEquiv`) identifies the $`N`-valued
cochains in $`n + 1` arguments, the degree-$`n` cochains on which the Hochschild coboundary $`b` of
{module}`TauCeti.RingTheory.CyclicCohomology.Cochain` acts, with the
$`\operatorname{Hom}_R(A, N)`-valued cochains in $`n` arguments. Under this identification $`b` is
the coboundary $`\delta` with coefficients in the dual bimodule: the face multiplying $`a_0 a_1` is
the left action of $`a_1`, and the cyclic face $`(a_{n+1} a_0, a_1, \ldots, a_n)` is the right
action of $`a_{n+1}`. Thus the cochain complex underlying cyclic cohomology is the Hochschild
complex of $`A` with coefficients in its dual.

## Main results

* {forward}`TauCeti.hochschildBimoduleCoface_multilinearCurryFirstEquiv`: each coface with
  coefficients in the dual bimodule is the corresponding Hochschild coface of the uncurried cochain.
* {forward}`TauCeti.multilinearCurryFirstEquiv_hochschildCoboundary`: currying intertwines $`b` and
  $`\delta`.
* {forward}`TauCeti.hochschildCoboundary_multilinearCurryFirstEquiv_symm`: the same comparison read
  in the other direction.

## References

* A. Connes, _Noncommutative Geometry_, Chapter III, §1.
* J.-L. Loday, _Cyclic Homology_, §§1.5, 2.1.
-/

public section

open MulOpposite

namespace TauCeti

namespace DualBimodule

variable {R A N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid N]
  [Module R N]

/-- The left action $`(x \cdot f)(y) = f(y \cdot x)` of {lean}`A` on linear maps out of {lean}`A`.
-/
scoped instance instSMul : SMul A (A →ₗ[R] N) :=
  ⟨fun x f ↦ f ∘ₗ LinearMap.mulRight R x⟩

/-- The right action $`(op x \cdot f)(y) = f(x \cdot y)` of {lean}`A` on linear maps out of
{lean}`A`. -/
scoped instance instSMulOp : SMul Aᵐᵒᵖ (A →ₗ[R] N) :=
  ⟨fun x f ↦ f ∘ₗ LinearMap.mulLeft R x.unop⟩

/-- The left action of the dual bimodule precomposes with right multiplication. -/
@[simp]
theorem smul_linearMap_apply (x : A) (f : A →ₗ[R] N) (y : A) : (x • f) y = f (y * x) :=
  rfl

/-- The right action of the dual bimodule precomposes with left multiplication. -/
@[simp]
theorem op_smul_linearMap_apply (x : Aᵐᵒᵖ) (f : A →ₗ[R] N) (y : A) :
    (x • f) y = f (x.unop * y) :=
  rfl

/-- Linear maps out of {lean}`A` form a left {lean}`A`-module under
$`(x \cdot f)(y) = f(y \cdot x)`. -/
scoped instance instModule : Module A (A →ₗ[R] N) where
  one_smul f := LinearMap.ext fun y ↦ by simp
  mul_smul x x' f := LinearMap.ext fun y ↦ by simp [mul_assoc]
  smul_zero x := rfl
  smul_add x f g := rfl
  add_smul x x' f := LinearMap.ext fun y ↦ by simp [mul_add]
  zero_smul f := LinearMap.ext fun y ↦ by simp

/-- Linear maps out of {lean}`A` form a left $`A^{mop}`-module under
$`(op x \cdot f)(y) = f(x \cdot y)`. -/
scoped instance instModuleOp : Module Aᵐᵒᵖ (A →ₗ[R] N) where
  one_smul f := LinearMap.ext fun y ↦ by simp
  mul_smul x x' f := LinearMap.ext fun y ↦ by simp [mul_assoc]
  smul_zero x := rfl
  smul_add x f g := rfl
  add_smul x x' f := LinearMap.ext fun y ↦ by simp [add_mul]
  zero_smul f := LinearMap.ext fun y ↦ by simp

/-- The two actions of the dual bimodule commute. -/
scoped instance instSMulCommClass : SMulCommClass A Aᵐᵒᵖ (A →ₗ[R] N) :=
  ⟨fun x x' f ↦ LinearMap.ext fun y ↦ by simp [mul_assoc]⟩

/-- The left action of the dual bimodule is {lean}`R`-linear. -/
scoped instance instIsScalarTower : IsScalarTower R A (A →ₗ[R] N) :=
  ⟨fun r x f ↦ LinearMap.ext fun y ↦ by simp⟩

/-- The right action of the dual bimodule is {lean}`R`-linear. -/
scoped instance instIsScalarTowerOp : IsScalarTower R Aᵐᵒᵖ (A →ₗ[R] N) :=
  ⟨fun r x f ↦ LinearMap.ext fun y ↦ by simp⟩

end DualBimodule

open DualBimodule

variable {R A N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup N]
  [Module R N] {n : ℕ}

/-- Each coface with coefficients in the dual bimodule is the corresponding Hochschild coface of
the uncurried cochain. -/
theorem hochschildBimoduleCoface_multilinearCurryFirstEquiv (i : Fin (n + 2))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) (a : Fin (n + 1) → A) (x : A) :
    hochschildBimoduleCoface R A (A →ₗ[R] N) i
        (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ) a x =
      φ (hochschildFace i (Fin.cons x a)) := by
  induction i using Fin.cases with
  | zero =>
    rw [hochschildBimoduleCoface_zero_apply, smul_linearMap_apply,
      multilinearCurryFirstEquiv_apply_apply,
      ← Fin.castSucc_zero (n := n + 1), hochschildFace_castSucc, Fin.castSucc_zero (n := n + 1),
      Fin.contractNth_zero_cons]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildBimoduleCoface_last_apply, op_smul_linearMap_apply, unop_op,
        multilinearCurryFirstEquiv_apply_apply, hochschildFace_last, ← Fin.succ_last,
        Fin.cons_succ, Fin.cons_zero]
      simp only [Fin.init_def, Fin.cons_succ]
    | cast j =>
      rw [hochschildBimoduleCoface_castSucc_succ_apply, multilinearCurryFirstEquiv_apply_apply,
        Fin.succ_castSucc, hochschildFace_castSucc, ← Fin.succ_castSucc,
        Fin.contractNth_succ_cons]

/-- Under currying of the first argument, the Hochschild coboundary $`b` of {lean}`N`-valued
cochains is the Hochschild coboundary $`\delta` with coefficients in the dual bimodule
{lean}`A →ₗ[R] N`. -/
theorem multilinearCurryFirstEquiv_hochschildCoboundary
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) :
    multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) N
        (hochschildCoboundary R A N n φ) =
      hochschildBimoduleCoboundary R A (A →ₗ[R] N) n
        (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ) := by
  ext a x
  rw [multilinearCurryFirstEquiv_apply_apply, hochschildCoboundary_apply,
    hochschildBimoduleCoboundary_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, hochschildBimoduleCoface_multilinearCurryFirstEquiv]

/-- Uncurrying the first argument turns the Hochschild coboundary $`\delta` with coefficients in the
dual bimodule into the Hochschild coboundary $`b` of {lean}`N`-valued cochains. -/
theorem hochschildCoboundary_multilinearCurryFirstEquiv_symm
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (A →ₗ[R] N)) :
    hochschildCoboundary R A N n
        ((multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N).symm ψ) =
      (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) N).symm
        (hochschildBimoduleCoboundary R A (A →ₗ[R] N) n ψ) := by
  rw [LinearEquiv.eq_symm_apply, multilinearCurryFirstEquiv_hochschildCoboundary,
    LinearEquiv.apply_symm_apply]

end TauCeti
