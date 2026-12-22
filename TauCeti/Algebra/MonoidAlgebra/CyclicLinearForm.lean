/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.MonoidAlgebra.Basis
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Bilinear
import TauCeti.RingTheory.TraceFunctional.Radical
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic linear forms on a monoid algebra

A linear map $`T : R[M] \to N` over $`R`, for a type $`M` with a multiplication, satisfies
$`T(a \cdot b) = T(b \cdot a)` for all $`a, b` exactly when
$`g \mapsto T(\operatorname{single}(g, 1))` satisfies the same identity on $`M`. Linear extension
along the standard basis then identifies such maps with the functions $`\tau : M \to N` with
$`\tau(x \cdot y) = \tau(y \cdot x)`.

## Main results

* {forward}`LinearMap.forall_map_mul_comm_monoidAlgebra_iff`: cyclic symmetry of a linear map on
  $`R[M]` can be checked on the monoid elements.
* {forward}`MonoidAlgebra.cyclicLinearMapEquiv`: the bijection between cyclic linear maps on $`R[M]`
  and cyclic functions on $`M`, given by restriction and linear extension.
* {forward}`MonoidAlgebra.basis_constr_comp_lift`: for a monoid homomorphism $`\rho : M \to A` to an
  algebra and a linear map $`t` on $`A`, the linear extension of $`t \circ \rho` is $`t` after the
  induced algebra map.
* {forward}`MonoidAlgebra.basis_constr_comp_mul_comm`: this extension is cyclic if $`t` is cyclic.
* {forward}`MonoidAlgebra.basis_constr_trace`: the linear extension of the traces of a matrix
  representation of $`M` is the trace of the induced algebra map.

## References

* V. Lafforgue, _Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale_,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
-/

public section

noncomputable section

variable {R M N : Type*} [CommSemiring R] [Mul M] [AddCommMonoid N] [Module R N]

/-- *Cyclic symmetry of a linear map on a monoid algebra is checked on the monoid.* -/
theorem LinearMap.forall_map_mul_comm_monoidAlgebra_iff (T : MonoidAlgebra R M →ₗ[R] N) :
    (∀ a b : MonoidAlgebra R M, T (a * b) = T (b * a)) ↔
      ∀ x y : M, T (MonoidAlgebra.single (x * y) 1) = T (MonoidAlgebra.single (y * x) 1) := by
  refine ⟨fun h x y => ?_, fun h a b => ?_⟩
  · have := h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
    rwa [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one] at this
  · -- The bilinear map `(a, b) ↦ T (a * b)` is symmetric, because it is symmetric on the basis.
    let B := (LinearMap.mul R (MonoidAlgebra R M)).compr₂ T
    have hB : B = B.flip :=
      LinearMap.ext_basis (MonoidAlgebra.basis M R) (MonoidAlgebra.basis M R) fun x y ↦ by
        simpa [B, MonoidAlgebra.single_mul_single] using h x y
    simpa [B] using LinearMap.congr_fun₂ hB a b

namespace MonoidAlgebra

variable (R M N) in
/-- *Cyclic linear maps on a monoid algebra are the cyclic functions on the monoid.* Restriction
{lean}`fun (T : R[M] →ₗ[R] N) => fun (g : M) => T (single g 1)` and linear extension along the
standard basis are inverse bijections between the linear maps {lean}`R[M] →ₗ[R] N` with
$`T(a \cdot b) = T(b \cdot a)` and the functions $`\tau : M \to N` with
$`\tau(x \cdot y) = \tau(y \cdot x)`. -/
def cyclicLinearMapEquiv :
    {T : MonoidAlgebra R M →ₗ[R] N // ∀ a b, T (a * b) = T (b * a)} ≃
      {τ : M → N // ∀ x y, τ (x * y) = τ (y * x)} :=
  ((basis M R).constr R).symm.toEquiv.subtypeEquiv fun T =>
    T.forall_map_mul_comm_monoidAlgebra_iff.trans (by simp)

@[simp]
theorem cyclicLinearMapEquiv_apply_val (T : {T : MonoidAlgebra R M →ₗ[R] N //
    ∀ a b, T (a * b) = T (b * a)}) (g : M) :
    (cyclicLinearMapEquiv R M N T).val g = T.val (single g 1) := by
  simp [cyclicLinearMapEquiv]

/-- The inverse of {name}`cyclicLinearMapEquiv` is the linear extension along the standard basis. -/
@[simp]
theorem cyclicLinearMapEquiv_symm_apply_val (τ : {τ : M → N // ∀ x y, τ (x * y) = τ (y * x)}) :
    ((cyclicLinearMapEquiv R M N).symm τ).val = (basis M R).constr R τ.val :=
  (rfl)

section Lift

variable {M : Type*} [Monoid M] {A : Type*} [Semiring A] [Algebra R A]

/-- *Linear extension and the induced algebra map.* Let {lean}`ρ` be a monoid homomorphism from
{lean}`M` to an {lean}`R`-algebra {lean}`A`, and {lean}`t` a linear map on {lean}`A`. The linear
extension of {lean}`fun g => t (ρ g)` to $`R[M]` is {lean}`t` after the algebra map
{lean}`R[M] →ₐ[R] A` induced by {lean}`ρ`. -/
theorem basis_constr_comp_lift (ρ : M →* A) (t : A →ₗ[R] N) :
    (basis M R).constr R (fun g => t (ρ g)) = t ∘ₗ (lift R A M ρ).toLinearMap := by
  refine (basis M R).ext fun g => ?_
  rw [Module.Basis.constr_basis, basis_apply]
  simp

/-- If $`t(x \cdot y) = t(y \cdot x)` on {lean}`A`, the linear extension of {lean}`fun g => t (ρ g)`
to $`R[M]` is cyclic for each monoid homomorphism {lean}`ρ : M →* A`. -/
theorem basis_constr_comp_mul_comm (ρ : M →* A) {t : A →ₗ[R] N}
    (ht : ∀ x y, t (x * y) = t (y * x)) (a b : MonoidAlgebra R M) :
    (basis M R).constr R (fun g => t (ρ g)) (a * b) =
      (basis M R).constr R (fun g => t (ρ g)) (b * a) := by
  rw [basis_constr_comp_lift]
  exact t.comp_algHom_mul_comm ht (lift R A M ρ) a b

end Lift

section Trace

variable {M : Type*} [Monoid M]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- *The linear extension of the traces of a matrix representation* of {lean}`M` is the matrix trace
of the induced algebra map {lean}`R[M] →ₐ[R] Matrix n n R`. -/
theorem basis_constr_trace (ρ : M →* Matrix n n R) :
    (basis M R).constr R (fun g => (ρ g).trace) =
      Matrix.traceLinearMap n R R ∘ₗ (lift R (Matrix n n R) M ρ).toLinearMap := by
  simpa only [Matrix.traceLinearMap_apply] using
    basis_constr_comp_lift ρ (Matrix.traceLinearMap n R R)

end Trace

end MonoidAlgebra
