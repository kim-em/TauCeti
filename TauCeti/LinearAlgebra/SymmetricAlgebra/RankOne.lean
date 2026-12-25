/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial coordinates on the rank-one symmetric algebra

The symmetric algebra $`\operatorname{SymmetricAlgebra}(R, R)` of the free module of rank one is the
polynomial algebra $`R[X]` on the generator $`\iota R R 1`, and its tensor square is the bivariate
polynomial algebra $`R[X][Y]`, the left factor giving the variable $`X` and the right factor the
variable $`Y`. This is the univariate counterpart of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.SymmetricAlgebra.Basis")}`SymmetricAlgebra.equivMvPolynomial`,
which needs a basis and lands in {name}`MvPolynomial`.

## Main definitions

* {forward}`SymmetricAlgebra.equivPolynomial`: an $`R`-algebra isomorphism
  $`\operatorname{SymmetricAlgebra}(R, R) \simeq R[X]`, sending $`\iota R R 1` to $`X`.
* {forward}`SymmetricAlgebra.tensorEquivBivariate`: an $`R`-algebra isomorphism
  $`\operatorname{SymmetricAlgebra}(R, R) \otimes_R \operatorname{SymmetricAlgebra}(R, R) \simeq R[X][Y]`.

## Main results

* {forward}`SymmetricAlgebra.equivPolynomial_ι_one`: $`\iota R R 1` corresponds to $`X`.
* {forward}`SymmetricAlgebra.equivPolynomial_ι` sends $`\iota R R r` to $`C(r) \cdot X`.
* {forward}`SymmetricAlgebra.aeval_equivPolynomial` evaluates a polynomial at the image of the
  generator.
* {forward}`SymmetricAlgebra.equivPolynomial_symm_apply`: a polynomial $`f` corresponds to
  $`f(\iota R R 1)`.
* {forward}`SymmetricAlgebra.tensorEquivBivariate_tmul`: $`a \otimes b` corresponds to
  $`a(X) \cdot b(Y)`.
-/

public section

open Polynomial Polynomial.Bivariate TensorProduct

namespace SymmetricAlgebra

variable {R : Type*} [CommSemiring R]

/-- The rank-one symmetric algebra is the polynomial algebra on {lean}`ι R R 1`. -/
noncomputable def equivPolynomial : SymmetricAlgebra R R ≃ₐ[R] R[X] :=
  .ofAlgHom (lift (LinearMap.toSpanSingleton R R[X] X)) (aeval (ι R R 1))
    (by ext; simp) (by ext; simp)

/-- Under {name}`equivPolynomial`, a polynomial {lean}`f` corresponds to $`f(\iota R R 1)`. -/
theorem equivPolynomial_symm_apply (f : R[X]) :
    equivPolynomial.symm f = aeval (ι R R 1) f := by
  rw [equivPolynomial]
  rfl

/-- Under {name}`equivPolynomial`, the generator {lean}`ι R R 1` corresponds to {name}`X`. -/
theorem equivPolynomial_ι_one : equivPolynomial (ι R R 1) = X := by
  simp [equivPolynomial]

/-- The element corresponding to a scalar is the linear monomial with that coefficient. -/
@[simp]
theorem equivPolynomial_ι (r : R) : equivPolynomial (ι R R r) = C r * X := by
  calc
    _ = equivPolynomial (ι R R (r • (1 : R))) := by rw [smul_eq_mul, mul_one]
    _ = _ := by rw [map_smul, map_smul, equivPolynomial_ι_one, smul_eq_C_mul]

/-- An algebra map out of the rank-one symmetric algebra evaluates the corresponding
polynomial at the image of the generator. -/
theorem aeval_equivPolynomial {A : Type*} [Semiring A] [Algebra R A]
    (φ : SymmetricAlgebra R R →ₐ[R] A) (x : SymmetricAlgebra R R) :
    aeval (φ (ι R R 1)) (equivPolynomial x) = φ x := by
  rw [aeval_algHom_apply, ← equivPolynomial_symm_apply, AlgEquiv.symm_apply_apply]

/-- Evaluation at the image of the generator recovers the given map to the base semiring. -/
theorem eval_equivPolynomial (φ : SymmetricAlgebra R R →ₐ[R] R) (x : SymmetricAlgebra R R) :
    (equivPolynomial x).eval (φ (ι R R 1)) = φ x := by
  rw [← coe_aeval_eq_eval, aeval_equivPolynomial]

/-- Under {name}`equivPolynomial`, the variable {name}`X` corresponds to the generator
{lean}`ι R R 1`. -/
@[simp]
theorem equivPolynomial_symm_X : equivPolynomial.symm (X : R[X]) = ι R R 1 := by
  simp [equivPolynomial_symm_apply]

/-- The tensor square of the rank-one symmetric algebra is the bivariate polynomial algebra, the
left factor giving the variable {name}`X` and the right factor the variable $`Y`. -/
noncomputable def tensorEquivBivariate :
    SymmetricAlgebra R R ⊗[R] SymmetricAlgebra R R ≃ₐ[R] R[X][Y] :=
  (Algebra.TensorProduct.congr equivPolynomial equivPolynomial).trans
    (polyEquivTensor R R[X]).symm

/-- Under {name}`tensorEquivBivariate`, a pure tensor $`a \otimes b` corresponds to
$`a(X) \cdot b(Y)`. -/
@[simp]
theorem tensorEquivBivariate_tmul (a b : SymmetricAlgebra R R) :
    tensorEquivBivariate (a ⊗ₜ[R] b) = C (equivPolynomial a) * (equivPolynomial b).map C := by
  simp [tensorEquivBivariate, smul_eq_C_mul, ← Polynomial.algebraMap_eq]

end SymmetricAlgebra
