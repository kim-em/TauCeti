/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of multiplicative-group points

The multiplicative group $`\mathbb{G}_m` over $`k` is represented here by the Laurent-polynomial
Hopf algebra $`k[T;T^{-1}]`. This file records the base-changed functor-of-points calculation: for a
$`k`-algebra $`K` and a commutative $`K`-algebra $`A`, the convolution group of $`K`-algebra maps
out of $`K \otimes_k k[T;T^{-1}]` is the unit group $`A^x`.

The equivalence first restricts a base-changed point along $`f \mapsto f (1 \otimes T)` using
{name (full := TauCeti.AlgHom.baseChangePointsMulEquiv)}`AlgHom.baseChangePointsMulEquiv`, then
applies the Laurent-polynomial calculation
{name (full := TauCeti.MultiplicativeGroup.pointsMulEquiv)}`MultiplicativeGroup.pointsMulEquiv`. The
characteristic lemmas give the values on $`1 \otimes T` and on the inverse map at pure tensors
$`s \otimes C(r) \cdot T(n)`.

This is the direct Laurent-polynomial $`\mathbb{G}_m` example, alongside the more general
diagonalizable and split-torus base-change APIs.

## Main declarations

* {forward}`TauCeti.MultiplicativeGroup.baseChangePointsMulEquiv`: base-changed $`\mathbb{G}_m`
  points are units of the value algebra.
* {forward}`TauCeti.MultiplicativeGroup.baseChangePointsMulEquiv_apply`: the equivalence reads a
  point on the base-changed coordinate $`1 \otimes T`.
* {forward}`TauCeti.MultiplicativeGroup.baseChangePointsMulEquiv_symm_apply_tmul_C_mul_T`: the
  inverse equivalence evaluates pure Laurent monomials $`s \otimes C(r) \cdot T(n)`.
## References

This reuses Tau Ceti's
{name (full := TauCeti.AlgHom.baseChangePointsMulEquiv)}`AlgHom.baseChangePointsMulEquiv` and
{name (full := TauCeti.MultiplicativeGroup.pointsMulEquiv)}`MultiplicativeGroup.pointsMulEquiv`,
which in turn build on Mathlib's tensor-product base-change adjunction and Laurent-polynomial Hopf
algebra structure.
-/

public section

open WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti

namespace MultiplicativeGroup

universe u v w

variable {k : Type u} {K : Type v} {A : Type w}
variable [CommSemiring k] [CommSemiring K] [CommSemiring A]
variable [Algebra k K] [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- The {lean}`A`-points of the base change {lean}`K ⊗[k] k[T;T⁻¹]` of the multiplicative group are
the unit group $`A^x`.

The source is the convolution group of {lean}`K`-algebra maps out of the base-changed Hopf algebra.
The target is the ordinary unit group of the value algebra. -/
noncomputable def baseChangePointsMulEquiv :
    WithConv (K ⊗[k] k[T;T⁻¹] →ₐ[K] A) ≃* Aˣ :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := k[T;T⁻¹]) (R := A)).symm.trans
    (pointsMulEquiv (R := k) (A := A))

/-- The base-changed multiplicative-group points equivalence reads a point by evaluating it
on the base-changed coordinate $`1 \otimes T`. -/
@[simp]
theorem baseChangePointsMulEquiv_apply
    (f : WithConv (K ⊗[k] k[T;T⁻¹] →ₐ[K] A)) :
    (baseChangePointsMulEquiv f : A) =
      f.ofConv (1 ⊗ₜ[k] LaurentPolynomial.T 1) := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, pointsMulEquiv_apply,
    laurentEvalEquiv_symm_apply, AlgHom.baseChangePointsMulEquiv_symm_apply]

/-- The inverse base-changed multiplicative-group points equivalence evaluates pure Laurent
monomials $`s \otimes C(r) \cdot T(n)` as scalar multiples of the corresponding power of the chosen
unit. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_apply_tmul_C_mul_T (u : Aˣ) (s : K) (r : k) (n : ℤ) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A)).symm u).ofConv
        (s ⊗ₜ[k] (LaurentPolynomial.C r * LaurentPolynomial.T n)) =
      s • (r • ((u ^ n : Aˣ) : A)) := by
  simp only [baseChangePointsMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    AlgHom.baseChangePointsMulEquiv_apply_tmul, pointsMulEquiv_symm_apply]
  simp [Algebra.smul_def]

/-- The inverse base-changed multiplicative-group points equivalence evaluates pure tensors
$`s \otimes T n` as scalar multiples of the corresponding power of the chosen unit. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_apply_tmul_T (u : Aˣ) (s : K) (n : ℤ) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A)).symm u).ofConv
        (s ⊗ₜ[k] LaurentPolynomial.T n) =
      s • ((u ^ n : Aˣ) : A) := by
  simpa using baseChangePointsMulEquiv_symm_apply_tmul_C_mul_T
    (k := k) (K := K) (A := A) u s (1 : k) n

/-- The inverse base-changed multiplicative-group points equivalence takes $`1 \otimes T` to the
chosen unit. -/
theorem baseChangePointsMulEquiv_symm_apply_T (u : Aˣ) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A)).symm u).ofConv
        (1 ⊗ₜ[k] LaurentPolynomial.T 1) =
      (u : A) := by
  rw [baseChangePointsMulEquiv_symm_apply_tmul_T]
  simp

end MultiplicativeGroup

end TauCeti
