/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Inductions
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomials evaluated at $`\varepsilon`

Since $`\varepsilon^2 = 0`, evaluating a polynomial $`p` at the dual-number unit $`\varepsilon`
keeps only its first two coefficients: the classical part of $`p(\varepsilon)` is the constant
coefficient of $`p` and its infinitesimal part is the linear coefficient. More generally, over a
commutative algebra $`A`, evaluating at $`a + \varepsilon` gives $`p(a) + \varepsilon p'(a)`.

Evaluation at $`\varepsilon` kills $`X^2`, and over a commutative ring it identifies the quotient
$`R[X] / (X^2)` with the dual numbers, the class of $`X` going to $`\varepsilon`. Rings presented as
such quotients, such as the truncated polynomial ring $`k[t] / (t^2)` of the cusp $`k[t^2, t^3]`,
thereby inherit the API of $`R[\varepsilon]`.

## Main definitions

* {forward}`TauCeti.dualNumberPolynomialQuotientAlgEquiv`: the $`R`-algebra isomorphism
  $`R[X] / (X^2) \simeq_{R\text{-alg}} R[\varepsilon]` induced by evaluation at $`\varepsilon`.

## Main results

* {forward}`TauCeti.isMulCommutative_units_polynomialQuotientSpanXSq`: the units of $`R[X] / (X^2)`
  commute, so every subgroup of them is normal.
-/

public section

open Polynomial

namespace DualNumber

section Eval

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]

/-- A polynomial evaluated at $`\varepsilon` is its constant coefficient plus its linear coefficient
times $`\varepsilon`. -/
theorem aeval_eps (p : R[X]) :
    aeval (eps : DualNumber B) p =
      TrivSqZeroExt.inl (algebraMap R B (p.coeff 0)) +
        TrivSqZeroExt.inr (algebraMap R B (p.coeff 1)) := by
  conv_lhs => rw [← divX_mul_X_add p, ← divX_mul_X_add p.divX]
  simp only [map_add, map_mul, aeval_X, aeval_C, add_mul, mul_assoc, eps_mul_eps, mul_zero,
    zero_add, coeff_divX]
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The classical part of a polynomial evaluated at $`\varepsilon` is its constant coefficient. -/
@[simp]
theorem fst_aeval_eps (p : R[X]) :
    (aeval (eps : DualNumber B) p).fst = algebraMap R B (p.coeff 0) := by
  simp [aeval_eps]

/-- The infinitesimal part of a polynomial evaluated at $`\varepsilon` is its linear coefficient. -/
@[simp]
theorem snd_aeval_eps (p : R[X]) :
    (aeval (eps : DualNumber B) p).snd = algebraMap R B (p.coeff 1) := by
  simp [aeval_eps, Algebra.algebraMap_eq_smul_one]

/-- A polynomial evaluated at $`a + \varepsilon` is $`p(a) + \varepsilon p'(a)`. -/
theorem aeval_inl_add_eps {A : Type*} [CommRing A] [Algebra R A] (a : A) (p : R[X]) :
    aeval (TrivSqZeroExt.inl a + eps : DualNumber A) p =
      TrivSqZeroExt.inl (aeval a p) + TrivSqZeroExt.inr (aeval a (derivative p)) := by
  rw [aeval_add_of_sq_eq_zero p _ _ eps_pow_two, ← TrivSqZeroExt.inlAlgHom_apply R A A,
    aeval_algHom_apply, aeval_algHom_apply]
  simp [TrivSqZeroExt.inl_mul_eq_smul, inr_eq_smul_eps]

/-- The classical part of a polynomial evaluated at $`a + \varepsilon` is $`p(a)`. -/
@[simp]
theorem fst_aeval_inl_add_eps {A : Type*} [CommRing A] [Algebra R A] (a : A) (p : R[X]) :
    (aeval (TrivSqZeroExt.inl a + eps : DualNumber A) p).fst = aeval a p := by
  simp [aeval_inl_add_eps]

/-- The infinitesimal part of a polynomial evaluated at $`a + \varepsilon` is $`p'(a)`. -/
@[simp]
theorem snd_aeval_inl_add_eps {A : Type*} [CommRing A] [Algebra R A] (a : A) (p : R[X]) :
    (aeval (TrivSqZeroExt.inl a + eps : DualNumber A) p).snd = aeval a (derivative p) := by
  simp [aeval_inl_add_eps]

end Eval

end DualNumber

namespace TauCeti

open DualNumber

section Quotient

variable (R : Type*) [CommRing R]

/-- Evaluation at $`\varepsilon` kills the ideal $`(X^2)`. -/
private theorem aeval_eps_eq_zero_of_mem {p : R[X]} (hp : p ∈ Ideal.span {(X : R[X]) ^ 2}) :
    aeval (eps : DualNumber R) p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  simp

/-- The class of {name}`X` squares to zero in $`R[X] / (X^2)`. -/
private theorem mk_X_mul_mk_X :
    Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ 2}) X *
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ 2}) X = 0 := by
  rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- *The dual numbers as a polynomial quotient.* Evaluation at $`\varepsilon` identifies
$`R[X] / (X^2)` with the dual numbers $`R[\varepsilon]`, the class of {name}`X` going to
$`\varepsilon`; the inverse sends $`\varepsilon` to the class of {name}`X`. -/
noncomputable def dualNumberPolynomialQuotientAlgEquiv :
    (R[X] ⧸ Ideal.span {(X : R[X]) ^ 2}) ≃ₐ[R] DualNumber R :=
  AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ _ (aeval eps) fun _ ↦ aeval_eps_eq_zero_of_mem R)
    (DualNumber.lift
      ⟨(Algebra.ofId R _, Ideal.Quotient.mk _ X), mk_X_mul_mk_X R, fun _ ↦ Commute.all _ _⟩)
    (DualNumber.algHom_ext (by
      simp only [AlgHom.comp_apply, lift_apply_eps, AlgHom.id_apply]
      rw [← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, aeval_X]))
    (Ideal.Quotient.algHom_ext R (Polynomial.algHom_ext (by
      rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
      simp)))

variable {R}

/-- {name}`TauCeti.dualNumberPolynomialQuotientAlgEquiv` sends the class of {lean}`p` to
$`p(\varepsilon)`. -/
@[simp]
theorem _root_.Polynomial.dualNumberPolynomialQuotientAlgEquiv_mk (p : R[X]) :
    dualNumberPolynomialQuotientAlgEquiv R (Ideal.Quotient.mk _ p) = aeval eps p := by
  rw [dualNumberPolynomialQuotientAlgEquiv, AlgEquiv.ofAlgHom_apply, ← Ideal.Quotient.mkₐ_eq_mk R,
    ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- The inverse of {name}`TauCeti.dualNumberPolynomialQuotientAlgEquiv` sends $`a + b\varepsilon` to
the class of $`a + bX`. -/
theorem _root_.DualNumber.dualNumberPolynomialQuotientAlgEquiv_symm_apply (z : DualNumber R) :
    (dualNumberPolynomialQuotientAlgEquiv R).symm z =
      Ideal.Quotient.mk _ (C z.fst + C z.snd * X) := by
  rw [AlgEquiv.symm_apply_eq, Polynomial.dualNumberPolynomialQuotientAlgEquiv_mk]
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

variable (R)

/-- The inverse of {name}`TauCeti.dualNumberPolynomialQuotientAlgEquiv` sends $`\varepsilon` to the
class of {name}`X`. -/
@[simp]
theorem dualNumberPolynomialQuotientAlgEquiv_symm_eps :
    (dualNumberPolynomialQuotientAlgEquiv R).symm eps = Ideal.Quotient.mk _ X := by
  rw [AlgEquiv.symm_apply_eq, Polynomial.dualNumberPolynomialQuotientAlgEquiv_mk, aeval_X]

/-- The units of $`R[X] / (X^2)` commute, so every subgroup of them is normal. Instance search does
not find this through the commutative ring structure of the quotient unaided. -/
instance isMulCommutative_units_polynomialQuotientSpanXSq :
    IsMulCommutative (R[X] ⧸ Ideal.span {(X : R[X]) ^ 2})ˣ :=
  CommMagma.to_isCommutative (G := (R[X] ⧸ Ideal.span {(X : R[X]) ^ 2})ˣ)

end Quotient

end TauCeti
