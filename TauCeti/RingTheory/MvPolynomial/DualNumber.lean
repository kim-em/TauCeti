/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating multivariate polynomials at dual numbers

Evaluating a polynomial $`p` over $`R` at the point of $`R[\varepsilon]`, $`\varepsilon^2 = 0`,
whose coordinate $`i` is $`\varepsilon` and whose other coordinates are $`0` reads off two
coefficients of $`p`: its constant coefficient and its coefficient of the variable $`X_i`,

  $`p(\varepsilon(e_i)) = p(0) + (\operatorname{coefficient}(of, X_i, in, p))(\varepsilon)`.

As this evaluation is a ring homomorphism, it extracts the linear coefficient of $`X_i` from an
element that is only known through a universal property, such as the image of an element of the
Lazard ring in a polynomial ring.

More generally, evaluating $`p` at $`v + \varepsilon w` gives
$`p(v) + \varepsilon \sum_j w_j \, \partial_j p(v)`, so derivatives of polynomials can be computed
as values over the dual numbers.

At an infinitesimal point $`\varepsilon x` with coordinates in an $`R`-algebra $`A`, the value is
$`p(0) + \varepsilon \mathcal{l}(x)`, where $`\mathcal{l}` is the homogeneous component of degree
one of $`p`. Hence a point of $`A[\varepsilon]` lying over the origin is a zero of $`p` exactly when
$`p(0) = 0` and the linear part of $`p` vanishes at it: the tangent space at the origin of the zero
locus of an ideal is cut out by the linear parts of its elements.

## Main results

* {forward}`MvPolynomial.aeval_single_eps`:
  $`p(\varepsilon(e_i)) = p(0) + (\operatorname{coefficient}(of, X_i, in, p))(\varepsilon)`.
* {forward}`MvPolynomial.aeval_inl_add_inr`:
  $`p(v + \varepsilon w) = p(v) + \varepsilon \sum_j w_j \, \partial_j p(v)`.
* {forward}`MvPolynomial.aeval_inr`: $`p(\varepsilon x) = p(0) + \varepsilon \mathcal{l}(x)` over
  every $`R`-algebra, with $`\mathcal{l}` the homogeneous component of degree one of $`p`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- *Evaluation at a dual-number point.* Evaluating a polynomial at $`v + \varepsilon w`, where
$`\varepsilon^2 = 0`, gives its value at {lean}`v` plus $`\varepsilon` times its derivative at
{lean}`v` in the direction {lean}`w`. -/
theorem aeval_inl_add_inr [Fintype σ] (f : MvPolynomial σ R) (v w : σ → R) :
    aeval (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt R R) f =
      TrivSqZeroExt.inl (eval v f) + TrivSqZeroExt.inr (∑ j, w j * eval v (pderiv j f)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    simp only [map_add, hp, hq, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add,
      Finset.sum_add_distrib, mul_add]
    abel
  | mul_X p n hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        add_zero, zero_add]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
        Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp only [apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.sum_mul]
      rw [mul_comm (eval v p)]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- *Evaluation at an infinitesimal point.* Evaluating a polynomial {lean}`p` over {lean}`R` at the
point $`\varepsilon x` of $`A[\varepsilon]`, where $`\varepsilon^2 = 0` and {lean}`x` has
coordinates in an {lean}`R`-algebra {lean}`A`, gives the constant coefficient of {lean}`p` plus
$`\varepsilon` times the value at {lean}`x` of the homogeneous component of degree one of {lean}`p`.
-/
theorem aeval_inr {A : Type*} [CommSemiring A] [Algebra R A] (p : MvPolynomial σ R)
    (x : σ → A) :
    aeval (fun i ↦ (TrivSqZeroExt.inr (x i) : TrivSqZeroExt A A)) p =
      TrivSqZeroExt.inl (algebraMap R A (constantCoeff p)) +
        TrivSqZeroExt.inr (aeval x (homogeneousComponent 1 p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [TrivSqZeroExt.algebraMap_eq_inl', homogeneousComponent_of_mem (isHomogeneous_C σ a)]
  | add p q hp hq =>
    simp only [map_add, hp, hq, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X, IsHomogeneous.homogeneousComponent_mul_right (isHomogeneous_X R i),
      homogeneousComponent_zero]
    ext
    · simp
    · simp [constantCoeff_eq]

variable [DecidableEq σ]

/-- Evaluating {lean}`p` at the point $`\varepsilon e_i` of the dual numbers gives
$`p(0) + (\operatorname{coefficient}(of, X_i, in, p))(\varepsilon)`. -/
theorem aeval_single_eps (i : σ) (p : MvPolynomial σ R) :
    aeval (Pi.single i (DualNumber.eps : DualNumber R)) p =
      algebraMap R (DualNumber R) (constantCoeff p) +
        p.coeff (Finsupp.single i 1) • DualNumber.eps := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, constantCoeff_C, coeff_C,
      ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), zero_smul, add_zero]
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, add_smul]
    abel
  | mul_X p k hp =>
    rw [map_mul, hp, aeval_X, coeff_mul_X', map_mul, constantCoeff_X, mul_zero, map_zero,
      zero_add]
    by_cases hk : k = i
    · subst hk
      ext <;> simp [constantCoeff_eq, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [hk]

end MvPolynomial
