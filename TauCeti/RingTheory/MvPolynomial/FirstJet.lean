/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Ideal

import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.RingTheory.MvPolynomial.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# First jets of multivariate polynomials

For a point $`P : \sigma \to R`, the _first jet_ of a polynomial $`f` at $`P` is its value $`f(P)`
together with its gradient $`(\partial_j f(P))_j`. These form the square-zero extension
$`R \oplus (\sigma \to R)`, whose multiplication $`(a, v)(b, w) = (ab, aw + bv)` is the Leibniz
rule, so taking first jets is an $`R`-algebra homomorphism {forward}`TauCeti.jetAlgebra` of $`P`
from $`R[X]` to {name}`TrivSqZeroExt` $`R\ (\sigma \to R)`. It is algebra evaluation at the point
whose $`j`-th coordinate is $`P j + \varepsilon_j`, the infinitesimals $`\varepsilon_j` having
pairwise products zero; the derivatives are Mathlib's {name}`MvPolynomial.pderiv`, with no
factorials, so everything holds in every characteristic. A single directional derivative is read off
from evaluation at a dual-number point by
{name (scope := "TauCeti.RingTheory.MvPolynomial.DualNumber")}`MvPolynomial.aeval_inl_add_inr`; the
first jet records all partial derivatives at once.

For finitely many variables over a commutative ring the first jet at $`P` is surjective, and its
kernel is the square $`\mathfrak{m}_P^2` of the ideal
$`\mathfrak{m}_P = \ker(\operatorname{eval}(P))` of polynomials vanishing at $`P`: a polynomial lies
in $`\mathfrak{m}_P^2` exactly when its value and all its first partial derivatives vanish at $`P`.
This rests on the first-order Taylor expansion
$`f \equiv f(P) + \sum_j \partial_j f(P) (X_j - P_j) \mod \mathfrak{m}_P^2`. So
$`R[X] / \mathfrak{m}_P^2` is the ring of first jets at $`P`, the coordinate ring of the double
point at $`P`. Over a field, the ideals of distinct points, and their squares, are coprime.

## Main definitions

* {forward}`TauCeti.jetAlgebra` $`P`: the first jet at $`P`, as an algebra homomorphism to
  $`\operatorname{TrivSqZeroExt}(R, \sigma \to R)`.

## Main results

* {forward}`TauCeti.fst_jetAlgebra`, {forward}`TauCeti.snd_jetAlgebra_apply`: the first jet consists
  of the value and the partial derivatives at $`P`.
* {forward}`TauCeti.sub_sum_mem_ker_eval_sq`: the first-order Taylor expansion modulo
  $`\mathfrak{m}_P^2`.
* {forward}`TauCeti.jetAlgebra_surjective`, {forward}`TauCeti.ker_jetAlgebra`: the first jet is
  surjective with kernel $`\mathfrak{m}_P^2`.
* {forward}`TauCeti.sum_mul_X_sub_C_mem_ker_eval_sq_iff`:
  $`\sum_j a_j (X_j - P_j) \in \mathfrak{m}_P^2` exactly when every $`a_j` vanishes at $`P`;
  {forward}`TauCeti.det_mem_ker_eval_pow_card`: so a square matrix whose rows are such relations has
  its determinant in $`\mathfrak{m}_P^n`.
* {forward}`TauCeti.det_mem_pow_card_idealOfVars`: at $`P = 0`, a square matrix carrying the
  variables into the square of the ideal of the variables has its determinant in its $`n`-th power.
* {forward}`TauCeti.isCoprime_ker_eval`, {forward}`TauCeti.isCoprime_ker_eval_sq`: the ideals of two
  distinct points over a field, and their squares, are coprime.

## References

* J.-M. Couveignes, _Enumerating number fields_, Ann. of Math. 192 (2020), 487–497, §3.
* M. C. Brambilla and G. Ottaviani, _On the Alexander–Hirschowitz theorem_,
  arXiv:math/0701409, §2, Proposition 2.1.
-/

public section

namespace TauCeti

open MvPolynomial TrivSqZeroExt

variable {σ : Type*}

section PointIdeal

variable {R : Type*} [CommRing R]

/-- $`X_j - P_j` vanishes at {lean}`P`. -/
theorem X_sub_C_mem_ker_eval (P : σ → R) (j : σ) : X j - C (P j) ∈ RingHom.ker (eval P) := by
  simp [RingHom.mem_ker]

/-- The first-order part $`\sum_j \partial_j f(P) (X_j - P_j)` of the expansion of $`f` at {lean}`P`
after a polynomial $`p \cdot X_i`: it is $`P_i` times that of {lean}`p`, plus $`p(P) (X_i - P_i)`.
-/
private theorem sum_pderiv_mul_X [Fintype σ] (P : σ → R) (p : MvPolynomial σ R) (i : σ) :
    ∑ j, C (eval P (pderiv j (p * X i))) * (X j - C (P j)) =
      C (eval P p) * (X i - C (P i)) +
        C (P i) * ∑ j, C (eval P (pderiv j p)) * (X j - C (P j)) := by
  classical
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj.symm]]
    simp
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- *First-order Taylor expansion.* A polynomial agrees with its first-order Taylor polynomial
$`f(P) + \sum_j \partial_j f(P) (X_j - P_j)` at {lean}`P` modulo the square of the ideal of
{lean}`P`. -/
theorem sub_sum_mem_ker_eval_sq [Fintype σ] (P : σ → R) (f : MvPolynomial σ R) :
    f - C (eval P f) - ∑ j, C (eval P (pderiv j f)) * (X j - C (P j)) ∈
      RingHom.ker (eval P) ^ 2 := by
  rw [sq]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add, Finset.sum_add_distrib, add_mul]
    ring
  | mul_X p i hp =>
    -- The remainder for `p * Xᵢ` is the remainder for `p` times `Xᵢ`, plus the first-order part
    -- of `p` times `Xᵢ - Pᵢ`, which lies in `𝔪_P * 𝔪_P`.
    have key : p * X i - C (eval P (p * X i)) -
        ∑ j, C (eval P (pderiv j (p * X i))) * (X j - C (P j)) =
        (p - C (eval P p) - ∑ j, C (eval P (pderiv j p)) * (X j - C (P j))) * X i +
          (∑ j, C (eval P (pderiv j p)) * (X j - C (P j))) * (X i - C (P i)) := by
      rw [sum_pderiv_mul_X, eval_mul, eval_X, map_mul]
      ring
    rw [key]
    exact add_mem (Ideal.mul_mem_right _ _ hp) <| Ideal.mul_mem_mul
      (sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (X_sub_C_mem_ker_eval P j))
      (X_sub_C_mem_ker_eval P i)

end PointIdeal

section Field

variable {k : Type*} [Field k]

/-- Over a field, the ideals of two distinct points are coprime. -/
theorem isCoprime_ker_eval {P Q : σ → k} (h : P ≠ Q) :
    IsCoprime (RingHom.ker (eval P)) (RingHom.ker (eval Q)) := by
  have hne : (aeval P : MvPolynomial σ k →ₐ[k] k) ≠ aeval Q := fun h' ↦
    h (funext fun j ↦ by simpa using DFunLike.congr_fun h' (X j))
  simpa only [coe_aeval_eq_eval] using AlgHom.isCoprime_ker hne

/-- Over a field, the squares of the ideals of two distinct points are coprime. -/
theorem isCoprime_ker_eval_sq {P Q : σ → k} (h : P ≠ Q) :
    IsCoprime (RingHom.ker (eval P) ^ 2) (RingHom.ker (eval Q) ^ 2) :=
  (isCoprime_ker_eval h).pow

end Field

section JetAlgebra

variable {R : Type*} [CommSemiring R] [DecidableEq σ]

/-- The first jet of a polynomial at a point {lean}`P`: algebra evaluation at the point of
{lean}`TrivSqZeroExt R (σ → R)` whose $`j`-th coordinate is $`P(j)` plus the $`j`-th infinitesimal
coordinate. Its value part is $`f(P)` ({forward}`TauCeti.fst_jetAlgebra`) and its square-zero part
is the gradient $`(\partial_j f(P))_j` ({forward}`TauCeti.snd_jetAlgebra_apply`). -/
noncomputable def jetAlgebra (P : σ → R) : MvPolynomial σ R →ₐ[R] TrivSqZeroExt R (σ → R) :=
  aeval fun j ↦ inl (P j) + inr (Pi.single j 1)

theorem jetAlgebra_def (P : σ → R) :
    jetAlgebra P = aeval fun j ↦ inl (P j) + inr (Pi.single j 1) :=
  (rfl)

@[simp]
theorem jetAlgebra_X (P : σ → R) (j : σ) :
    jetAlgebra P (X j) = inl (P j) + inr (Pi.single j 1) :=
  aeval_X _ j

theorem jetAlgebra_C (P : σ → R) (a : R) : jetAlgebra P (C a) = inl a :=
  (jetAlgebra P).commutes a

/-- The value part of the first jet of {lean}`f` at {lean}`P` is $`f(P)`. -/
@[simp]
theorem fst_jetAlgebra (P : σ → R) (f : MvPolynomial σ R) : (jetAlgebra P f).fst = eval P f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The square-zero part of the first jet of {lean}`f` at {lean}`P` is the gradient of {lean}`f` at
{lean}`P`. -/
@[simp]
theorem snd_jetAlgebra_apply (P : σ → R) (f : MvPolynomial σ R) (j : σ) :
    (jetAlgebra P f).snd j = eval P (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp, Pi.single_apply, Derivation.leibniz, pderiv_X, eq_comm (a := j)]
    split_ifs <;> simp

/-- The first jet of {lean}`f` at {lean}`P` is its value plus its gradient at {lean}`P`. -/
theorem jetAlgebra_apply (P : σ → R) (f : MvPolynomial σ R) :
    jetAlgebra P f = inl (eval P f) + inr fun j ↦ eval P (pderiv j f) := by
  ext <;> simp

/-- A polynomial has first jet zero at {lean}`P` exactly when its value and all its first partial
derivatives vanish at {lean}`P`. -/
theorem jetAlgebra_eq_zero_iff (P : σ → R) (f : MvPolynomial σ R) :
    jetAlgebra P f = 0 ↔ eval P f = 0 ∧ ∀ j, eval P (pderiv j f) = 0 := by
  simp [TrivSqZeroExt.ext_iff, funext_iff]

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, every value and gradient at a point is the first jet of a
polynomial: $`a + \sum_j v_j (X_j - P_j)` has value $`a` and gradient $`v` at {lean}`P`. -/
theorem jetAlgebra_surjective [Finite σ] (P : σ → R) : Function.Surjective (jetAlgebra P) := by
  cases nonempty_fintype σ
  intro x
  refine ⟨C x.fst + ∑ j, C (x.snd j) * (X j - C (P j)), ?_⟩
  rw [jetAlgebra_apply]
  ext i
  · simp
  · simp [Pi.single_apply]

/-- The kernel of the first jet at {lean}`P` is the square of the ideal of {lean}`P`: a polynomial
lies in $`\mathfrak{m}_P^2` exactly when its value and first partial derivatives vanish at
{lean}`P`. -/
theorem ker_jetAlgebra [Finite σ] (P : σ → R) :
    RingHom.ker (jetAlgebra P : MvPolynomial σ R →+* TrivSqZeroExt R (σ → R)) =
      RingHom.ker (eval P) ^ 2 := by
  cases nonempty_fintype σ
  apply le_antisymm
  · intro f hf
    obtain ⟨h0, h1⟩ := (jetAlgebra_eq_zero_iff P f).1 hf
    simpa [h0, h1] using sub_sum_mem_ker_eval_sq P f
  · rw [sq, Ideal.mul_le]
    intro f hf g hg
    rw [RingHom.mem_ker] at hf hg ⊢
    rw [RingHom.coe_coe, map_mul, jetAlgebra_apply, jetAlgebra_apply, hf, hg]
    simp

omit [DecidableEq σ] in
/-- *Linear relations modulo $`\mathfrak{m}_P^2`.* A combination $`\sum_j a_j (X_j - P_j)` lies in
the square of the ideal of {lean}`P` exactly when every coefficient $`a_j` vanishes at {lean}`P`:
the classes of the $`X_j - P_j` in $`\mathfrak{m}_P / \mathfrak{m}_P^2` admit no relation with a
coefficient not vanishing at {lean}`P`. -/
theorem sum_mul_X_sub_C_mem_ker_eval_sq_iff [Fintype σ] (P : σ → R)
    (a : σ → MvPolynomial σ R) :
    ∑ j, a j * (X j - C (P j)) ∈ RingHom.ker (eval P) ^ 2 ↔ ∀ j, a j ∈ RingHom.ker (eval P) := by
  classical
  -- the gradient at `P` of the combination is the vector of values `aⱼ(P)`
  rw [← ker_jetAlgebra, RingHom.mem_ker, RingHom.coe_coe, jetAlgebra_eq_zero_iff]
  simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite (eval P)]

/-- *Determinants of relations modulo $`\mathfrak{m}_P^2`.* A square matrix {lean}`A` whose rows
carry the $`X_j - P_j` into the square of the ideal of {lean}`P`,
$`\sum_j A_{ij} (X_j - P_j) \in \mathfrak{m}_P^2` for every $`i`, has its entries in
$`\mathfrak{m}_P`, so its determinant lies in $`\mathfrak{m}_P^n`, $`n` the number of variables. -/
theorem det_mem_ker_eval_pow_card [Fintype σ] (P : σ → R)
    {A : Matrix σ σ (MvPolynomial σ R)}
    (hA : ∀ i, ∑ j, A i j * (X j - C (P j)) ∈ RingHom.ker (eval P) ^ 2) :
    A.det ∈ RingHom.ker (eval P) ^ Fintype.card σ :=
  Matrix.det_mem_pow_card A fun i ↦ (sum_mul_X_sub_C_mem_ker_eval_sq_iff P (A i)).1 (hA i)

/-- *Determinants of relations among the variables.* The case $`P = 0` of
{name}`TauCeti.det_mem_ker_eval_pow_card`: a square matrix {lean}`A` carrying the variables into the
square of the ideal of the variables, $`\sum_j A_{ij} X_j \in (X_j)^2` for every $`i`, has its
determinant in $`(X_j)^n`, $`n` the number of variables. -/
theorem det_mem_pow_card_idealOfVars [Fintype σ] {A : Matrix σ σ (MvPolynomial σ R)}
    (hA : ∀ i, ∑ j, A i j * X j ∈ idealOfVars σ R ^ 2) :
    A.det ∈ idealOfVars σ R ^ Fintype.card σ := by
  have hker : RingHom.ker (eval (0 : σ → R)) = idealOfVars σ R := by
    rw [eval_zero, ker_constantCoeff]
  rw [← hker]
  exact det_mem_ker_eval_pow_card 0 fun i ↦ by simpa [ker_constantCoeff] using hA i

end JetAlgebra

end TauCeti
