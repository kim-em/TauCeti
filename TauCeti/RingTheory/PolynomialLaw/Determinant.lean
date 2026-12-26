/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Coeff
public import TauCeti.RingTheory.PolynomialLaw.MatrixDet
public import TauCeti.RingTheory.PolynomialLaw.Power
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Polynomial.TensorProduct
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants in the sense of Chenevier

For a commutative ring $`A` and an associative unital $`A`-algebra $`R`, possibly noncommutative, a
$`d`-dimensional $`A`-valued _determinant_ on $`R` is a polynomial law $`D : R \to A`, homogeneous
of degree $`d`, which preserves $`1` and products after every commutative scalar extension. The
motivating example is $`\det \circ \rho` for an algebra map $`\rho : R \to M_n(A)`. Over rings in
which $`d!` is not invertible, determinants keep more information than their traces: over
$`\mathbb{F}_p`, the $`p`-th powers of two different algebra maps $`R \to \mathbb{F}_p` are
different $`p`-dimensional determinants whose traces both vanish.

The characteristic polynomial of $`D` at $`x \in R` is $`\chi(x, X) = D(X - x) \in A[X]`,
computed after scalar extension to the polynomial ring $`A[X]`. Writing
$`\chi(x, X) = \sum_i (-1)^i \Lambda_i(x) X^{d - i}`, the coefficient $`\Lambda_i(x)` is the
coefficient of $`s^i t^{d - i}` in $`D(s x + t)`; the first one, $`\Lambda_1`, is the trace of
$`D`, an $`A`-linear map. The coefficients are defined through the coefficients of the polynomial
law, so they make sense over commutative semirings, as does the definition of a determinant, while
the characteristic polynomial needs $`A` to be a ring.

## Main declarations

* {forward}`TauCeti.Determinant` (of $`A`, $`R` and $`d`): $`d`-dimensional $`A`-valued
  determinants on $`R`, with their value $`D(x)` (the ground map of the law), multiplicative and
  homogeneous of degree $`d`.
* {forward}`TauCeti.Determinant.toMonoidHom`, {forward}`TauCeti.Determinant.isUnit_apply`: a
  determinant is a monoid map $`R \to A`, so it sends units to units.
  {forward}`TauCeti.Determinant.toFunMonoidHom` gives the monoid map after scalar extension.
* {forward}`TauCeti.Determinant.toFun_eq_one_of_dim_zero`,
  {forward}`TauCeti.Determinant.apply_eq_one_of_dim_zero`: a determinant of dimension zero is
  constantly $`1`, and there is exactly one.
* {forward}`TauCeti.Determinant.charCoeff`: the characteristic coefficients $`\Lambda_i`, with
  {forward}`TauCeti.Determinant.toFun_tmul_add_tmul_one` and
  {forward}`TauCeti.Determinant.map_smul_add_algebraMap` computing $`D(s x + t)` from them, and
  {forward}`TauCeti.Determinant.rid_toFun_tmul_add_one` giving the scalar-valued expansion of
  $`D(t \otimes x + 1)`.
* {forward}`TauCeti.Determinant.trace`: the trace $`\Lambda_1` as an $`A`-linear map, with
  $`\Lambda_1(1) = d`.
* {forward}`TauCeti.Determinant.charCoeff_smul`, {forward}`TauCeti.Determinant.coeff_charpoly_smul`:
  the characteristic coefficients are homogeneous, $`\Lambda_i(a x) = a^i \Lambda_i(x)`.
* {forward}`TauCeti.Determinant.monic_rid_toFun_one_tmul_add_X_tmul_one` and
  {forward}`TauCeti.Determinant.natDegree_rid_toFun_one_tmul_add_X_tmul_one`: the unsigned
  polynomial $`D(X + x)` is monic over any commutative coefficient algebra and has degree $`d`
  when that algebra is nontrivial.
* {forward}`TauCeti.Determinant.monic_rid_toFun_rTensor_C_add_X_tmul_one` proves monicity of
  $`D(X + z)` for arbitrary tensor elements by using the homogeneous coefficient expansion.
* {forward}`TauCeti.Determinant.rid_toFun_rTensor_C_mul_add_X_tmul_one_comm` proves cyclicity of
  the unsigned polynomial for arbitrary tensor factors over additively cancellative coefficients.
* {forward}`TauCeti.Determinant.rid_toFun_one_tmul_mul_add_X_tmul_one_comm`,
  {forward}`TauCeti.Determinant.charCoeff_mul_comm`, {forward}`TauCeti.Determinant.trace_mul_comm`
  and {forward}`TauCeti.Determinant.charpoly_mul_comm`: exchanging two factors preserves the
  unsigned polynomial, characteristic coefficients and trace over additively cancellative
  semirings, and the signed characteristic polynomial over rings. Splitting a word into the
  products on either side of a cut and exchanging those factors shows that its characteristic
  coefficients are independent of the cut. In particular the characteristic polynomial is
  invariant under conjugation by a unit ({forward}`TauCeti.Determinant.charpoly_units_conj` and
  {forward}`TauCeti.Determinant.charpoly_units_conj'`).
* {forward}`TauCeti.Determinant.toFun_one_add_mul_comm`,
  {forward}`TauCeti.Determinant.map_one_add_mul_comm`: at $`X = 1`, the unsigned cyclic identity
  gives $`D(1 + uv) = D(1 + vu)`, after scalar extension and on $`R`.
* {forward}`TauCeti.Determinant.charCoeff_inv_mul_apply`:
  $`\Lambda_{d - i}(u^{-1}) D(u) = \Lambda_i(u)` for a unit $`u`.
* {forward}`TauCeti.Determinant.charpoly`: the characteristic polynomial, monic of degree $`d`,
  with $`\chi(x, 0) = (-1)^d D(x)` and $`\chi(1, X) = (X - 1)^d`.
* {forward}`TauCeti.Determinant.apply_eq_prod_of_charpoly_eq_prod`: a determinant whose
  characteristic polynomial at $`r` is $`\prod_j (X - a_j)` takes the value $`\prod_j a_j` at
  $`r`.
* {forward}`TauCeti.Determinant.coeff_charpoly_inv_mul_eval_zero`,
  {forward}`TauCeti.Determinant.C_eval_zero_mul_charpoly_inv`,
  {forward}`TauCeti.Determinant.charpoly_inv`: the characteristic polynomial of the inverse of a
  unit is the normalized reciprocal $`\chi(u, 0)^{-1} X^d \chi(u, X^{-1})`.
* {forward}`TauCeti.Determinant.algHomPow`: the $`d`-th power of an $`A`-algebra map
  $`\varphi : R \to A`, a $`d`-dimensional determinant with characteristic coefficients
  $`\binom{d}{i} \varphi(x)^i` and characteristic polynomial $`(X - \varphi(x))^d`.
* {forward}`TauCeti.Determinant.algHomDet`: the determinant $`\det \circ \rho` of a matrix
  representation $`\rho : R \to M_n(A)` (an $`A`-algebra map), a $`\lvert n \rvert`-dimensional
  determinant with value $`\det(\rho(x))`, characteristic polynomial {name}`Matrix.charpoly` of
  $`\rho(x)` and trace {name}`Matrix.trace` of $`\rho(x)`; conjugate representations have the
  same determinant ({forward}`AlgHom.algHomDet_comp`), as do representations related by any
  matrix-algebra endomorphism.

## References

* [G. Chenevier, _The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings_, §1.5 and §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u

open TensorProduct Polynomial

namespace TauCeti

/-- A {lean}`d`-dimensional {lean}`A`-valued determinant on the {lean}`A`-algebra {lean}`R`
(Chenevier): a polynomial law $`R \to A`, homogeneous of degree {lean}`d`, which preserves $`1` and
products after every commutative scalar extension. Two determinants are equal when their laws are,
after every scalar extension, not merely when their values on {lean}`R` agree. -/
@[ext]
structure Determinant (A : Type u) [CommSemiring A] (R : Type*) [Semiring R] [Algebra A R]
    (d : ℕ) where
  /-- The underlying polynomial law $`R \to A`. -/
  toLaw : R →ₚₗ[A] A
  /-- The law is homogeneous of degree {lean}`d` after every scalar extension. -/
  isHomogeneousOfDegree : toLaw.IsHomogeneousOfDegree d
  /-- The law preserves $`1` and products after every scalar extension. -/
  isMultiplicative : toLaw.IsMultiplicative

namespace Determinant

section CommSemiring

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d)

/-- The value $`D x \in A` of a determinant at $`x \in R`, the ground map of its polynomial law. It
does not determine {lean}`D` in general. -/
@[coe]
def ground : R → A := D.toLaw.ground

instance : CoeFun (Determinant A R d) fun _ ↦ R → A := ⟨ground⟩

@[simp]
theorem ground_toLaw : D.toLaw.ground = ⇑D :=
  (rfl)

/-- The value {lean}`D x` read off the scalar extension of the law to {lean}`A` itself:
$`D(x) = \operatorname{lid}(D(1 \otimes x))`. -/
theorem apply_eq_lid_toFun (x : R) :
    D x = TensorProduct.lid A A (D.toLaw.toFun A (1 ⊗ₜ x)) := by
  rw [← ground_toLaw, PolynomialLaw.ground_apply, PolynomialLaw.toFun'_eq_toFun]

/-- Specialising a scalar extension: if an {lean}`A`-algebra map {lean}`φ : S →ₐ[A] A` sends
$`z \in S \otimes R` to $`1 \otimes x`, then $`D x = \varphi (D(z))`, since the law commutes with
{lean}`φ`. -/
theorem apply_eq_rid_toFun_of_rTensor_eq {S : Type*} [CommSemiring S] [Algebra A S]
    (φ : S →ₐ[A] A) {z : S ⊗[A] R} {x : R} (hz : φ.toLinearMap.rTensor R z = 1 ⊗ₜ x) :
    D x = φ (Algebra.TensorProduct.rid A A S (D.toLaw.toFun S z)) := by
  rw [apply_eq_lid_toFun, ← hz, ← PolynomialLaw.isCompat_apply]
  induction D.toLaw.toFun S z using TensorProduct.inductionOn with
  | tmul s a => simp [mul_comm]
  | add y w hy hw => simp only [map_add, hy, hw]

/-- A determinant sends $`1` to $`1`. -/
@[simp]
theorem map_one : D 1 = 1 :=
  D.isMultiplicative.ground_one

/-- A determinant is multiplicative. -/
@[simp]
theorem map_mul (x y : R) : D (x * y) = D x * D y :=
  D.isMultiplicative.ground_mul x y

/-- A {lean}`d`-dimensional determinant is homogeneous of degree {lean}`d`. -/
@[simp]
theorem map_smul (a : A) (x : R) : D (a • x) = a ^ d * D x :=
  D.isHomogeneousOfDegree.ground_smul a x

/-- A {lean}`d`-dimensional determinant sends the scalar {lean}`a` to $`a^d`. -/
@[simp]
theorem map_algebraMap (a : A) : D (algebraMap A R a) = a ^ d := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_one]

/-- A determinant as a monoid map {lean}`R →* A`. -/
def toMonoidHom : R →* A where
  toFun := D
  map_one' := D.map_one
  map_mul' := D.map_mul

@[simp]
theorem coe_toMonoidHom : ⇑D.toMonoidHom = D :=
  (rfl)

/-- The determinant evaluated over a commutative {lean}`A`-algebra {lean}`S`, as a monoid
homomorphism with values in $`S \otimes_{A} A`. -/
def toFunMonoidHom (S : Type*) [CommSemiring S] [Algebra A S] : S ⊗[A] R →* S ⊗[A] A where
  toFun := D.toLaw.toFun S
  map_one' := D.isMultiplicative.toFun_one S
  map_mul' := D.isMultiplicative.toFun_mul

/-- The function underlying {name}`toFunMonoidHom` is the scalar-extended determinant law. -/
@[simp]
theorem coe_toFunMonoidHom (S : Type*) [CommSemiring S] [Algebra A S] :
    ⇑(D.toFunMonoidHom S) = D.toLaw.toFun S :=
  (rfl)

/-- A determinant sends units to units. -/
theorem isUnit_apply {x : R} (hx : IsUnit x) : IsUnit (D x) :=
  hx.map D.toMonoidHom

/-- A determinant of dimension zero is constantly $`1`, after every scalar extension. -/
@[simp]
theorem toFun_eq_one_of_dim_zero (D : Determinant A R 0) (S : Type*) [CommSemiring S]
    [Algebra A S] (x : S ⊗[A] R) : D.toLaw.toFun S x = 1 := by
  have h := D.isHomogeneousOfDegree.toFun_smul (0 : S) x
  rw [pow_zero, one_smul, zero_smul, ← zero_smul S (1 : S ⊗[A] R),
    D.isHomogeneousOfDegree.toFun_smul, pow_zero, one_smul, D.isMultiplicative.toFun_one] at h
  exact h.symm

/-- A determinant of dimension zero is constantly $`1`. -/
@[simp]
theorem apply_eq_one_of_dim_zero (D : Determinant A R 0) (x : R) : D x = 1 := by
  rw [apply_eq_lid_toFun, toFun_eq_one_of_dim_zero, Algebra.TensorProduct.one_def,
    TensorProduct.lid_tmul, one_smul]

/-- There is exactly one determinant of dimension zero, the constant law $`1`. -/
instance : Unique (Determinant A R 0) where
  default :=
    { toLaw :=
        { toFun' _ _ _ _ := 1
          isCompat' φ := funext fun _ ↦ by
            rw [Function.comp_apply, Function.comp_apply, AlgHom.rTensor_toLinearMap_apply,
              _root_.map_one] }
      isHomogeneousOfDegree :=
        PolynomialLaw.isHomogeneousOfDegree_iff.mpr fun _ _ _ _ _ ↦ by rw [pow_zero, one_smul]
      isMultiplicative :=
        { toFun'_one _ _ _ := rfl
          toFun'_mul _ _ := (mul_one 1).symm } }
  uniq D := by
    ext S _ _ x
    rw [PolynomialLaw.toFun'_eq_toFun, toFun_eq_one_of_dim_zero]

/-- The {lean}`i`-th characteristic coefficient $`\Lambda_i(x)` of a {lean}`d`-dimensional
determinant: the coefficient of $`s^i t^{d - i}` in $`D(s x + t)`, so that the characteristic
polynomial is $`\sum_i (-1)^i \Lambda_i(x) X^{d - i}` ({forward}`charpoly_eq_sum`). It is $`1` for
$`i = 0`, {lean}`D x` for $`i = d`, and $`0` for $`i > d`. -/
def charCoeff (i : ℕ) (x : R) : A :=
  PolynomialLaw.coeff A A (Option.elim' x fun _ : Unit ↦ 1) D.toLaw
    ((Finsupp.single () (d - i)).optionElim i)

/-- The characteristic coefficient $`\Lambda_i(x)` as a coefficient of the polynomial law. -/
theorem charCoeff_def (i : ℕ) (x : R) :
    D.charCoeff i x = PolynomialLaw.coeff A A (Option.elim' x fun _ : Unit ↦ 1) D.toLaw
      ((Finsupp.single () (d - i)).optionElim i) :=
  (rfl)

/-- The characteristic coefficients vanish above the dimension. -/
theorem charCoeff_eq_zero {i : ℕ} (hi : d < i) (x : R) : D.charCoeff i x = 0 :=
  D.isHomogeneousOfDegree.coeff_eq_zero _ <| by
    simp [Nat.sub_eq_zero_of_le hi.le, hi.ne']

/-- After scalar extension to any commutative {lean}`A`-algebra {lean}`S`,
$`D(s \otimes x + t \otimes 1) = \sum_i s^i t^{d - i} \Lambda_i(x)`. -/
theorem toFun_tmul_add_tmul_one {S : Type*} [CommSemiring S] [Algebra A S] (s t : S) (x : R) :
    D.toLaw.toFun S (s ⊗ₜ x + t ⊗ₜ 1) =
      ∑ i ∈ Finset.range (d + 1), (s ^ i * t ^ (d - i)) ⊗ₜ D.charCoeff i x := by
  classical
  let K : ℕ → Option Unit →₀ ℕ := fun i ↦ (Finsupp.single () (d - i)).optionElim i
  have hK : Set.InjOn K (Finset.range (d + 1)) := fun i _ j _ h ↦ by
    simpa [K] using DFunLike.congr_fun h none
  have hsupp : (PolynomialLaw.coeff A A (Option.elim' x fun _ : Unit ↦ 1) D.toLaw).support ⊆
      (Finset.range (d + 1)).image K := by
    intro k hk
    have hdeg : k none + k (some ()) = d := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hk
        (D.isHomogeneousOfDegree.coeff_eq_zero _ (by simpa [Fintype.sum_option] using h))
    refine Finset.mem_image.mpr ⟨k none, Finset.mem_range.mpr (by omega), ?_⟩
    ext o
    rcases o with _ | ⟨⟨⟩⟩ <;> simp [K, ← hdeg]
  have hsum : ∑ o : Option Unit, Option.elim' s (fun _ ↦ t) o ⊗ₜ[A]
      Option.elim' x (fun _ ↦ (1 : R)) o = s ⊗ₜ x + t ⊗ₜ 1 := by
    simp [Fintype.sum_option]
  rw [← hsum, PolynomialLaw.toFun_sum_tmul_eq_coeff_sum,
    Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ tmul_zero _ _), Finset.sum_image hK]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [K, Fintype.prod_option, charCoeff]

/-- After applying the right unitor, the determinant of {lean}`(t ⊗ₜ[A] x + 1 : S ⊗[A] R)` is the
characteristic-coefficient polynomial evaluated at {lean}`t`. -/
theorem rid_toFun_tmul_add_one {S : Type*} [CommSemiring S] [Algebra A S]
    (D : Determinant A R d) (t : S) (x : R) :
    Algebra.TensorProduct.rid A A S (D.toLaw.toFun S (t ⊗ₜ x + 1)) =
      ∑ i ∈ Finset.range (d + 1), algebraMap A S (D.charCoeff i x) * t ^ i := by
  rw [Algebra.TensorProduct.one_def, D.toFun_tmul_add_tmul_one, map_sum]
  simp only [one_pow, mul_one, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

/-- After scalar extension to any commutative {lean}`A`-algebra {lean}`S`,
$`D(s \otimes 1) = s^d \otimes 1`. -/
@[simp]
theorem toFun_tmul_one {S : Type*} [CommSemiring S] [Algebra A S] (s : S) :
    D.toLaw.toFun S (s ⊗ₜ[A] (1 : R)) = (s ^ d) ⊗ₜ 1 := by
  have h := D.isHomogeneousOfDegree.toFun_smul s 1
  rw [D.isMultiplicative.toFun_one] at h
  simpa [Algebra.TensorProduct.one_def, smul_tmul'] using h

/-- Over a commutative {lean}`A`-algebra {lean}`S`, $`D(1 \otimes x + X \otimes 1)` in $`S[X]` is
the sum of $`X^{d - i}` weighted by the images of the characteristic coefficients $`\Lambda_i(x)` in
{lean}`S`. -/
theorem rid_toFun_one_tmul_add_X_tmul_one {S : Type*} [CommSemiring S] [Algebra A S] (x : R) :
    Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X] (1 ⊗ₜ x + X ⊗ₜ 1)) =
      ∑ i ∈ Finset.range (d + 1), C (algebraMap A S (D.charCoeff i x)) * X ^ (d - i) := by
  rw [D.toFun_tmul_add_tmul_one, map_sum]
  simp only [one_pow, one_mul, Algebra.TensorProduct.rid_tmul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply A S S[X], Polynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- For $`i \le d`, the coefficient of $`X^{d - i}` in $`D(1 \otimes x + X \otimes 1)` over $`S[X]`
is the image of $`\Lambda_i(x)` in the commutative {lean}`A`-algebra {lean}`S`. -/
theorem coeff_rid_toFun_one_tmul_add_X_tmul_one_algebraMap {S : Type*} [CommSemiring S]
    [Algebra A S] {i : ℕ} (hi : i ≤ d) (x : R) :
    (Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X] (1 ⊗ₜ x + X ⊗ₜ 1))).coeff (d - i) =
      algebraMap A S (D.charCoeff i x) := by
  rw [rid_toFun_one_tmul_add_X_tmul_one, finsetSum_coeff,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega)) fun j hj hji ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right (by simp only [Finset.mem_range] at hj; omega)],
    coeff_C_mul_X_pow, ite_eq_left rfl]

/-- For $`i \le d`, the coefficient of $`X^{d - i}` in $`D(1 \otimes x + X \otimes 1)`, computed
after scalar extension to $`A[X]`, is $`\Lambda_i(x)`. -/
theorem coeff_rid_toFun_one_tmul_add_X_tmul_one {i : ℕ} (hi : i ≤ d) (x : R) :
    (Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun A[X] (1 ⊗ₜ x + X ⊗ₜ 1))).coeff (d - i) =
      D.charCoeff i x := by
  simpa only [Algebra.algebraMap_self_apply] using
    D.coeff_rid_toFun_one_tmul_add_X_tmul_one_algebraMap (S := A) hi x

/-- $`D(s x + t) = \sum_i s^i t^{d - i} \Lambda_i(x)` for scalars $`s, t \in A`. -/
theorem map_smul_add_algebraMap (s t : A) (x : R) :
    D (s • x + algebraMap A R t) =
      ∑ i ∈ Finset.range (d + 1), s ^ i * t ^ (d - i) * D.charCoeff i x := by
  have h := congrArg (TensorProduct.lid A A) (D.toFun_tmul_add_tmul_one s t x)
  rw [map_sum] at h
  simp only [TensorProduct.lid_tmul, smul_eq_mul] at h
  have h₁ (a : A) (y : R) : (1 : A) ⊗ₜ[A] (a • y) = a ⊗ₜ y := by
    rw [← smul_tmul, smul_eq_mul, mul_one]
  rw [← h, apply_eq_lid_toFun, tmul_add, h₁, Algebra.algebraMap_eq_smul_one, h₁]

/-- The characteristic coefficient $`\Lambda_0` is $`1`. -/
@[simp]
theorem charCoeff_zero (x : R) : D.charCoeff 0 x = 1 := by
  simpa [Finset.sum_range_succ'] using (D.map_smul_add_algebraMap 0 1 x).symm

/-- At degrees at least {lean}`d`, the unsigned translate $`D(X + z)` has the same coefficients as
$`X^d`, for any element {lean}`z` over a commutative coefficient algebra {lean}`S`. -/
theorem coeff_rid_toFun_rTensor_C_add_X_tmul_one_of_le
    {S : Type*} [CommSemiring S] [Algebra A S] (z : S ⊗[A] R) {n : ℕ} (hn : d ≤ n) :
    (Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X]
      (Algebra.TensorProduct.rTensor R (IsScalarTower.toAlgHom A S S[X]) z + X ⊗ₜ 1))).coeff n =
        (X ^ d : S[X]).coeff n := by
  classical
  let e := Algebra.TensorProduct.rid A A S[X]
  let lift := Algebra.TensorProduct.rTensor (R := A) R (IsScalarTower.toAlgHom A S S[X])
  -- Compare the same homogeneous expansion before and after zeroing the constant terms.
  obtain ⟨k, s, r, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  let m : Option (Fin k) → R := Option.elim' 1 r
  let t : Option (Fin k) → S[X] := Option.elim' X fun j ↦ C (s j)
  let t₀ : Option (Fin k) → S[X] := Option.elim' X fun _ ↦ C 0
  have ht : ∑ j, t j ⊗ₜ[A] m j = lift (∑ j, s j ⊗ₜ[A] r j) + X ⊗ₜ 1 := by
    simp only [t, m, lift, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
      map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, add_comm]
  have ht₀ : ∑ j, t₀ j ⊗ₜ[A] m j = (X : S[X]) ⊗ₜ[A] (1 : R) := by
    simp only [t₀, m, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
      map_zero, zero_tmul, Finset.sum_const_zero, add_zero]
  have hzero : e (D.toLaw.toFun S[X] (∑ j, t₀ j ⊗ₜ[A] m j)) = X ^ d := by
    rw [ht₀, D.toFun_tmul_one]
    simp only [e, Algebra.TensorProduct.rid_tmul, one_smul]
  rw [← ht, ← hzero, PolynomialLaw.toFun_sum_tmul_eq_coeff_sum,
    PolynomialLaw.toFun_sum_tmul_eq_coeff_sum]
  simp only [Finsupp.sum, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdeg : a none + ∑ j, a (some j) = d := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ha) (D.isHomogeneousOfDegree.coeff_eq_zero m
      (by simpa only [Fintype.sum_option] using h))
  simp only [t, t₀, Fintype.prod_option, Option.elim'_none, Option.elim'_some, ← map_pow,
    ← map_prod, e, Algebra.TensorProduct.rid_tmul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply A S S[X], Polynomial.algebraMap_apply]
  simp only [mul_comm (X ^ a none), ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  by_cases hn' : n = a none
  · have hz (j : Fin k) : a (some j) = 0 := by
      have := Finset.single_le_sum (f := fun j : Fin k ↦ a (some j))
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    simp only [hz, pow_zero, Finset.prod_const_one]
  · simp only [hn', ite_false]

/-- The unsigned translate $`D(X + z)` is monic for any element {lean}`z` over a commutative
coefficient algebra {lean}`S`. -/
theorem monic_rid_toFun_rTensor_C_add_X_tmul_one
    {S : Type*} [CommSemiring S] [Algebra A S] (z : S ⊗[A] R) :
    (Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X]
      (Algebra.TensorProduct.rTensor R (IsScalarTower.toAlgHom A S S[X]) z + X ⊗ₜ 1))).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one d (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro n hn
    rw [D.coeff_rid_toFun_rTensor_C_add_X_tmul_one_of_le z hn.le, coeff_X_pow, ite_eq_right hn.ne']
  · rw [D.coeff_rid_toFun_rTensor_C_add_X_tmul_one_of_le z le_rfl, coeff_X_pow_self]

/-- The unsigned polynomial $`D(X + x)` over a commutative coefficient algebra has
natural degree at most {lean}`d`. -/
theorem natDegree_rid_toFun_one_tmul_add_X_tmul_one_le
    (S : Type*) [CommSemiring S] [Algebra A S] (x : R) :
    (Algebra.TensorProduct.rid A A S[X]
      (D.toLaw.toFun S[X] (1 ⊗ₜ x + (X : S[X]) ⊗ₜ 1))).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  simpa only [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply, coeff_X_pow,
    ite_eq_right hn.ne'] using D.coeff_rid_toFun_rTensor_C_add_X_tmul_one_of_le ((1 : S) ⊗ₜ x) hn.le

/-- The coefficient of $`X^d` in the unsigned polynomial $`D(X + x)` is $`1` over every
commutative coefficient algebra. -/
theorem coeff_rid_toFun_one_tmul_add_X_tmul_one_dim
    (S : Type*) [CommSemiring S] [Algebra A S] (x : R) :
    (Algebra.TensorProduct.rid A A S[X]
      (D.toLaw.toFun S[X] (1 ⊗ₜ x + (X : S[X]) ⊗ₜ 1))).coeff d = 1 := by
  simpa only [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply,
    coeff_X_pow_self] using D.coeff_rid_toFun_rTensor_C_add_X_tmul_one_of_le ((1 : S) ⊗ₜ x) le_rfl

/-- The unsigned polynomial $`D(X + x)` is monic over every commutative coefficient algebra. -/
theorem monic_rid_toFun_one_tmul_add_X_tmul_one
    (S : Type*) [CommSemiring S] [Algebra A S] (x : R) :
    (Algebra.TensorProduct.rid A A S[X]
      (D.toLaw.toFun S[X] (1 ⊗ₜ x + (X : S[X]) ⊗ₜ 1))).Monic := by
  simpa only [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply] using
    D.monic_rid_toFun_rTensor_C_add_X_tmul_one ((1 : S) ⊗ₜ x)

/-- Over a nontrivial commutative coefficient algebra, the unsigned polynomial $`D(X + x)`
has degree exactly {lean}`d`. -/
@[simp]
theorem natDegree_rid_toFun_one_tmul_add_X_tmul_one
    (S : Type*) [CommSemiring S] [Algebra A S] [Nontrivial S] (x : R) :
    (Algebra.TensorProduct.rid A A S[X]
      (D.toLaw.toFun S[X] (1 ⊗ₜ x + (X : S[X]) ⊗ₜ 1))).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero (D.natDegree_rid_toFun_one_tmul_add_X_tmul_one_le S x)
    ((D.coeff_rid_toFun_one_tmul_add_X_tmul_one_dim S x).trans_ne one_ne_zero)

/-- Over an additively cancellative commutative coefficient algebra {lean}`S`, the unsigned
polynomial $`D(X + uv)` is invariant under exchanging arbitrary factors in $`S \otimes_{A} R`
([Chenevier, Lemma 1.12(i)](https://arxiv.org/abs/0809.0415)). -/
theorem rid_toFun_rTensor_C_mul_add_X_tmul_one_comm
    {S : Type*} [CommSemiring S] [Algebra A S] [IsCancelAdd S] (u v : S ⊗[A] R) :
    Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X]
      (Algebra.TensorProduct.rTensor R (IsScalarTower.toAlgHom A S S[X]) (u * v) + X ⊗ₜ 1)) =
    Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X]
      (Algebra.TensorProduct.rTensor R (IsScalarTower.toAlgHom A S S[X]) (v * u) + X ⊗ₜ 1)) := by
  -- Adapt the former ground cancellation proof by perturbing the first factor with the outer
  -- variable, then specializing that variable to zero after cancellation.
  let c := IsScalarTower.toAlgHom A S S[X]
  let c' := IsScalarTower.toAlgHom A S[X] S[X][X]
  let lift := Algebra.TensorProduct.rTensor (R := A) R c
  let lift' := Algebra.TensorProduct.rTensor (R := A) R c'
  let a := lift' (lift u) + (X : S[X][X]) ⊗ₜ[A] (1 : R)
  let b := lift' (lift v)
  let t : S[X][X] ⊗[A] R := C X ⊗ₜ 1
  let e := Algebra.TensorProduct.rid A A S[X][X]
  let F := fun z : S[X][X] ⊗[A] R ↦ e (D.toLaw.toFun S[X][X] z)
  have hF (x y : S[X][X] ⊗[A] R) : F (x * y) = F x * F y := by
    simp only [F, D.isMultiplicative.toFun_mul, _root_.map_mul]
  have hat : Commute a t := by
    simpa only [t, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply] using
      Algebra.commute_algebraMap_right (C (X : S[X])) a
  have hprod : (a * b + t) * a = a * (b * a + t) := by
    rw [add_mul (a * b) t a, mul_add a (b * a) t, hat.eq, mul_assoc]
  have h := congrArg F hprod
  rw [hF, hF, mul_comm (F (a * b + t))] at h
  have hm : (F a).Monic := D.monic_rid_toFun_rTensor_C_add_X_tmul_one (lift u)
  have hcancel := e.injective (hm.isRegular_of_isCancelAdd.left h)
  let ψ : S[X][X] →ₐ[A] S[X] := (aeval (0 : S[X])).restrictScalars A
  have hψ : ψ.comp c' = AlgHom.id A S[X] := by
    apply AlgHom.ext
    intro p
    simp only [ψ, c', AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.toAlgHom_apply,
      Polynomial.algebraMap_apply, aeval_C, Algebra.algebraMap_self_apply, AlgHom.id_apply]
  have hsplit (z : S[X] ⊗[A] R) : Algebra.TensorProduct.rTensor R ψ (lift' z) = z := by
    simp only [lift', Algebra.TensorProduct.rTensor]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hψ, AlgHom.id_comp,
      Algebra.TensorProduct.map_id, AlgHom.id_apply]
  have hspec := congrArg (ψ.toLinearMap.rTensor A) hcancel
  rw [PolynomialLaw.isCompat_apply, PolynomialLaw.isCompat_apply] at hspec
  simp only [AlgHom.rTensor_toLinearMap_apply, a, b, t, map_add, _root_.map_mul, hsplit,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ψ, AlgHom.restrictScalars_apply,
    aeval_X, zero_tmul, add_zero, aeval_C, Algebra.algebraMap_self_apply] at hspec
  simpa only [lift, _root_.map_mul] using congrArg (Algebra.TensorProduct.rid A A S[X]) hspec

/-- Over an additively cancellative commutative coefficient algebra {lean}`S`,
$`D_S(1 + u v) = D_S(1 + v u)` for all $`u, v \in S \otimes_{A} R`
([Chenevier, Lemma 1.12(i)](https://arxiv.org/abs/0809.0415)). -/
theorem toFun_one_add_mul_comm {S : Type*} [CommSemiring S] [Algebra A S] [IsCancelAdd S]
    (u v : S ⊗[A] R) :
    D.toLaw.toFun S (1 + u * v) = D.toLaw.toFun S (1 + v * u) := by
  -- Evaluate the unsigned polynomials `D(X + u v)` and `D(X + v u)` at `X = 1`.
  let ev : S[X] →ₐ[A] S := (aeval (R := S) (1 : S)).restrictScalars A
  have hev (w : S ⊗[A] R) : ev.toLinearMap.rTensor R
      (Algebra.TensorProduct.rTensor R (IsScalarTower.toAlgHom A S S[X]) w + X ⊗ₜ 1) =
        1 + w := by
    have hX : (X ⊗ₜ 1 : S[X] ⊗[A] R) =
        (X : S[X]) • (IsScalarTower.toAlgHom A S S[X]).toLinearMap.rTensor R 1 := by
      simp [Algebra.TensorProduct.one_def, smul_tmul']
    rw [← AlgHom.rTensor_toLinearMap_apply, hX, rTensor_aeval_one_rTensor_C_add_X_smul, add_comm]
  have h := congrArg ev (D.rid_toFun_rTensor_C_mul_add_X_tmul_one_comm u v)
  rw [AlgHom.apply_tensorProduct_rid, AlgHom.apply_tensorProduct_rid, PolynomialLaw.isCompat_apply,
    PolynomialLaw.isCompat_apply, hev, hev] at h
  exact (Algebra.TensorProduct.rid A A S).injective h

section IsCancelAdd

variable [IsCancelAdd A]

/-- Over an additively cancellative semiring, the unsigned polynomial $`D(X + xy)`
is invariant under exchanging the factors
([Chenevier, Lemma 1.12(i)](https://arxiv.org/abs/0809.0415)). -/
theorem rid_toFun_one_tmul_mul_add_X_tmul_one_comm (x y : R) :
    Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun A[X] (1 ⊗ₜ (x * y) + X ⊗ₜ 1)) =
      Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun A[X] (1 ⊗ₜ (y * x) + X ⊗ₜ 1)) := by
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, _root_.map_one,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using
    D.rid_toFun_rTensor_C_mul_add_X_tmul_one_comm (S := A) (1 ⊗ₜ x) (1 ⊗ₜ y)

/-- Over an additively cancellative semiring, each characteristic coefficient of a product
is invariant under cyclic rotation. -/
theorem charCoeff_mul_comm (i : ℕ) (x y : R) : D.charCoeff i (x * y) = D.charCoeff i (y * x) := by
  by_cases hi : i ≤ d
  · rw [← D.coeff_rid_toFun_one_tmul_add_X_tmul_one hi,
      D.rid_toFun_one_tmul_mul_add_X_tmul_one_comm,
      D.coeff_rid_toFun_one_tmul_add_X_tmul_one hi]
  · simp only [D.charCoeff_eq_zero (Nat.lt_of_not_ge hi)]

/-- For a determinant over an additively cancellative semiring,
{lean}`D (1 + r * r') = D (1 + r' * r)` for any $`r, r'`. This extends
{name (scope := "Mathlib.LinearAlgebra.Matrix.SchurComplement")}`Matrix.det_one_add_mul_comm` to
determinants ([Chenevier, Lemma 1.12(i)](https://arxiv.org/abs/0809.0415)). -/
theorem map_one_add_mul_comm (r r' : R) : D (1 + r * r') = D (1 + r' * r) := by
  rw [apply_eq_lid_toFun, apply_eq_lid_toFun]
  simpa only [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    tmul_add] using congrArg (TensorProduct.lid A A)
      (D.toFun_one_add_mul_comm (S := A) (1 ⊗ₜ r) (1 ⊗ₜ r'))

end IsCancelAdd

/-- The top characteristic coefficient $`\Lambda_d` is the determinant itself. -/
@[simp]
theorem charCoeff_dim (x : R) : D.charCoeff d x = D x := by
  have h := D.map_smul_add_algebraMap 1 0 x
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
    rw [zero_pow (by simp at hi; omega), mul_zero, zero_mul]] at h
  simpa using h.symm

/-- The characteristic coefficients of $`1` are the binomial coefficients. -/
@[simp]
theorem charCoeff_one_eq_choose (i : ℕ) : D.charCoeff i 1 = d.choose i := by
  rcases lt_or_ge d i with hi | hi
  · rw [D.charCoeff_eq_zero hi, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]
  rw [← D.coeff_rid_toFun_one_tmul_add_X_tmul_one hi, ← add_tmul, toFun_tmul_one,
    Algebra.TensorProduct.rid_tmul, one_smul, coeff_one_add_X_pow, Nat.choose_symm hi]

/-- The characteristic coefficients are homogeneous: $`\Lambda_i(a x) = a^i \Lambda_i(x)` for
$`a \in A`. This is the coefficient form of the characteristic polynomial of a twist by a character.
-/
@[simp]
theorem charCoeff_smul (i : ℕ) (a : A) (x : R) :
    D.charCoeff i (a • x) = a ^ i * D.charCoeff i x := by
  rw [charCoeff_def, charCoeff_def, PolynomialLaw.coeff_optionElim_smul, smul_eq_mul]

/-- The trace of a determinant, its first characteristic coefficient $`\Lambda_1`, as an
{lean}`A`-linear map. It is $`0` for a determinant of dimension zero. -/
def trace : R →ₗ[A] A where
  toFun := D.charCoeff 1
  map_add' x y := PolynomialLaw.coeff_optionElim_add_of_exponent_one x y _ _ _
  map_smul' a x := by simp

/-- The trace is the first characteristic coefficient. -/
theorem trace_apply (x : R) : D.trace x = D.charCoeff 1 x :=
  (rfl)

/-- The trace of a determinant over an additively cancellative semiring is central. -/
theorem trace_mul_comm [IsCancelAdd A] (x y : R) : D.trace (x * y) = D.trace (y * x) := by
  simp only [trace_apply, D.charCoeff_mul_comm]

/-- The trace of $`1` is the dimension. -/
@[simp]
theorem trace_one : D.trace 1 = d := by
  rw [trace_apply, charCoeff_one_eq_choose, Nat.choose_one_right]

/-- A determinant of dimension zero has trace zero. -/
@[simp]
theorem trace_eq_zero_of_dim_zero (D : Determinant A R 0) : D.trace = 0 :=
  LinearMap.ext fun x ↦ D.charCoeff_eq_zero zero_lt_one x

/-- *Characteristic coefficients of an inverse.* For a unit {lean}`u` and $`i \le d`,
$`\Lambda_{d - i}(u^{-1}) D(u) = \Lambda_i(u)`: the characteristic polynomial of $`u^{-1}` is the
normalized reciprocal of that of {lean}`u` ({forward}`charpoly_inv`). -/
theorem charCoeff_inv_mul_apply (u : Rˣ) {i : ℕ} (hi : i ≤ d) :
    D.charCoeff (d - i) ↑u⁻¹ * D u = D.charCoeff i u := by
  have hfac : (1 : A[X]) ⊗ₜ[A] (u : R) + X ⊗ₜ 1 =
      (1 ⊗ₜ (u : R)) * (X ⊗ₜ ((u⁻¹ : Rˣ) : R) + 1 ⊗ₜ 1) := by
    simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, add_comm]
  rw [← D.coeff_rid_toFun_one_tmul_add_X_tmul_one hi, hfac, D.isMultiplicative.toFun_mul,
    ← PolynomialLaw.one_tmul_ground, ground_toLaw, toFun_tmul_add_tmul_one, _root_.map_mul,
    map_sum]
  simp only [one_pow, mul_one, Algebra.TensorProduct.rid_tmul, smul_eq_C_mul, coeff_C_mul,
    finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_eq_single_of_mem (d - i) (Finset.mem_range.mpr (by omega)) fun j _ hj ↦ by
    rw [ite_eq_right hj.symm, mul_zero], ite_eq_left rfl, mul_one, mul_comm]

end CommSemiring

section CommRing

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d)

/-- The characteristic polynomial $`\chi(x, X) = D(X - x) \in A[X]` of a determinant at $`x \in R`,
computed after scalar extension to the polynomial ring $`A[X]`. -/
def charpoly (x : R) : A[X] :=
  Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun' A[X] (X ⊗ₜ 1 - 1 ⊗ₜ x))

/-- The characteristic polynomial as the scalar-extended law evaluated at
$`X \otimes 1 - 1 \otimes x`. -/
theorem charpoly_def (x : R) :
    D.charpoly x = Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun' A[X] (X ⊗ₜ 1 - 1 ⊗ₜ x)) :=
  (rfl)

/-- The characteristic polynomial in terms of the characteristic coefficients:
$`\chi(x, X) = \sum_i (-1)^i \Lambda_i(x) X^{d - i}`. -/
theorem charpoly_eq_sum (x : R) :
    D.charpoly x = ∑ i ∈ Finset.range (d + 1), C ((-1) ^ i * D.charCoeff i x) * X ^ (d - i) := by
  have hx : (X : A[X]) ⊗ₜ[A] (1 : R) - 1 ⊗ₜ x = (-1 : A[X]) ⊗ₜ x + X ⊗ₜ 1 := by
    rw [neg_tmul, sub_eq_neg_add]
  rw [charpoly, hx, PolynomialLaw.toFun'_eq_toFun, toFun_tmul_add_tmul_one, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.rid_tmul, smul_eq_C_mul, C_mul, C_pow, C_neg, C_1]
  ring

/-- Evaluating the characteristic polynomial at a scalar {lean}`s` computes the law at
$`s \otimes 1 - 1 \otimes x` over that scalar algebra. -/
theorem aeval_charpoly {S : Type*} [CommRing S] [Algebra A S] (x : R) (s : S) :
    aeval s (D.charpoly x) =
      Algebra.TensorProduct.rid A A S (D.toLaw.toFun S (s ⊗ₜ 1 - 1 ⊗ₜ x)) := by
  rw [charpoly_def, PolynomialLaw.toFun'_eq_toFun, (aeval s).apply_tensorProduct_rid,
    PolynomialLaw.isCompat_apply]
  simp only [map_sub, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, aeval_X, _root_.map_one]

/-- Over the base ring, evaluating the characteristic polynomial at {lean}`s` gives the
determinant of $`s \cdot 1 - x`. -/
theorem eval_charpoly {R : Type*} [Ring R] [Algebra A R] (D : Determinant A R d) (x : R)
    (s : A) : (D.charpoly x).eval s = D (algebraMap A R s - x) := by
  have hs : s ⊗ₜ[A] (1 : R) = 1 ⊗ₜ[A] algebraMap A R s :=
    Algebra.TensorProduct.algebraMap_apply' s
  rw [← Polynomial.coe_aeval_eq_eval, D.aeval_charpoly, hs, ← tmul_sub,
    D.toLaw.rid_toFun_one_tmul, ground_toLaw, Algebra.algebraMap_self_apply]

/-- Over a commutative ring, the characteristic polynomial of a product is invariant under
exchanging its two factors, extending {name}`Matrix.charpoly_mul_comm` to determinants. This is the
characteristic-polynomial form of [Chenevier, Lemma 1.12(i)](https://arxiv.org/abs/0809.0415). -/
theorem charpoly_mul_comm (x y : R) : D.charpoly (x * y) = D.charpoly (y * x) := by
  simp only [charpoly_eq_sum, D.charCoeff_mul_comm]

/-- The characteristic polynomial is invariant under conjugation by a unit, extending
{name}`Matrix.charpoly_units_conj` to determinants. -/
@[simp]
theorem charpoly_units_conj (u : Rˣ) (x : R) : D.charpoly (u * x * ↑u⁻¹) = D.charpoly x := by
  rw [charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- The characteristic polynomial is invariant under conjugation $`u^{-1} \cdot x \cdot u` by a
unit, extending {name}`Matrix.charpoly_units_conj'` to determinants. -/
@[simp]
theorem charpoly_units_conj' (u : Rˣ) (x : R) : D.charpoly (↑u⁻¹ * x * u) = D.charpoly x := by
  simpa using D.charpoly_units_conj u⁻¹ x

/-- The coefficient of $`X^j` in the characteristic polynomial is $`(-1)^{d - j} \Lambda_{d - j}(x)`
for $`j \le d`, and $`0` above the dimension. -/
theorem coeff_charpoly (x : R) (j : ℕ) :
    (D.charpoly x).coeff j = if j ≤ d then (-1) ^ (d - j) * D.charCoeff (d - j) x else 0 := by
  rw [charpoly_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single_of_mem (d - j) (Finset.mem_range.mpr (by omega)) fun i hi' hi ↦
      ite_eq_right (by simp at hi'; omega), ite_eq_left (by omega)]
  · exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by simp at hi; omega)

/-- Two determinants of the same degree have equal characteristic polynomials at their
respective inputs exactly when all their characteristic coefficients agree there. -/
theorem charpoly_eq_iff_charCoeff_eq {R' : Type*} [Semiring R'] [Algebra A R']
    (E : Determinant A R' d) {x : R} {y : R'} :
    D.charpoly x = E.charpoly y ↔ ∀ i, D.charCoeff i x = E.charCoeff i y := by
  constructor
  · intro h i
    by_cases hi : i ≤ d
    · have hc := congrArg (fun p : A[X] ↦ p.coeff (d - i)) h
      simp only [coeff_charpoly, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hi] at hc
      exact (isUnit_neg_one.pow i).isRegular.left hc
    · rw [D.charCoeff_eq_zero (lt_of_not_ge hi), E.charCoeff_eq_zero (lt_of_not_ge hi)]
  · intro h
    ext j
    rw [D.coeff_charpoly, E.coeff_charpoly, h]

/-- The characteristic polynomial has degree at most the dimension. -/
theorem charpoly_natDegree_le (x : R) : (D.charpoly x).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by rw [coeff_charpoly, ite_eq_right (by omega)]

/-- The coefficient of $`X^d` in the characteristic polynomial is $`1`. -/
theorem coeff_charpoly_dim (x : R) : (D.charpoly x).coeff d = 1 := by
  rw [coeff_charpoly, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, charCoeff_zero]

/-- The characteristic polynomial is monic. -/
theorem charpoly_monic (x : R) : (D.charpoly x).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one d (D.charpoly_natDegree_le x) (D.coeff_charpoly_dim x)

/-- Over a nontrivial ring, the characteristic polynomial has degree exactly the dimension. -/
@[simp]
theorem charpoly_natDegree_eq_dim [Nontrivial A] (x : R) : (D.charpoly x).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero (D.charpoly_natDegree_le x)
    (by rw [coeff_charpoly_dim]; exact one_ne_zero)

/-- The constant term of the characteristic polynomial is $`(-1)^d D x`. -/
@[simp]
theorem eval_zero_charpoly (x : R) : (D.charpoly x).eval 0 = (-1) ^ d * D x := by
  rw [← coeff_zero_eq_eval_zero, coeff_charpoly, ite_eq_left (Nat.zero_le d), Nat.sub_zero,
    charCoeff_dim]

/-- The value of a determinant is $`(-1)^d` times the constant term of the characteristic
polynomial. -/
theorem apply_eq_neg_one_pow_mul_eval_zero_charpoly (x : R) :
    D x = (-1) ^ d * (D.charpoly x).eval 0 := by
  rw [eval_zero_charpoly, neg_one_pow_mul_neg_one_pow_mul]

/-- A determinant whose characteristic polynomial at {lean}`r` is $`\prod_j (X - a_j)` takes the
value $`\prod_j a_j` at {lean}`r`. -/
theorem apply_eq_prod_of_charpoly_eq_prod {r : R} {a : Fin d → A}
    (h : D.charpoly r = ∏ j, (X - C (a j))) : D r = ∏ j, a j := by
  rw [apply_eq_neg_one_pow_mul_eval_zero_charpoly, h, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin, neg_one_pow_mul_neg_one_pow_mul]

/-- In positive dimension, the trace is minus the coefficient of $`X^{d - 1}` in the
characteristic polynomial. -/
theorem trace_eq_neg_charpoly_coeff (hd : 0 < d) (x : R) :
    D.trace x = -(D.charpoly x).coeff (d - 1) := by
  rw [coeff_charpoly, ite_eq_left (Nat.sub_le d 1), Nat.sub_sub_self hd, pow_one, neg_one_mul,
    neg_neg, trace_apply]

/-- The trace is minus the second coefficient ({name}`Polynomial.nextCoeff`) of the characteristic
polynomial, in every dimension, including zero. -/
theorem trace_eq_neg_charpoly_nextCoeff (x : R) : D.trace x = -(D.charpoly x).nextCoeff := by
  nontriviality A
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [trace_eq_zero_of_dim_zero, LinearMap.zero_apply,
      nextCoeff_eq_zero.mpr (Or.inl (D.charpoly_natDegree_eq_dim x)), neg_zero]
  · rw [trace_eq_neg_charpoly_coeff D hd,
      nextCoeff_of_natDegree_pos (by rw [charpoly_natDegree_eq_dim]; omega),
      charpoly_natDegree_eq_dim]

/-- The characteristic polynomial of $`1` is $`(X - 1)^d`. -/
@[simp]
theorem charpoly_one : D.charpoly 1 = (X - 1) ^ d := by
  rw [charpoly, ← sub_tmul, PolynomialLaw.toFun'_eq_toFun, toFun_tmul_one,
    Algebra.TensorProduct.rid_tmul, one_smul]

/-- *Characteristic polynomial under scaling.* The coefficient of $`X^j` in $`\chi(a x, X)` is
$`a^{d - j}` times that in $`\chi(x, X)`: scaling by {lean}`a` scales the roots by {lean}`a`. -/
@[simp]
theorem coeff_charpoly_smul (a : A) (x : R) (j : ℕ) :
    (D.charpoly (a • x)).coeff j = a ^ (d - j) * (D.charpoly x).coeff j := by
  rw [coeff_charpoly, coeff_charpoly]
  split_ifs
  · rw [charCoeff_smul]
    ring
  · rw [mul_zero]

/-- *Normalized reciprocal characteristic polynomial*, coefficientwise. For a unit {lean}`u` and
$`i \le d`, the coefficient of $`X^i` in $`\chi(u^{-1}, X)`, multiplied by $`\chi(u, 0)`, is the
coefficient of $`X^{d - i}` in $`\chi(u, X)`. -/
theorem coeff_charpoly_inv_mul_eval_zero (u : Rˣ) {i : ℕ} (hi : i ≤ d) :
    (D.charpoly ↑u⁻¹).coeff i * (D.charpoly u).eval 0 = (D.charpoly u).coeff (d - i) := by
  rw [eval_zero_charpoly, coeff_charpoly, coeff_charpoly, ite_eq_left hi,
    ite_eq_left (Nat.sub_le d i),
    Nat.sub_sub_self hi, ← D.charCoeff_inv_mul_apply u hi]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, pow_add]
  calc (-1) ^ k * D.charCoeff k ↑u⁻¹ * ((-1) ^ i * (-1) ^ k * D u)
      = (-1) ^ k * ((-1) ^ k * ((-1) ^ i * (D.charCoeff k ↑u⁻¹ * D u))) := by ring
    _ = (-1) ^ i * (D.charCoeff k ↑u⁻¹ * D u) := neg_one_pow_mul_neg_one_pow_mul _ _

/-- *Normalized reciprocal characteristic polynomial.* For a unit {lean}`u`,
$`\chi(u, 0) \chi(u^{-1}, X) = X^d \chi(u, X^{-1})`, the reflection of $`\chi(u, X)` in degree
{lean}`d`: the roots of $`\chi(u^{-1}, X)` are the inverses of those of $`\chi(u, X)`. -/
theorem C_eval_zero_mul_charpoly_inv (u : Rˣ) :
    C ((D.charpoly u).eval 0) * D.charpoly ↑u⁻¹ = (D.charpoly u).reflect d := by
  ext j
  rw [coeff_C_mul, coeff_reflect, mul_comm]
  rcases le_or_gt j d with hj | hj
  · rw [revAt_le hj, coeff_charpoly_inv_mul_eval_zero _ _ hj]
  · rw [revAt_eq_self_of_lt hj, coeff_charpoly, coeff_charpoly, ite_eq_right hj.not_ge,
      ite_eq_right hj.not_ge, zero_mul]

/-- *Normalized reciprocal characteristic polynomial*, solved for $`\chi(u^{-1}, X)`: it is
$`\chi(u, 0)^{-1} X^d \chi(u, X^{-1})`, where $`\chi(u, 0)^{-1} = (-1)^d D(u^{-1})`. -/
theorem charpoly_inv (u : Rˣ) :
    D.charpoly ↑u⁻¹ = C ((-1) ^ d * D ↑u⁻¹) * (D.charpoly u).reflect d := by
  rw [← C_eval_zero_mul_charpoly_inv, ← mul_assoc, ← C_mul, mul_right_comm,
    ← apply_eq_neg_one_pow_mul_eval_zero_charpoly, ← map_mul, Units.mul_inv, map_one, C_1,
    one_mul]

end CommRing

section AlgHomPow

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]

/-- The {lean}`d`-th power $`x \mapsto \varphi(x)^d` of an {lean}`A`-algebra map
{lean}`φ : R →ₐ[A] A`, a {lean}`d`-dimensional determinant. -/
def algHomPow (φ : R →ₐ[A] A) (d : ℕ) : Determinant A R d where
  toLaw := (PolynomialLaw.power A A d).comp φ.toLinearMap.toPolynomialLaw
  isHomogeneousOfDegree := by
    simpa using (PolynomialLaw.isHomogeneousOfDegree_power d).comp
      φ.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  isMultiplicative :=
    (PolynomialLaw.isMultiplicative_power A A d).comp φ.isMultiplicative_toPolynomialLaw

/-- After scalar extension to {lean}`S`, the law of {lean}`algHomPow φ d` is the {lean}`d`-th power
of {lean}`φ` extended to {lean}`S`. -/
@[simp]
theorem algHomPow_toFun' (φ : R →ₐ[A] A) (d : ℕ) (S : Type u) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R) :
    (algHomPow φ d).toLaw.toFun' S x = Algebra.TensorProduct.map (AlgHom.id A S) φ x ^ d := by
  rw [algHomPow, PolynomialLaw.comp_toFun', Function.comp_apply, PolynomialLaw.power_toFun',
    LinearMap.toPolynomialLaw_toFun', LinearMap.baseChange_eq_lTensor,
    AlgHom.lTensor_toLinearMap_apply]

/-- After scalar extension to {lean}`S` in any universe, the law of {lean}`algHomPow φ d` is the
{lean}`d`-th power of {lean}`φ` extended to {lean}`S`. -/
@[simp]
theorem algHomPow_toFun (φ : R →ₐ[A] A) (d : ℕ) (S : Type*) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R) :
    (algHomPow φ d).toLaw.toFun S x = Algebra.TensorProduct.map (AlgHom.id A S) φ x ^ d := by
  rw [algHomPow, PolynomialLaw.toFun_comp_apply, PolynomialLaw.power_toFun,
    LinearMap.toPolynomialLaw_toFun, LinearMap.baseChange_eq_lTensor,
    AlgHom.lTensor_toLinearMap_apply]

/-- The value of {lean}`algHomPow φ d` at {lean}`x` is {lean}`φ x ^ d`. -/
@[simp]
theorem algHomPow_apply (φ : R →ₐ[A] A) (d : ℕ) (x : R) : algHomPow φ d x = φ x ^ d := by
  simp [apply_eq_lid_toFun]

/-- The characteristic coefficients of {lean}`algHomPow φ d` at {lean}`x` are
{lean}`d.choose i * φ x ^ i`. -/
@[simp]
theorem charCoeff_algHomPow (φ : R →ₐ[A] A) (d i : ℕ) (x : R) :
    (algHomPow φ d).charCoeff i x = d.choose i * φ x ^ i := by
  rcases lt_or_ge d i with hi | hi
  · rw [charCoeff_eq_zero _ hi, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
  rw [← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi, algHomPow_toFun]
  simp [Algebra.smul_def, add_comm _ X, coeff_X_add_C_pow, Nat.sub_sub_self hi,
    Nat.choose_symm hi, mul_comm]

/-- The trace of {lean}`algHomPow φ d` at {lean}`x` is {lean}`d * φ x`. -/
@[simp]
theorem trace_algHomPow (φ : R →ₐ[A] A) (d : ℕ) (x : R) :
    (algHomPow φ d).trace x = d * φ x := by
  rw [trace_apply, charCoeff_algHomPow, Nat.choose_one_right, pow_one]

end AlgHomPow

section AlgHomPowCharpoly

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]

/-- The characteristic polynomial of {lean}`algHomPow φ d` at {lean}`x` is $`(X - \varphi x)^d`. -/
@[simp]
theorem charpoly_algHomPow (φ : R →ₐ[A] A) (d : ℕ) (x : R) :
    (algHomPow φ d).charpoly x = (X - C (φ x)) ^ d := by
  simp [charpoly, algHomPow_toFun', Algebra.TensorProduct.rid_tmul, smul_eq_C_mul]

end AlgHomPowCharpoly

section AlgHomDet

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The determinant $`\det \circ \rho` of a matrix representation {lean}`ρ : R →ₐ[A] Matrix n n A`,
a $`\operatorname{card} n`-dimensional determinant. After scalar extension to a commutative ring
$`S`, it is the determinant of {lean}`ρ` extended to $`S` ({forward}`algHomDet_toFun`). -/
def algHomDet (ρ : R →ₐ[A] Matrix n n A) : Determinant A R (Fintype.card n) where
  toLaw := (PolynomialLaw.det n A).comp ρ.toLinearMap.toPolynomialLaw
  isHomogeneousOfDegree := by
    simpa using (PolynomialLaw.isHomogeneousOfDegree_det (n := n) (A := A)).comp
      ρ.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  isMultiplicative := PolynomialLaw.isMultiplicative_det.comp ρ.isMultiplicative_toPolynomialLaw

/-- The law of {lean}`algHomDet ρ` is the determinant law composed with {lean}`ρ`. -/
theorem toLaw_algHomDet (ρ : R →ₐ[A] Matrix n n A) :
    (algHomDet ρ).toLaw = (PolynomialLaw.det n A).comp ρ.toLinearMap.toPolynomialLaw :=
  (rfl)

/-- After scalar extension to a commutative ring {lean}`S`, the law of {lean}`algHomDet ρ` is the
determinant of {lean}`ρ` extended to {lean}`S`, read in {lean}`Matrix n n S`. -/
@[simp]
theorem algHomDet_toFun (ρ : R →ₐ[A] Matrix n n A) (S : Type*) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) :
    (algHomDet ρ).toLaw.toFun S x =
      (TauCeti.Algebra.matrixBaseChangeAlgEquiv A S n
        (Algebra.TensorProduct.map (AlgHom.id A S) ρ x)).det ⊗ₜ 1 := by
  simp [toLaw_algHomDet, PolynomialLaw.toFun_comp_apply, LinearMap.baseChange_eq_lTensor,
    AlgHom.lTensor_toLinearMap_apply]

/-- After scalar extension to any commutative {lean}`A`-algebra {lean}`S`, the law of
{lean}`algHomDet ρ` is the Leibniz formula, with the signs acting through {lean}`A`, for {lean}`ρ`
extended to {lean}`S`. Over a commutative ring this is {name}`algHomDet_toFun`. -/
theorem algHomDet_toFun_eq_leibniz (ρ : R →ₐ[A] Matrix n n A) (S : Type*) [CommSemiring S]
    [Algebra A S] (x : S ⊗[A] R) :
    (algHomDet ρ).toLaw.toFun S x = (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : A) •
      ∏ i, TauCeti.Algebra.matrixBaseChangeAlgEquiv A S n
        (Algebra.TensorProduct.map (AlgHom.id A S) ρ x) (σ i) i) ⊗ₜ 1 := by
  simp [toLaw_algHomDet, PolynomialLaw.toFun_comp_apply, PolynomialLaw.det_toFun_eq_leibniz,
    LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply]

/-- The value of {lean}`algHomDet ρ` at {lean}`x` is $`\det(\rho(x))`. -/
@[simp]
theorem algHomDet_apply (ρ : R →ₐ[A] Matrix n n A) (x : R) : algHomDet ρ x = (ρ x).det := by
  simp [apply_eq_lid_toFun]

/-- The characteristic polynomial of {lean}`algHomDet ρ` at {lean}`x` is that of the matrix
{lean}`ρ x`. -/
@[simp]
theorem charpoly_algHomDet (ρ : R →ₐ[A] Matrix n n A) (x : R) :
    (algHomDet ρ).charpoly x = (ρ x).charpoly := by
  rw [charpoly, PolynomialLaw.toFun'_eq_toFun, algHomDet_toFun]
  simp only [Algebra.TensorProduct.rid_tmul, one_smul, Matrix.charpoly]
  congr 1
  ext i j
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.algebraMap_matrix_apply,
    Algebra.smul_def]

/-- The trace of {lean}`algHomDet ρ` at {lean}`x` is the trace of the matrix {lean}`ρ x`. -/
@[simp]
theorem trace_algHomDet (ρ : R →ₐ[A] Matrix n n A) (x : R) :
    (algHomDet ρ).trace x = (ρ x).trace := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [trace_apply, charCoeff_eq_zero _ (by simp), Matrix.trace, Finset.univ_eq_empty,
      Finset.sum_empty]
  · rw [trace_eq_neg_charpoly_coeff _ Fintype.card_pos, charpoly_algHomDet,
      Matrix.trace_eq_neg_charpoly_coeff]

/-- Postcomposing a matrix representation with a matrix-algebra endomorphism preserves its
determinant. In particular, two matrix splittings of the same algebra over a common coefficient
ring and of the same matrix degree give the same determinant, with the indices identified if
needed. -/
@[simp]
theorem _root_.AlgHom.algHomDet_comp (σ : AlgHom A (Matrix n n A) (Matrix n n A))
    (ρ : R →ₐ[A] Matrix n n A) : algHomDet (σ.comp ρ) = algHomDet ρ := by
  ext1
  simp only [toLaw_algHomDet, AlgHom.comp_toLinearMap, LinearMap.toPolynomialLaw_comp,
    PolynomialLaw.comp_assoc, AlgHom.det_comp_toPolynomialLaw]

end AlgHomDet

end Determinant

end TauCeti
