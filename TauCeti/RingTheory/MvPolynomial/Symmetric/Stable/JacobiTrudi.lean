/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi--Trudi identities in the symmetric functions and $`\omega(s_{\lambda}) = s_{\lambda^t}`

Over a commutative ring $`R`, the Schur function of a partition $`\mu` in the ring $`\Lambda_R` of
symmetric functions is given by the two Jacobi--Trudi determinants

$`s_{\mu} = \det (h_{\mu_i - i + j})_{0 \le i, j < r}` and
$`s_{\mu} = \det (e_{\mu^t_i - i + j})_{0 \le i, j < r'}`,

for every $`r` at least the number of parts (rows) of $`\mu` and every $`r'` at least its largest
part (number of columns of $`\mu`, i.e. parts of the conjugate partition $`\mu^t`). The indices are
integers, and $`h_m = e_m = 0` for $`m < 0`; these are {forward}`TauCeti.SymmetricFunction.hsymmInt`
and {forward}`TauCeti.SymmetricFunction.esymmInt`. Both identities follow from their versions in
finitely many variables ({name}`TauCeti.schurPoly_eq_det_hsymmInt` and
{name}`Nat.Partition.schurPoly_eq_det_esymmInt`), since a symmetric function is determined by its
specializations to the alphabets {forward_lean}`Fin d`. In the same way, for a pair of diagrams
$`\mu \le \lambda` the determinant $`\det(h_{\lambda_i - \mu_j - i + j})` of the skew Jacobi--Trudi
identity equals the determinant $`\det(e_{\lambda^t_i - \mu^t_j - i + j})` of its dual form
({forward}`TauCeti.SymmetricFunction.det_skew_hsymmInt_eq_det_skew_esymmInt`).

The algebra involution $`\omega` ({name}`TauCeti.SymmetricFunction.omega`) exchanges $`h_m` and
$`e_m` in every integer degree, so it carries the dual Jacobi--Trudi determinant of $`\mu` into the
Jacobi--Trudi determinant of $`\mu^t`, giving $`\omega(s_{\mu}) = s_{\mu^t}`
({forward}`TauCeti.SymmetricFunction.omega_of_stableSchur`). Because the Schur functions of degree
$`n` form an $`R`-basis of the degree-$`n` symmetric functions ({name}`TauCeti.stableSchurBasis`),
$`\omega` preserves the grading: its restriction to degree $`n` is the linear involution
{forward}`TauCeti.stableOmega` applied to $`R` and $`n` permuting the Schur basis by partition
conjugation.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.hsymmInt` applied to $`R` and $`m`: the complete homogeneous
  symmetric function $`h_m` for $`m \ge 0`, and $`0` for $`m < 0`.
* {forward}`TauCeti.SymmetricFunction.esymmInt` applied to $`R` and $`m`: the elementary symmetric
  function $`e_m` for $`m \ge 0`, and $`0` for $`m < 0`.
* {forward}`TauCeti.SymmetricFunction.hsymmToeplitz` applied to $`R` and $`n`: the Toeplitz matrix
  $`(h_{j - i})_{0 \le i, j < n}`.
* {forward}`TauCeti.SymmetricFunction.esymmToeplitz` applied to $`R` and $`n`: the signed Toeplitz
  matrix $`((-1)^{j - i} e_{j - i})_{0 \le i, j < n}`.
* {forward}`TauCeti.stableOmega` applied to $`R` and $`n`: the degree-$`n` linear involution induced
  by $`\omega`, sending $`s_{\mu}` to $`s_{\mu^t}`.

## Main results

* {forward}`TauCeti.SymmetricFunction.sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt`: the
  integer-indexed $`h`--$`e` relation
  $`\sum_{k = i}^j h_{k - i} (-1)^{j - k} e_{j - k} = \delta_{ij}` in $`\Lambda_R`.
* {forward}`TauCeti.SymmetricFunction.hsymmToeplitz_mul_esymmToeplitz`: the two Toeplitz matrices
  are inverse to each other.
* {forward}`TauCeti.SymmetricFunction.det_esymmToeplitz`: the signed elementary Toeplitz matrix has
  determinant $`1`.
* {forward}`TauCeti.SymmetricFunction.of_stableSchur_eq_det_hsymmInt`,
  {forward}`TauCeti.SymmetricFunction.of_stableSchur_shapePartition_eq_det_hsymmInt`: *the
  Jacobi--Trudi identity* $`s_{\mu} = \det (h_{\mu_i - i + j})` in $`\Lambda_R`.
* {forward}`TauCeti.SymmetricFunction.of_stableSchur_eq_det_esymmInt`,
  {forward}`TauCeti.SymmetricFunction.of_stableSchur_eq_det_esymmInt_conjugate`,
  {forward}`TauCeti.SymmetricFunction.of_stableSchur_shapePartition_eq_det_esymmInt`: *the dual
  Jacobi--Trudi identity* $`s_{\mu} = \det (e_{\mu^t_i - i + j})` in $`\Lambda_R`.
* {forward}`TauCeti.SymmetricFunction.det_skew_hsymmInt_eq_det_skew_esymmInt`: for diagrams $`\mu`
  and $`\lambda`, $`\det(h_{\lambda_i - \mu_j - i + j}) = \det(e_{\lambda^t_i - \mu^t_j - i + j})`
  in $`\Lambda_R`, the determinants of the skew Jacobi--Trudi identity and of its dual.
* {forward}`TauCeti.SymmetricFunction.omega_hsymmInt`,
  {forward}`TauCeti.SymmetricFunction.omega_esymmInt`: $`\omega(h_m) = e_m` and $`\omega(e_m) = h_m`
  in every integer degree.
* {forward}`TauCeti.SymmetricFunction.omega_of_stableSchur`,
  {forward}`TauCeti.SymmetricFunction.omega_of_stableSchur_shapePartition`:
  *$`\omega(s_{\mu}) = s_{\mu^t}`*, for a partition and for a Young diagram.
* {forward}`TauCeti.SymmetricFunction.of_stableSchur_singletonSecondRow_eq_hsymm`,
  {forward}`TauCeti.SymmetricFunction.of_stableSchur_conjugate_singletonSecondRow_eq_esymm`:
  $`s_{(n + 1, 1)} = h_{n + 1} h_1 - h_{n + 2}` and $`s_{(2, 1^n)} = e_{n + 1} e_1 - e_{n + 2}`.
* {forward}`TauCeti.SymmetricFunction.omega_comp_lof`,
  {forward}`TauCeti.SymmetricFunction.omega_of`, {forward}`TauCeti.SymmetricFunction.omega_apply`,
  {forward}`TauCeti.SymmetricFunction.lmap_stableOmega`: $`\omega` acts degree by degree as
  {forward}`TauCeti.stableOmega`.
* {forward}`TauCeti.stableOmega_stableSchur`, {forward}`TauCeti.stableOmega_stableEsymm`,
  {forward}`TauCeti.stableOmega_stableHsymm`, {forward}`TauCeti.stableOmega_stablePsum`,
  {forward}`TauCeti.stableOmega_stablePsumPart`, {forward}`TauCeti.stableOmega_stableSymmetricMul`,
  {forward}`TauCeti.stableSymmetricMap_stableOmega`: the action of {forward}`TauCeti.stableOmega` on
  the standard families, on homogeneous products, and under change of coefficients.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 3, (3.4), (3.5), and (3.8), and Section 5, (5.4) and (5.5).
-/

public section

namespace TauCeti

open MvPolynomial DirectSum

namespace SymmetricFunction

/-! ### Integer-indexed complete and elementary symmetric functions -/

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The *complete homogeneous symmetric function of integer degree* {lean}`m`: $`h_m` for $`m \ge 0`
and $`0` for $`m < 0`. This is the indexing of the Jacobi--Trudi determinant
{forward}`TauCeti.SymmetricFunction.of_stableSchur_eq_det_hsymmInt`. -/
noncomputable def hsymmInt (m : ℤ) : SymmetricFunction R :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableHsymm R m.toNat) else 0

/-- The *elementary symmetric function of integer degree* {lean}`m`: $`e_m` for $`m \ge 0` and $`0`
for $`m < 0`. This is the indexing of the dual Jacobi--Trudi determinant
{forward}`TauCeti.SymmetricFunction.of_stableSchur_eq_det_esymmInt`. -/
noncomputable def esymmInt (m : ℤ) : SymmetricFunction R :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableEsymm R m.toNat) else 0

variable {R}

/-- In a nonnegative degree, {name}`TauCeti.SymmetricFunction.hsymmInt` is $`h_m`. -/
@[simp]
theorem hsymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    hsymmInt R m = DirectSum.of _ m.toNat (stableHsymm R m.toNat) := by
  simp [hsymmInt, hm]

/-- In a natural-number degree, {name}`TauCeti.SymmetricFunction.hsymmInt` is $`h_n`. -/
theorem hsymmInt_natCast (n : ℕ) :
    hsymmInt R n = DirectSum.of _ n (stableHsymm R n) := by
  simp

/-- In a negative degree, {name}`TauCeti.SymmetricFunction.hsymmInt` vanishes. -/
@[simp]
theorem hsymmInt_of_neg {m : ℤ} (hm : m < 0) : hsymmInt R m = 0 := by
  simp [hsymmInt, not_le.mpr hm]

/-- $`h_0 = 1`. -/
theorem hsymmInt_zero : hsymmInt R 0 = 1 := by
  simp

/-- In a nonnegative degree, {name}`TauCeti.SymmetricFunction.esymmInt` is $`e_m`. -/
@[simp]
theorem esymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    esymmInt R m = DirectSum.of _ m.toNat (stableEsymm R m.toNat) := by
  simp [esymmInt, hm]

/-- In a natural-number degree, {name}`TauCeti.SymmetricFunction.esymmInt` is $`e_n`. -/
theorem esymmInt_natCast (n : ℕ) :
    esymmInt R n = DirectSum.of _ n (stableEsymm R n) := by
  simp

/-- In a negative degree, {name}`TauCeti.SymmetricFunction.esymmInt` vanishes. -/
@[simp]
theorem esymmInt_of_neg {m : ℤ} (hm : m < 0) : esymmInt R m = 0 := by
  simp [esymmInt, not_le.mpr hm]

/-- $`e_0 = 1`. -/
theorem esymmInt_zero : esymmInt R 0 = 1 := by
  simp

/-- At a difference $`n - i` of natural numbers, {name}`TauCeti.SymmetricFunction.hsymmInt` is
$`h_{n - i}` when $`i \le n`, and $`0` otherwise. -/
theorem hsymmInt_natCast_sub (n i : ℕ) :
    hsymmInt R (n - i) = if i ≤ n then DirectSum.of _ (n - i) (stableHsymm R (n - i)) else 0 := by
  split_ifs with h
  · rw [← Nat.cast_sub h, hsymmInt_natCast]
  · exact hsymmInt_of_neg (by omega)

/-- At a difference $`n - i` of natural numbers, {name}`TauCeti.SymmetricFunction.esymmInt` is
$`e_{n - i}` when $`i \le n`, and $`0` otherwise. -/
theorem esymmInt_natCast_sub (n i : ℕ) :
    esymmInt R (n - i) = if i ≤ n then DirectSum.of _ (n - i) (stableEsymm R (n - i)) else 0 := by
  split_ifs with h
  · rw [← Nat.cast_sub h, esymmInt_natCast]
  · exact esymmInt_of_neg (by omega)

/-- In {lean}`d` variables, {name}`TauCeti.SymmetricFunction.hsymmInt` specializes to
{name}`TauCeti.hsymmInt`. -/
@[simp]
theorem specialization_hsymmInt (d : ℕ) (m : ℤ) :
    specialization R d (hsymmInt R m) = TauCeti.hsymmInt (Fin d) R m := by
  rcases le_or_gt 0 m with hm | hm
  · simp [hsymmInt, hm]
  · simp [hm]

/-- In {lean}`d` variables, {name}`TauCeti.SymmetricFunction.esymmInt` specializes to
{name}`TauCeti.esymmInt`. -/
@[simp]
theorem specialization_esymmInt (d : ℕ) (m : ℤ) :
    specialization R d (esymmInt R m) = TauCeti.esymmInt (Fin d) R m := by
  rcases le_or_gt 0 m with hm | hm
  · simp [esymmInt, hm]
  · simp [hm]

/-- Changing coefficients fixes {name}`TauCeti.SymmetricFunction.hsymmInt`. -/
@[simp]
theorem map_hsymmInt {S : Type*} [CommSemiring S] (f : R →+* S) (m : ℤ) :
    map f (hsymmInt R m) = hsymmInt S m := by
  unfold hsymmInt
  split_ifs <;> simp

/-- Changing coefficients fixes {name}`TauCeti.SymmetricFunction.esymmInt`. -/
@[simp]
theorem map_esymmInt {S : Type*} [CommSemiring S] (f : R →+* S) (m : ℤ) :
    map f (esymmInt R m) = esymmInt S m := by
  unfold esymmInt
  split_ifs <;> simp

end CommSemiring

/-! ### The $`h`--$`e` convolution and the $`h` and signed $`e` Toeplitz matrices -/

section ToeplitzSemiring

variable (R : Type*) [CommSemiring R]

/-- The *Toeplitz matrix of complete homogeneous symmetric functions*
$`(h_{j - i})_{0 \le i, j < n}`, with negative indices read as $`0`. -/
noncomputable def hsymmToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun i j => hsymmInt R (((j : ℕ) : ℤ) - (i : ℕ))

/-- The entry of {name}`TauCeti.SymmetricFunction.hsymmToeplitz` at $`(i, j)`. -/
@[simp]
theorem hsymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    hsymmToeplitz R n i j = hsymmInt R (((j : ℕ) : ℤ) - (i : ℕ)) := by
  simp [hsymmToeplitz]

end ToeplitzSemiring

section Toeplitz

variable (R : Type*) [CommRing R]

/-- *The integer-indexed $`h`--$`e` convolution* in $`\Lambda_R`:
$`\sum_{k = i}^j h_{k - i} \cdot (-1)^{j - k} e_{j - k} = \delta_{ij}`, the sum being empty for
$`j < i`. -/
theorem sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt {i j : ℕ} :
    ∑ k ∈ Finset.Icc i j,
        hsymmInt R ((k : ℤ) - i) *
          ((-1 : SymmetricFunction R) ^ ((j : ℤ) - k).toNat * esymmInt R ((j : ℤ) - k)) =
      if i = j then 1 else 0 := by
  refine ext_specialization fun d => ?_
  rw [apply_ite (specialization R d), map_one, map_zero,
    ← TauCeti.sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt (σ := Fin d) R]
  simp

/-- The *signed Toeplitz matrix of elementary symmetric functions*
$`((-1)^{j - i} e_{j - i})_{0 \le i, j < n}`, with negative indices read as $`0`. -/
noncomputable def esymmToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun i j =>
    (-1 : SymmetricFunction R) ^ (((j : ℕ) : ℤ) - (i : ℕ)).toNat * esymmInt R ((j : ℕ) - (i : ℕ))

/-- The entry of {name}`TauCeti.SymmetricFunction.esymmToeplitz` at $`(i, j)`. -/
@[simp]
theorem esymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    esymmToeplitz R n i j =
      (-1 : SymmetricFunction R) ^ (((j : ℕ) : ℤ) - (i : ℕ)).toNat *
        esymmInt R ((j : ℕ) - (i : ℕ)) := by
  simp [esymmToeplitz]

/-- The sign of an entry of the signed elementary Toeplitz matrix may be written as
$`(-1)^{i + j}`: the two agree on and above the diagonal, and below it the entry vanishes. -/
theorem esymmToeplitz_apply_eq_neg_one_pow_add_mul (n : ℕ) (i j : Fin n) :
    esymmToeplitz R n i j =
      (-1 : SymmetricFunction R) ^ ((i : ℕ) + j) * esymmInt R ((j : ℕ) - (i : ℕ)) := by
  rw [esymmToeplitz_apply]
  rcases le_or_gt (i : ℕ) j with hij | hij
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    rw [show (((j : ℕ) : ℤ) - (i : ℕ)).toNat = d by omega,
      show (i : ℕ) + j = d + 2 * i by omega]
    simp [pow_add, pow_mul]
  · rw [esymmInt_of_neg (by omega), mul_zero, mul_zero]

/-- The signed Toeplitz matrix $`((-1)^{j - i} e_{j - i})` is upper unitriangular, so its
determinant is $`1`. -/
@[simp]
theorem det_esymmToeplitz (n : ℕ) : (esymmToeplitz R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular fun i j (h : j < i) ↦ by
    rw [esymmToeplitz_apply, esymmInt_of_neg (by have := Fin.lt_def.mp h; omega), mul_zero]]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- *The Toeplitz matrices of $`h` and signed $`e` are inverse* in $`\Lambda_R`:
$`(h_{j - i}) \cdot ((-1)^{j - i} e_{j - i}) = 1`. This is the matrix form of the $`h`--$`e`
convolution {name}`TauCeti.SymmetricFunction.sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt`, and
follows from its finite-variable version {name}`TauCeti.hsymmToeplitz_mul_esymmToeplitz` by
specialization. -/
theorem hsymmToeplitz_mul_esymmToeplitz (n : ℕ) :
    hsymmToeplitz R n * esymmToeplitz R n = 1 := by
  refine Matrix.ext fun i j => ext_specialization fun d => ?_
  have h := congrFun (congrFun (TauCeti.hsymmToeplitz_mul_esymmToeplitz (Fin d) R n) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite (specialization R d)] using h

end Toeplitz

/-! ### The Jacobi--Trudi identities and $`\omega(s_{\mu}) = s_{\mu^t}` -/

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *$`\omega(h_m) = e_m`* in every integer degree. -/
@[simp]
theorem omega_hsymmInt (m : ℤ) : omega R (hsymmInt R m) = esymmInt R m := by
  unfold hsymmInt esymmInt
  split_ifs <;> simp

/-- *$`\omega(e_m) = h_m`* in every integer degree. -/
@[simp]
theorem omega_esymmInt (m : ℤ) : omega R (esymmInt R m) = hsymmInt R m := by
  rw [← omega_hsymmInt, omega_omega]

/-- *The Jacobi--Trudi identity* in the symmetric functions: the Schur function of a partition
{lean}`μ` is $`\det (h_{\mu_i - i + j})_{0 \le i, j < r}` for every {lean}`r` at least the number of
parts of {lean}`μ`, where $`\mu_i` is the $`i`-th largest part ($`0` past the last part) and
$`h_m = 0` for $`m < 0`. -/
theorem of_stableSchur_eq_det_hsymmInt (μ : n.Partition) {r : ℕ} (hr : μ.parts.card ≤ r) :
    DirectSum.of _ n (stableSchur R μ) =
      (Matrix.of fun i j : Fin r =>
        hsymmInt R (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det :=
  ext_specialization fun d => by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_eq_det_hsymmInt μ hr,
      AlgHom.map_det]
    congr 1
    ext i j : 1
    simp

/-- *The Jacobi--Trudi identity in $`\Lambda_R`*, for a Young diagram {lean}`μ`: the Schur function
of {lean}`μ` is $`\det (h_{\mu_i - i + j})_{0 \le i, j < r}` for every {lean}`r` at least the number
of rows of {lean}`μ`. -/
theorem of_stableSchur_shapePartition_eq_det_hsymmInt (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) =
      (Matrix.of fun i j : Fin r =>
        hsymmInt R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  have hr' : (shapePartition μ).parts.card ≤ r := by
    rwa [← YoungDiagram.colLen_zero_ofPartition, ofPartition_shapePartition]
  simpa using of_stableSchur_eq_det_hsymmInt (R := R) (shapePartition μ) hr'

/-- *The dual Jacobi--Trudi identity* in the symmetric functions: the Schur function of a partition
{lean}`μ` is $`\det (e_{\mu^t_i - i + j})_{0 \le i, j < r}` for every {lean}`r` at least the largest
part of {lean}`μ`, where $`\mu^t_i` is the length of the $`i`-th column of the Young diagram of
{lean}`μ` and $`e_m = 0` for $`m < 0`. -/
theorem of_stableSchur_eq_det_esymmInt (μ : n.Partition) {r : ℕ}
    (hr : (YoungDiagram.ofPartition μ).rowLen 0 ≤ r) :
    DirectSum.of _ n (stableSchur R μ) =
      (Matrix.of fun i j : Fin r =>
        esymmInt R (((YoungDiagram.ofPartition μ).colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det :=
  ext_specialization fun d => by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur,
      Nat.Partition.schurPoly_eq_det_esymmInt μ hr, AlgHom.map_det]
    congr 1
    ext i j : 1
    simp

/-- *The dual Jacobi--Trudi identity in $`\Lambda_R`*, for a Young diagram {lean}`μ`: the Schur
function of {lean}`μ` is $`\det (e_{\mu^t_i - i + j})_{0 \le i, j < r}`, where $`\mu^t_i` is the
length of column $`i`, for every {lean}`r` at least the number of columns of {lean}`μ`. -/
theorem of_stableSchur_shapePartition_eq_det_esymmInt (μ : YoungDiagram) {r : ℕ}
    (hr : μ.rowLen 0 ≤ r) :
    DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) =
      (Matrix.of fun i j : Fin r =>
        esymmInt R ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  have hr' : (YoungDiagram.ofPartition (shapePartition μ)).rowLen 0 ≤ r := by
    rwa [ofPartition_shapePartition]
  simpa using of_stableSchur_eq_det_esymmInt (R := R) (shapePartition μ) hr'

/-- *The dual Jacobi--Trudi identity in $`\Lambda_R`, indexed by the parts of the conjugate
partition*: for a partition {lean}`μ` of {lean}`n` and every {lean}`r` at least the number of parts
of $`\mu^t`, $`s_{\mu} = \det (e_{\mu^t_i - i + j})_{0 \le i, j < r}`. -/
theorem of_stableSchur_eq_det_esymmInt_conjugate (μ : n.Partition) {r : ℕ}
    (hr : μ.conjugate.parts.card ≤ r) :
    DirectSum.of _ n (stableSchur R μ) =
      (Matrix.of fun i j : Fin r =>
        esymmInt R
          (((YoungDiagram.ofPartition μ.conjugate).rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  have hr' : (YoungDiagram.ofPartition μ).rowLen 0 ≤ r := by
    rwa [← YoungDiagram.colLen_transpose, ← YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_zero_ofPartition]
  rw [of_stableSchur_eq_det_esymmInt μ hr']
  congr 1
  ext i j : 1
  simp

/-- *The skew $`h`-determinant of the rows equals the skew $`e`-determinant of the columns* in
$`\Lambda_R`: for Young diagrams
{name (scope := "Mathlib.Analysis.InnerProductSpace.Defs")}`Inner.inner` and {lean}`outer` with at
most {lean}`m` rows and at most {lean}`n` columns,
$`\det(h_{\lambda_i - \mu_j - i + j})_{i, j < m} = \det(e_{\lambda^t_i - \mu^t_j - i + j})_{i, j < n}`,
where $`\lambda` is {lean}`outer`, $`\mu` is
{name (scope := "Mathlib.Analysis.InnerProductSpace.Defs")}`Inner.inner`, $`\lambda_i`, $`\mu_j` are
the row lengths and $`\lambda^t_i`, $`\mu^t_j` the column lengths. No containment
{lean}`inner ≤ outer` is assumed. For {lean}`inner ≤ outer` the left side is the skew Jacobi--Trudi
determinant of the skew shape $`\operatorname{outer} / \operatorname{inner}`. -/
theorem det_skew_hsymmInt_eq_det_skew_esymmInt (inner outer : YoungDiagram) {m n : ℕ}
    (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) :
    (Matrix.of fun i j : Fin m =>
      hsymmInt R ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ))).det =
      (Matrix.of fun i j : Fin n =>
        esymmInt R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))).det :=
  ext_specialization fun d => by
    rw [AlgHom.map_det, AlgHom.map_det]
    refine (congrArg Matrix.det ?_).trans
      ((inner.det_skew_hsymmInt_eq_det_skew_esymmInt outer him hin hom hon).trans
        (congrArg Matrix.det ?_)) <;>
    · ext i j : 1
      simp

/-- *$`\omega(s_{\mu}) = s_{\mu^t}`*: the involution $`\omega` sends the Schur function of a
partition to the Schur function of the conjugate partition. -/
@[simp]
theorem omega_of_stableSchur (μ : n.Partition) :
    omega R (DirectSum.of _ n (stableSchur R μ)) =
      DirectSum.of _ n (stableSchur R μ.conjugate) := by
  rw [of_stableSchur_eq_det_esymmInt_conjugate μ le_rfl,
    of_stableSchur_eq_det_hsymmInt μ.conjugate le_rfl,
    ← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
  congr 1
  ext i j : 1
  simp

/-- *$`\omega(s_{\lambda}) = s_{\lambda^t}` for a Young diagram*: the involution $`\omega` sends the
Schur function of a diagram $`\lambda`, in degree $`|\lambda|`, to the Schur function of the
transposed diagram. -/
theorem omega_of_stableSchur_shapePartition (μ : YoungDiagram) :
    omega R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      DirectSum.of _ μ.transpose.card (stableSchur R (shapePartition μ.transpose)) := by
  have h : μ.transpose.toPartition μ.card_transpose = (shapePartition μ).conjugate :=
    YoungDiagram.ofPartition_injective <| by
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_conjugate,
        ofPartition_shapePartition]
  rw [omega_of_stableSchur, ← of_stableSchur_toPartition _ μ.card_transpose, h]

variable (R) in
/-- *The Jacobi--Trudi expansion of $`s_{(n + 1, 1)}`*: for every {lean}`n`,
$`s_{(n + 1, 1)} = h_{n + 1} h_1 - h_{n + 2}` in $`\Lambda_R`. -/
theorem of_stableSchur_singletonSecondRow_eq_hsymm (n : ℕ) :
    DirectSum.of _ (n + 2) (stableSchur R (Nat.Partition.singletonSecondRow n)) =
      (DirectSum.of _ (n + 1) (stableHsymm R (n + 1)) : SymmetricFunction R) *
          DirectSum.of _ 1 (stableHsymm R 1) -
        DirectSum.of _ (n + 2) (stableHsymm R (n + 2)) := by
  have hr : (Nat.Partition.singletonSecondRow n).parts.card ≤ 2 := by
    simp [Nat.Partition.singletonSecondRow_parts]
  have hsort : (((n + 1) ::ₘ {1} : Multiset ℕ).sort (· ≥ ·)) = [n + 1, 1] := by
    simpa only [Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons] using
      Nat.Partition.sort_parts_singletonSecondRow n
  rw [of_stableSchur_eq_det_hsymmInt _ hr, Matrix.det_fin_two,
    ← hsymmInt_natCast (R := R) (n + 1), ← hsymmInt_natCast (R := R) (n + 2)]
  simp [hsort, add_assoc]

variable (R) in
/-- *The dual Jacobi--Trudi expansion of $`s_{(2, 1^n)}`* (the Schur function of
{lean}`(Nat.Partition.singletonSecondRow n).conjugate`): for every {lean}`n`,
$`s_{(2, 1^n)} = e_{n + 1} e_1 - e_{n + 2}` in $`\Lambda_R`. -/
theorem of_stableSchur_conjugate_singletonSecondRow_eq_esymm (n : ℕ) :
    DirectSum.of _ (n + 2) (stableSchur R (Nat.Partition.singletonSecondRow n).conjugate) =
      (DirectSum.of _ (n + 1) (stableEsymm R (n + 1)) : SymmetricFunction R) *
          DirectSum.of _ 1 (stableEsymm R 1) -
        DirectSum.of _ (n + 2) (stableEsymm R (n + 2)) := by
  simpa using congrArg (omega R) (of_stableSchur_singletonSecondRow_eq_hsymm R n)

end CommRing

end SymmetricFunction

/-! ### The degreewise involution {forward}`stableOmega` -/

section StableOmega

variable (R : Type*) [CommRing R]

/-- *The involution $`\omega` in degree {lean}`n`*: the {lean}`R`-linear equivalence on the
symmetric functions of degree {lean}`n` sending each Schur function $`s_{\mu}` to $`s_{\mu^t}`
({forward}`TauCeti.stableOmega_stableSchur`). This is the degree-{lean}`n` restriction of
{name}`TauCeti.SymmetricFunction.omega` ({forward}`TauCeti.SymmetricFunction.omega_of`,
{forward}`TauCeti.SymmetricFunction.omega_apply`). -/
noncomputable def stableOmega (n : ℕ) :
    stableSymmetricSubmodule R n ≃ₗ[R] stableSymmetricSubmodule R n :=
  (stableSchurBasis R n).equiv (stableSchurBasis R n)
    (Function.Involutive.toPerm _root_.Nat.Partition.conjugate
      _root_.Nat.Partition.conjugate_conjugate)

/-- *{name}`stableOmega` sends $`s_{\mu}` to $`s_{\mu^t}`.* -/
@[simp]
theorem stableOmega_stableSchur {n : ℕ} (μ : n.Partition) :
    stableOmega R n (stableSchur R μ) = stableSchur R μ.conjugate := by
  rw [← stableSchurBasis_apply, stableOmega, Module.Basis.equiv_apply, stableSchurBasis_apply]
  rfl

/-- $`\operatorname{stableOmega} \circ \operatorname{stableOmega} = \operatorname{id}`, as linear
equivalences. -/
@[simp]
theorem stableOmega_trans_stableOmega (n : ℕ) :
    (stableOmega R n).trans (stableOmega R n) = LinearEquiv.refl R (stableSymmetricSubmodule R n) :=
  LinearEquiv.toLinearMap_injective <| (stableSchurBasis R n).ext fun μ => by simp

/-- *{name}`stableOmega` is an involution.* -/
@[simp]
theorem stableOmega_stableOmega (n : ℕ) (f : stableSymmetricSubmodule R n) :
    stableOmega R n (stableOmega R n f) = f :=
  DFunLike.congr_fun (stableOmega_trans_stableOmega R n) f

/-- {name}`stableOmega` is its own inverse. -/
@[simp]
theorem stableOmega_symm (n : ℕ) : (stableOmega R n).symm = stableOmega R n :=
  LinearEquiv.ext fun f => (LinearEquiv.symm_apply_eq _).mpr (stableOmega_stableOmega R n f).symm

/-- *The Schur coordinates of {lean}`stableOmega R n f` are those of {lean}`f` at the conjugate
partition.* -/
@[simp]
theorem stableSchurBasis_repr_stableOmega {n : ℕ} (f : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stableSchurBasis R n).repr (stableOmega R n f) μ =
      (stableSchurBasis R n).repr f μ.conjugate :=
  calc
    (stableSchurBasis R n).repr (stableOmega R n f) μ
      = ((stableSchurBasis R n).map (stableOmega R n)).repr f μ := by simp
    _ = ((stableSchurBasis R n).repr f)
          ((Function.Involutive.toPerm _root_.Nat.Partition.conjugate
            _root_.Nat.Partition.conjugate_conjugate) μ) := by simp [stableOmega]
    _ = (stableSchurBasis R n).repr f μ.conjugate :=
      congrArg _ (congrFun (Function.Involutive.coe_toPerm _) μ)

namespace SymmetricFunction

/-- *$`\omega` preserves the grading, as linear maps*: on the degree-{lean}`n` component of
$`\Lambda_R`, $`\omega` acts as {lean}`TauCeti.stableOmega R n`. -/
theorem omega_comp_lof (n : ℕ) :
    (omega R).toLinearMap ∘ₗ DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n =
      DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n ∘ₗ
        (stableOmega R n).toLinearMap :=
  (stableSchurBasis R n).ext fun μ => by simp [DirectSum.lof_eq_of]

/-- *$`\omega` preserves the grading*: on a symmetric function {lean}`f` of degree {lean}`n`,
$`\omega` acts in degree {lean}`n` by {lean}`TauCeti.stableOmega R n`.

Not a {tactic}`simp` lemma: {name}`TauCeti.SymmetricFunction.omega_of_stableEsymm`,
{name}`TauCeti.SymmetricFunction.omega_of_stableHsymm`,
{name}`TauCeti.SymmetricFunction.omega_of_stablePsum`, and
{name}`TauCeti.SymmetricFunction.omega_of_stableSchur` rewrite {name}`omega` directly on the
standard families without passing through {name}`TauCeti.stableOmega`. -/
theorem omega_of {n : ℕ} (f : stableSymmetricSubmodule R n) :
    omega R (DirectSum.of _ n f) = DirectSum.of _ n (stableOmega R n f) :=
  DFunLike.congr_fun (omega_comp_lof R n) f

/-- *As a linear map on $`\Lambda_R`, $`\omega` is the direct sum of the degreewise maps
{forward}`TauCeti.stableOmega` applied to $`R` and $`n`.* -/
theorem lmap_stableOmega :
    DirectSum.lmap (fun n => (stableOmega R n).toLinearMap) = (omega R).toLinearMap :=
  DirectSum.linearMap_ext R fun _ => LinearMap.ext fun f => by
    simp [DirectSum.lof_eq_of, omega_of]

/-- *The homogeneous component of degree {lean}`n` of $`\omega(x)` is
{lean}`stableOmega R n (x n)`.* -/
@[simp]
theorem omega_apply (x : SymmetricFunction R) (n : ℕ) :
    omega R x n = stableOmega R n (x n) := by
  have h := DFunLike.congr_fun (lmap_stableOmega R) x
  simpa using congrArg (fun y : SymmetricFunction R => y n) h.symm

end SymmetricFunction

/-- {name}`stableOmega` fixes the unit in degree zero. -/
@[simp]
theorem stableOmega_stableSymmetricOne :
    stableOmega R 0 (stableSymmetricOne R) = stableSymmetricOne R := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) 0 ?_
  rw [← SymmetricFunction.omega_of, SymmetricFunction.of_stableSymmetricOne, map_one]

/-- *{name}`stableOmega` sends $`e_n` to $`h_n`.* -/
@[simp]
theorem stableOmega_stableEsymm (n : ℕ) :
    stableOmega R n (stableEsymm R n) = stableHsymm R n := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) n ?_
  rw [← SymmetricFunction.omega_of, SymmetricFunction.omega_of_stableEsymm]

/-- *{name}`stableOmega` sends $`h_n` to $`e_n`.* -/
@[simp]
theorem stableOmega_stableHsymm (n : ℕ) :
    stableOmega R n (stableHsymm R n) = stableEsymm R n := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) n ?_
  rw [← SymmetricFunction.omega_of, SymmetricFunction.omega_of_stableHsymm]

/-- *{name}`stableOmega` sends $`p_n` to $`(-1)^{n + 1} \cdot p_n`* for $`n \ne 0`. -/
@[simp]
theorem stableOmega_stablePsum {n : ℕ} (hn : n ≠ 0) :
    stableOmega R n (stablePsum R hn) = (-1 : R) ^ (n + 1) • stablePsum R hn := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) n ?_
  rw [← SymmetricFunction.omega_of, SymmetricFunction.omega_of_stablePsum R hn]
  simp [← DirectSum.lof_eq_of R, Algebra.smul_def]

/-- *{name}`stableOmega` sends $`p_{\mu}` to $`(-1)^{n - \mathcal{l}(\mu)} \cdot p_{\mu}`* for a
partition {lean}`μ` of {lean}`n`. -/
@[simp]
theorem stableOmega_stablePsumPart {n : ℕ} (μ : n.Partition) :
    stableOmega R n (stablePsumPart R μ) = (-1 : R) ^ (n - μ.parts.card) • stablePsumPart R μ := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) n ?_
  rw [← SymmetricFunction.omega_of, SymmetricFunction.omega_of_stablePsumPart]
  simp [← DirectSum.lof_eq_of R, Algebra.smul_def]

/-- *{name}`stableOmega` is multiplicative across degrees*: on a product of homogeneous symmetric
functions of degrees {lean}`n` and {lean}`m`, {lean}`stableOmega R (n + m)` multiplies their images
under {lean}`stableOmega R n` and {lean}`stableOmega R m`. -/
@[simp]
theorem stableOmega_stableSymmetricMul {n m : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) :
    stableOmega R (n + m) (stableSymmetricMul R n m f g) =
      stableSymmetricMul R n m (stableOmega R n f) (stableOmega R m g) := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) (n + m) ?_
  rw [← SymmetricFunction.omega_of, ← gMul_mul_stableSymmetricSubmodule, ← DirectSum.of_mul_of,
    map_mul, SymmetricFunction.omega_of, SymmetricFunction.omega_of, DirectSum.of_mul_of,
    gMul_mul_stableSymmetricSubmodule]

/-- *Changing coefficients commutes with {name}`stableOmega`.* -/
@[simp]
theorem stableSymmetricMap_stableOmega {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (g : stableSymmetricSubmodule R n) :
    stableSymmetricMap f n (stableOmega R n g) =
      stableOmega S n (stableSymmetricMap f n g) := by
  have h := congrArg (fun y : SymmetricFunction S => y n)
    (SymmetricFunction.map_omega f (DirectSum.of _ n g))
  simpa [SymmetricFunction.omega_of] using h

end StableOmega

end TauCeti
