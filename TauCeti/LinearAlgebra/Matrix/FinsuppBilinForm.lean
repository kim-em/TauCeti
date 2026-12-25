/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The bilinear form of a matrix on finitely supported vectors

Mathlib's {name}`Matrix.toBilin'` reads a square matrix over a finite index type as a bilinear form
on $`n \to R`. For an arbitrary index set $`I`, a matrix {forward_lean}`(A : Matrix I I R)` over a
commutative semiring still defines the bilinear form $`\sum_{i,j} x_i A(i, j) y_j` on the free
module $`I \to_0 R`, whose Gram matrix in the standard basis is $`A`. This is the form used, for
example, to pair the simple roots of a Coxeter system with infinite rank.

Evaluating {name}`LinearMap.BilinForm.toMatrixAux` on the standard basis $`i \mapsto`
{name}`Finsupp.single` $`i\,1` recovers $`A` without finiteness or decidability hypotheses on $`I`,
upgrading {forward}`Matrix.finsuppBilinForm` to an $`R`-linear isomorphism
{forward}`Matrix.finsuppBilinFormLinearEquiv` between {forward_lean}`Matrix I I R` and
{name}`LinearMap.BilinForm` over $`R` on $`I \to_0 R`. Over a commutative ring, the pre-reflections
{name}`Module.preReflection` applied to {name}`Finsupp.single` at $`i` with value $`1` and to
{name}`Finsupp.linearCombination` over $`R` of the row $`A(i)` commute with scalar maps along ring
homomorphisms and preserve {forward}`Matrix.finsuppBilinForm` of $`A` whenever $`A` is symmetric and
$`A(i, i) = 2`.

## Main definitions

* {forward}`Matrix.finsuppBilinForm`: the bilinear form $`\sum_{i,j} x_i A(i, j) y_j` on
  $`I \to_0 R`.
* {forward}`Matrix.finsuppBilinFormLinearEquiv`: the $`R`-linear equivalence from {name}`Matrix`
  $`I\,I\,R` to {name}`LinearMap.BilinForm` over $`R` on $`I \to_0 R` with inverse
  {name}`LinearMap.BilinForm.toMatrixAux` applied to the basis vectors {name}`Finsupp.single`
  $`i\,1`.

## Main results

* {forward}`Matrix.finsuppBilinForm_apply`: the form is $`\sum_{i,j} x_i A(i, j) y_j`, as a double
  {name}`Finsupp.sum`.
* {forward}`Matrix.finsuppBilinForm_single_single`: the Gram matrix of
  {forward}`Matrix.finsuppBilinForm` of $`A` is $`A`.
* {forward}`Matrix.finsuppBilinForm_transpose` and {forward}`Matrix.isSymm_finsuppBilinForm_iff`:
  transposing $`A` flips {forward}`Matrix.finsuppBilinForm` of $`A`, so
  {forward}`Matrix.finsuppBilinForm` of $`A` is symmetric if and only if $`A` is.
* {forward}`Matrix.map_finsuppBilinForm` and
  {forward}`Matrix.mapRange_preReflection_single_linearCombination`: compatibility of
  {forward}`Matrix.finsuppBilinForm` and its standard-basis pre-reflections with ring homomorphisms.
* {forward}`Matrix.finsuppBilinForm_apply_eq_dotProduct`,
  {forward}`Matrix.finsuppBilinForm_apply_eq_toBilin'`, and
  {forward}`Matrix.finsuppBilinForm_repr_eq_toBilin`: agreement with {name}`dotProduct`,
  {name}`Matrix.toBilin'`, and {name}`Matrix.toBilin` when $`I` is finite.
* {forward}`Matrix.finsuppBilinForm_preReflection_single_linearCombination`: when $`A` is symmetric
  and $`A(i, i) = 2`, the $`i`-th pre-reflection preserves {forward}`Matrix.finsuppBilinForm` of
  $`A`.
-/

public section

namespace Matrix

section CommSemiring

variable {I R S : Type*} [CommSemiring R] [CommSemiring S] (A B : Matrix I I R)

/-- *The bilinear form of a matrix* on the free module {lean}`I →₀ R`, the form
$`\sum_{i,j} x_i A(i, j) y_j` whose Gram matrix in the standard basis is {lean}`A`. -/
noncomputable def finsuppBilinForm : LinearMap.BilinForm R (I →₀ R) :=
  Finsupp.linearCombination R fun i ↦ Finsupp.linearCombination R (A i)

/-- {lean}`Matrix.finsuppBilinForm A` pairs $`e_i` with $`y` by the functional
$`y \mapsto \sum_j A(i, j)\, y_j`. -/
theorem finsuppBilinForm_def :
    A.finsuppBilinForm = Finsupp.linearCombination R fun i ↦ Finsupp.linearCombination R (A i) :=
  (rfl)

/-- *Evaluation of the bilinear form of a matrix*:
$`\operatorname{finsuppBilinForm}(A)(x, y) = \sum_{i,j} x_i A(i, j) y_j`, for an arbitrary index
set. -/
theorem finsuppBilinForm_apply (x y : I →₀ R) :
    A.finsuppBilinForm x y = x.sum fun i a ↦ y.sum fun j b ↦ a * A i j * b := by
  simp [finsuppBilinForm, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply,
    Finsupp.mul_sum, mul_comm, mul_left_comm]

/-- Pairing with a basis vector $`a \cdot e_i` on the left is the functional
$`y \mapsto a \cdot \sum_j A(i, j)\, y_j`.
-/
@[simp]
theorem finsuppBilinForm_single_left (i : I) (a : R) :
    A.finsuppBilinForm (Finsupp.single i a) = a • Finsupp.linearCombination R (A i) :=
  Finsupp.linearCombination_single R a i

/-- The Gram matrix of {name}`Matrix.finsuppBilinForm` is the matrix itself. -/
theorem finsuppBilinForm_single_single (i j : I) (a b : R) :
    A.finsuppBilinForm (Finsupp.single i a) (Finsupp.single j b) = a * b * A i j := by
  simp only [finsuppBilinForm_single_left, LinearMap.smul_apply, Finsupp.linearCombination_single,
    smul_eq_mul]
  ring

/-- The zero matrix defines the zero bilinear form on {lean}`I →₀ R`. -/
@[simp]
theorem finsuppBilinForm_zero : (0 : Matrix I I R).finsuppBilinForm = 0 :=
  Finsupp.lhom_ext fun _ _ ↦ Finsupp.lhom_ext fun _ _ ↦ by simp

/-- {name}`Matrix.finsuppBilinForm` preserves matrix addition. -/
@[simp]
theorem finsuppBilinForm_add : (A + B).finsuppBilinForm = A.finsuppBilinForm + B.finsuppBilinForm :=
  Finsupp.lhom_ext fun _ _ ↦ Finsupp.lhom_ext fun _ _ ↦ by simp [mul_add]

/-- {name}`Matrix.finsuppBilinForm` commutes with scalar multiplication. -/
@[simp]
theorem finsuppBilinForm_smul (c : R) : (c • A).finsuppBilinForm = c • A.finsuppBilinForm :=
  Finsupp.lhom_ext fun _ _ ↦ Finsupp.lhom_ext fun _ _ ↦ by simp [mul_left_comm]

/-- Evaluating {name}`LinearMap.BilinForm.toMatrixAux` on the standard basis vectors
{forward_lean}`Finsupp.single i 1` recovers {lean}`A` from {lean}`A.finsuppBilinForm`. -/
@[simp]
theorem toMatrixAux_single_finsuppBilinForm :
    LinearMap.BilinForm.toMatrixAux (fun i : I ↦ Finsupp.single i (1 : R)) A.finsuppBilinForm =
      A := by
  ext i j
  simp

/-- Every bilinear form on {lean}`I →₀ R` is {name}`Matrix.finsuppBilinForm` of its Gram matrix on
the standard basis $`i \mapsto` {name}`Finsupp.single` $`i\,1`. -/
@[simp]
theorem finsuppBilinForm_toMatrixAux_single (Φ : LinearMap.BilinForm R (I →₀ R)) :
    (Φ.toMatrixAux (fun i : I ↦ Finsupp.single i (1 : R))).finsuppBilinForm = Φ := by
  ext i j
  simp

/-- {name}`Matrix.finsuppBilinForm` is injective on {lean}`Matrix I I R`. -/
theorem finsuppBilinForm_injective :
    Function.Injective (Matrix.finsuppBilinForm (I := I) (R := R)) :=
  Function.LeftInverse.injective toMatrixAux_single_finsuppBilinForm

/-- Two matrices define the same bilinear form on {lean}`I →₀ R` if and only if they are equal. -/
@[simp]
theorem finsuppBilinForm_inj {A B : Matrix I I R} :
    A.finsuppBilinForm = B.finsuppBilinForm ↔ A = B :=
  finsuppBilinForm_injective.eq_iff

/-- {lean}`Matrix.finsuppBilinForm A` vanishes if and only if $`A = 0`. -/
@[simp]
theorem finsuppBilinForm_eq_zero {A : Matrix I I R} :
    A.finsuppBilinForm = 0 ↔ A = 0 := by
  rw [← finsuppBilinForm_zero, finsuppBilinForm_inj]

/-- *The {lean}`R`-linear isomorphism between $`I \times I` matrices and bilinear forms on
{lean}`I →₀ R`*, valid without finiteness or decidable equality on {lean}`I`. -/
noncomputable def finsuppBilinFormLinearEquiv :
    Matrix I I R ≃ₗ[R] LinearMap.BilinForm R (I →₀ R) where
  toFun := finsuppBilinForm
  map_add' := finsuppBilinForm_add
  map_smul' c A := finsuppBilinForm_smul A c
  invFun := LinearMap.BilinForm.toMatrixAux (fun i : I ↦ Finsupp.single i (1 : R))
  left_inv := toMatrixAux_single_finsuppBilinForm
  right_inv := finsuppBilinForm_toMatrixAux_single

/-- Forward application of {name}`Matrix.finsuppBilinFormLinearEquiv` is
{name}`Matrix.finsuppBilinForm`. -/
@[simp]
theorem finsuppBilinFormLinearEquiv_apply :
    finsuppBilinFormLinearEquiv A = A.finsuppBilinForm :=
  (rfl)

/-- Inverse application of {name}`Matrix.finsuppBilinFormLinearEquiv` evaluates
{name (full := LinearMap.BilinForm.toMatrixAux)}`toMatrixAux` on the standard basis vectors
{forward_lean}`Finsupp.single i 1`. -/
@[simp]
theorem finsuppBilinFormLinearEquiv_symm_apply (Φ : LinearMap.BilinForm R (I →₀ R)) :
    finsuppBilinFormLinearEquiv.symm Φ = Φ.toMatrixAux (fun i : I ↦ Finsupp.single i (1 : R)) :=
  (rfl)

/-- Transposing {lean}`A` flips the arguments of {lean}`A.finsuppBilinForm`. -/
@[simp]
theorem finsuppBilinForm_transpose : (Aᵀ).finsuppBilinForm = A.finsuppBilinForm.flip :=
  Finsupp.lhom_ext fun _ _ ↦ Finsupp.lhom_ext fun _ _ ↦ by simp [mul_left_comm]

/-- Pairing with a basis vector $`b \cdot e_j` on the right evaluates the {lean}`j`-th column
functional $`x \mapsto b \cdot \sum_i x_i A(i, j)`. -/
theorem finsuppBilinForm_single_right (x : I →₀ R) (j : I) (b : R) :
    A.finsuppBilinForm x (Finsupp.single j b) = b * Finsupp.linearCombination R (Aᵀ j) x := by
  calc A.finsuppBilinForm x (Finsupp.single j b)
      _ = A.finsuppBilinForm.flip (Finsupp.single j b) x := (LinearMap.flip_apply _ _ _).symm
      _ = (Aᵀ).finsuppBilinForm (Finsupp.single j b) x := by rw [finsuppBilinForm_transpose]
      _ = b * Finsupp.linearCombination R (Aᵀ j) x := by
        rw [finsuppBilinForm_single_left, LinearMap.smul_apply, smul_eq_mul]

/-- *{lean}`A.finsuppBilinForm` is symmetric if and only if {lean}`A` is symmetric.* -/
@[simp]
theorem isSymm_finsuppBilinForm_iff {A : Matrix I I R} :
    A.finsuppBilinForm.IsSymm ↔ A.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff_flip, Matrix.IsSymm, ← finsuppBilinForm_inj,
    finsuppBilinForm_transpose]

/-- A symmetric matrix defines a symmetric bilinear form on {lean}`I →₀ R`. -/
theorem IsSymm.finsuppBilinForm {A : Matrix I I R} (hA : A.IsSymm) :
    A.finsuppBilinForm.IsSymm :=
  isSymm_finsuppBilinForm_iff.mpr hA

/-- *Compatibility of {name}`Matrix.finsuppBilinForm` with ring homomorphisms*: mapping entries by
{lean}`f` agrees with applying {lean}`f` after pairing and pushing vectors forward by
{name}`Finsupp.mapRange`. -/
theorem map_finsuppBilinForm (f : R →+* S) (x y : I →₀ R) :
    f (A.finsuppBilinForm x y) =
      (A.map f).finsuppBilinForm (x.mapRange f f.map_zero) (y.mapRange f f.map_zero) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, Finsupp.mapRange_add f.map_add]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂, Finsupp.mapRange_add f.map_add]
    | single j b =>
      simp [Finsupp.mapRange_single]

/-- For a finite index set, {name}`Matrix.finsuppBilinForm` is the usual form {lean}`x ⬝ᵥ (A *ᵥ y)`
of the matrix {lean}`A`. -/
theorem finsuppBilinForm_apply_eq_dotProduct [Fintype I] (x y : I →₀ R) :
    A.finsuppBilinForm x y = ⇑x ⬝ᵥ (A *ᵥ ⇑y) := by
  simp [finsuppBilinForm, Finsupp.linearCombination_apply, Finsupp.sum_fintype, dotProduct,
    mulVec, Finset.mul_sum, mul_comm]

/-- For a finite index set, {name}`Matrix.finsuppBilinForm` expands as the double
{name}`Finset.univ` sum {lean}`∑ i, ∑ j, x i * A i j * y j`, without requiring decidable equality on
{lean}`I`. -/
theorem finsuppBilinForm_apply_eq_sum [Fintype I] (x y : I →₀ R) :
    A.finsuppBilinForm x y = ∑ i, ∑ j, x i * A i j * y j := by
  rw [finsuppBilinForm_apply_eq_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- For a finite index set with decidable equality, {name}`Matrix.finsuppBilinForm` agrees with
{name}`Matrix.toBilin'`. -/
theorem finsuppBilinForm_apply_eq_toBilin' [Fintype I] [DecidableEq I] (x y : I →₀ R) :
    A.finsuppBilinForm x y = Matrix.toBilin' A x y :=
  (A.finsuppBilinForm_apply_eq_sum x y).trans (Matrix.toBilin'_apply A x y).symm

/-- For a finite basis {lean}`b : Module.Basis I R M`, {name}`Matrix.finsuppBilinForm` in the
coordinates of {lean}`b` agrees with {lean}`Matrix.toBilin b A`. -/
theorem finsuppBilinForm_repr_eq_toBilin {M : Type*} [AddCommMonoid M] [Module R M]
    [Fintype I] [DecidableEq I] (b : Module.Basis I R M) (x y : M) :
    A.finsuppBilinForm (b.repr x) (b.repr y) = Matrix.toBilin b A x y := by
  rw [finsuppBilinForm_apply_eq_toBilin', Matrix.toBilin'_apply, Matrix.toBilin_apply]

end CommSemiring

section CommRing

variable {I R S : Type*} [CommRing R] [CommRing S]

/-- {name}`Matrix.finsuppBilinForm` commutes with matrix negation. -/
@[simp]
theorem finsuppBilinForm_neg (A : Matrix I I R) :
    (-A).finsuppBilinForm = -A.finsuppBilinForm :=
  map_neg finsuppBilinFormLinearEquiv A

/-- {name}`Matrix.finsuppBilinForm` preserves matrix subtraction. -/
@[simp]
theorem finsuppBilinForm_sub (A B : Matrix I I R) :
    (A - B).finsuppBilinForm = A.finsuppBilinForm - B.finsuppBilinForm :=
  map_sub finsuppBilinFormLinearEquiv A B

/-- *Ring homomorphisms intertwine the standard-basis pre-reflections of a matrix with entrywise
matrix maps.* -/
theorem mapRange_preReflection_single_linearCombination (A : Matrix I I R) (f : R →+* S) (i : I)
    (x : I →₀ R) :
    (Module.preReflection (Finsupp.single i 1) (Finsupp.linearCombination R (A i)) x).mapRange
        f f.map_zero =
      Module.preReflection (Finsupp.single i 1) (Finsupp.linearCombination S (A.map f i))
        (x.mapRange f f.map_zero) := by
  have hpair := A.map_finsuppBilinForm f (Finsupp.single i 1) x
  rw [Finsupp.mapRange_single, map_one, finsuppBilinForm_single_left,
    finsuppBilinForm_single_left, one_smul, one_smul] at hpair
  rw [Module.preReflection_apply, Module.preReflection_apply, Finsupp.mapRange_sub f.map_sub,
    Finsupp.smul_single_one, Finsupp.smul_single_one, Finsupp.mapRange_single, hpair]

/-- *When {lean}`A` is symmetric and {lean}`A i i = 2`, the {lean}`i`-th pre-reflection preserves
{lean}`A.finsuppBilinForm`.* -/
theorem finsuppBilinForm_preReflection_single_linearCombination {A : Matrix I I R} {i : I}
    (hA : A.IsSymm) (hii : A i i = 2) (x y : I →₀ R) :
    A.finsuppBilinForm
        (Module.preReflection (Finsupp.single i 1) (Finsupp.linearCombination R (A i)) x)
        (Module.preReflection (Finsupp.single i 1) (Finsupp.linearCombination R (A i)) y) =
      A.finsuppBilinForm x y := by
  have hrow (z : I →₀ R) :
      Finsupp.linearCombination R (A i) z = A.finsuppBilinForm (Finsupp.single i 1) z := by
    rw [finsuppBilinForm_single_left, one_smul]
  rw [Module.preReflection_apply, Module.preReflection_apply, hrow x, hrow y]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    finsuppBilinForm_single_single, one_mul, hii, (hA.finsuppBilinForm).eq (Finsupp.single i 1) x]
  ring

end CommRing

end Matrix

/-- Pulling a bilinear form back along restriction to the left summand gives a block
matrix with the original form in the upper left and zero elsewhere. -/
theorem LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl {I J R : Type*}
    [CommSemiring R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Λ : LinearMap.BilinForm R (I →₀ R)) :
    let p : (I ⊕ J →₀ R) →ₗ[R] I →₀ R :=
      Finsupp.lcomapDomain Sum.inl Sum.inl_injective
    (Λ.comp p p).toMatrix Finsupp.basisSingleOne =
      Matrix.fromBlocks (Λ.toMatrix Finsupp.basisSingleOne) 0 0 0 := by
  ext (i | j) (i' | j') <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Finsupp.coe_basisSingleOne,
      LinearMap.BilinForm.comp_apply, Finsupp.lcomapDomain_apply,
      Finsupp.comapDomain_single, Finsupp.comapDomain_single_of_notMem_range]
