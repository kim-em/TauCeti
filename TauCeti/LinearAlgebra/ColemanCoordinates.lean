/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Coleman coordinates and the logarithmic matrix

This file contains the linear algebra by which Lei, Loeffler and Zerbes split the Perrin-Riou
regulator of a crystalline representation into Coleman maps and a logarithmic matrix. All
coordinate vectors are rows, so a matrix acts on them from the right.

Let $`f` from $`H` to $`W` be $`R`-linear and $`e` an $`R`-basis of $`W`, indexed by a finite type
$`\kappa`. The _Coleman coordinates_ {forward}`TauCeti.colemanCoordinates` applied to $`e` and $`f`
of $`z : H` are the coordinates of $`f(z)` in the basis $`e`. In the application $`R` is the Iwasawa
algebra, $`H` is the module of $`\psi`-invariants of a Wach module, $`f` is $`1 - \varphi`, $`W` is
the $`\psi = 0` part of the Frobenius pullback of the Wach module and $`e` is the basis
$`(1 + \pi) \varphi(n_i)` coming from a basis $`n_i` of the Wach module.

Let $`R \to A` be an algebra, $`b` an $`A`-basis of an $`A`-module $`Y` and $`j` from $`W` to $`Y`
an $`R`-linear map. The _logarithmic matrix_ {forward}`TauCeti.logarithmicMatrix` applied to $`e`,
$`b` and $`j` has as its $`i`-th row the $`b`-coordinates of $`j(e(i))`. It encodes $`j` after
extending scalars to $`A`: the $`b`-coordinates of $`j(w)` are the $`e`-coordinates of $`w`, mapped
to $`A`, times the logarithmic matrix. In the application $`A` is the algebra of tempered
distributions on $`\Gamma`, $`Y` is the corresponding module built from the crystalline module with
a basis $`(1 + \pi) \otimes \nu_j`, and $`j` is the comparison inclusion. The logarithmic matrix
need not be invertible, and its entries need not lie in the image of $`R`.

## Main definitions

* {forward}`TauCeti.colemanCoordinates` applied to $`e` and $`f`: the $`R`-linear map $`z \mapsto`
  {name}`Module.Basis.equivFun` of $`e`, applied to $`f(z)`.
* {forward}`TauCeti.logarithmicMatrix` applied to $`e`, $`b` and $`j`: the matrix with entries
  {name}`Module.Basis.repr` of $`b` at $`j(e(i))`, evaluated at $`k`.

## Main results

* {forward}`TauCeti.repr_vecMul_logarithmicMatrix`: the expansion
  $`\operatorname{repr}_b(j(w)) = \operatorname{repr}_e(w) M` of the image of $`w` in the row
  coordinates, the coordinates of $`w` being mapped to $`A` first.
* {forward}`TauCeti.colemanCoordinates_vecMul_logarithmicMatrix`: the coordinate decomposition
  {name}`Module.Basis.repr` of $`b` at $`j(f(z))` equals $`\operatorname{Col}(z) M`.
* {forward}`TauCeti.logarithmicMatrix_comp` and
  {forward}`TauCeti.logarithmicMatrix_restrictScalars_comp`: the logarithmic matrix of a composite.
* {forward}`TauCeti.basis_toMatrix_transpose_map_mul_logarithmicMatrix_mul_basis_toMatrix_transpose`:
  constant changes of the two bases. If the new bases are $`e' = U e` and $`b' = B b`, the new
  matrix is $`U M B^{-1}`, with $`U` mapped to $`A`.
* {forward}`TauCeti.logarithmicMatrix_eq_transpose_linearMap_toMatrix_liftBaseChange`: for
  commutative $`A`, the logarithmic matrix is the transpose of the matrix of the $`A`-linear
  extension from $`A \otimes_R W` to $`Y` of $`j`.

## References

* A. Lei, D. Loeffler and S. L. Zerbes, _Coleman maps and the p-adic regulator_, Algebra & Number
  Theory 5 (2011), no. 8, 1095–1131, §3A, equation (1), Remark 3.1, Lemma 3.3 and Definition 3.4,
  and §5C, Remark 5.12.
-/

public section

open Matrix

namespace TauCeti

section ColemanCoordinates

variable {R H H' W κ : Type*} [Semiring R] [AddCommMonoid H] [Module R H]
  [AddCommMonoid H'] [Module R H'] [AddCommMonoid W] [Module R W] [Finite κ]

/-- The Coleman coordinates of an {lean}`R`-linear map {lean}`f : H →ₗ[R] W` in an {lean}`R`-basis
{lean}`e` of {lean}`W`: the {lean}`R`-linear map sending $`z` to the row of coordinates of $`f(z)`
in {lean}`e`. -/
noncomputable def colemanCoordinates (e : Module.Basis κ R W) (f : H →ₗ[R] W) : H →ₗ[R] κ → R :=
  e.equivFun.toLinearMap ∘ₗ f

@[simp]
theorem colemanCoordinates_apply (e : Module.Basis κ R W) (f : H →ₗ[R] W) (z : H) :
    colemanCoordinates e f z = e.repr (f z) :=
  (rfl)

/-- The map {lean}`f` is recovered from its Coleman coordinates. -/
theorem equivFun_symm_colemanCoordinates (e : Module.Basis κ R W) (f : H →ₗ[R] W) (z : H) :
    e.equivFun.symm (colemanCoordinates e f z) = f z :=
  e.equivFun.symm_apply_apply (f z)

/-- Coleman coordinates are compatible with precomposition. -/
theorem colemanCoordinates_comp (e : Module.Basis κ R W) (f : H →ₗ[R] W) (g : H' →ₗ[R] H) :
    colemanCoordinates e (f ∘ₗ g) = colemanCoordinates e f ∘ₗ g :=
  (rfl)

@[simp]
theorem colemanCoordinates_zero (e : Module.Basis κ R W) :
    colemanCoordinates e (0 : H →ₗ[R] W) = 0 :=
  LinearMap.comp_zero _

@[simp]
theorem colemanCoordinates_add (e : Module.Basis κ R W) (f g : H →ₗ[R] W) :
    colemanCoordinates e (f + g) = colemanCoordinates e f + colemanCoordinates e g :=
  LinearMap.comp_add _ _ _

/-- The Coleman coordinates of the identity are the coordinate map of the basis. -/
@[simp]
theorem colemanCoordinates_id (e : Module.Basis κ R W) :
    colemanCoordinates e LinearMap.id = e.equivFun.toLinearMap :=
  LinearMap.comp_id _

/-- The Coleman coordinates of the identity of $`\kappa \to R` in its standard basis are the
identity. -/
theorem colemanCoordinates_basisFun_id :
    colemanCoordinates (Pi.basisFun R κ) LinearMap.id = LinearMap.id := by
  simp

/-- The Coleman coordinates of {lean}`f` vanish exactly where {lean}`f` does. -/
@[simp]
theorem ker_colemanCoordinates (e : Module.Basis κ R W) (f : H →ₗ[R] W) :
    LinearMap.ker (colemanCoordinates e f) = LinearMap.ker f :=
  LinearMap.ker_comp_of_ker_eq_bot _ e.equivFun.ker

/-- A linear map is determined by its Coleman coordinates in a fixed basis. -/
theorem colemanCoordinates_injective (e : Module.Basis κ R W) :
    Function.Injective (colemanCoordinates e : (H →ₗ[R] W) → H →ₗ[R] κ → R) := fun f g h =>
  LinearMap.ext fun z => by
    rw [← equivFun_symm_colemanCoordinates e f, h, equivFun_symm_colemanCoordinates]

end ColemanCoordinates

section LogarithmicMatrix

variable {R A W Y κ κ' : Type*} [Semiring R] [Semiring A] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Y] [Module A Y] [Module R Y]

/-- The logarithmic matrix of an {lean}`R`-linear map {lean}`j : W →ₗ[R] Y` from an {lean}`R`-module
to an {lean}`A`-module, with respect to an {lean}`R`-basis {lean}`e` of {lean}`W` and an
{lean}`A`-basis {lean}`b` of {lean}`Y`. Its $`i`-th row is the row of {lean}`b`-coordinates of
$`j(e(i))`. When {lean}`A` is an {lean}`R`-algebra acting compatibly on {lean}`Y`, it acts on rows
of {lean}`e`-coordinates from the right ({forward}`TauCeti.repr_vecMul_logarithmicMatrix`). -/
noncomputable def logarithmicMatrix (e : Module.Basis κ R W) (b : Module.Basis κ' A Y)
    (j : W →ₗ[R] Y) : Matrix κ κ' A :=
  Matrix.of fun i k => b.repr (j (e i)) k

@[simp]
theorem logarithmicMatrix_apply (e : Module.Basis κ R W) (b : Module.Basis κ' A Y)
    (j : W →ₗ[R] Y) (i : κ) (k : κ') :
    logarithmicMatrix e b j i k = b.repr (j (e i)) k :=
  (rfl)

@[simp]
theorem logarithmicMatrix_zero (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) :
    logarithmicMatrix e b (0 : W →ₗ[R] Y) = 0 := by
  ext
  simp

@[simp]
theorem logarithmicMatrix_add (e : Module.Basis κ R W) (b : Module.Basis κ' A Y)
    (j j' : W →ₗ[R] Y) :
    logarithmicMatrix e b (j + j') = logarithmicMatrix e b j + logarithmicMatrix e b j' := by
  ext
  simp

/-- A linear map into {lean}`Y` is determined by its logarithmic matrix. -/
theorem logarithmicMatrix_injective (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) :
    Function.Injective (logarithmicMatrix e b) := fun _ _ h =>
  e.ext fun i => b.repr.injective <| Finsupp.ext fun k => by
    simpa only [logarithmicMatrix_apply] using congrFun (congrFun h i) k

/-- With respect to a basis of an {lean}`R`-module, the logarithmic matrix of the identity is the
identity matrix. -/
@[simp]
theorem logarithmicMatrix_id [DecidableEq κ] (e : Module.Basis κ R W) :
    logarithmicMatrix e e LinearMap.id = 1 := by
  ext i k
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

end LogarithmicMatrix

section Expansion

variable {R A V W Y ι κ κ' : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Y] [Module A Y] [Module R Y] [IsScalarTower R A Y]

/-- The expansion of {lean}`j` in its logarithmic matrix: the {lean}`b`-coordinates of {lean}`j w`
are the row of {lean}`e`-coordinates of {lean}`w`, mapped to {lean}`A`, times the logarithmic
matrix. -/
@[simp]
theorem repr_vecMul_logarithmicMatrix [Fintype κ] (e : Module.Basis κ R W)
    (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) (w : W) :
    (algebraMap R A ∘ e.repr w) ᵥ* logarithmicMatrix e b j = b.repr (j w) := by
  ext k
  conv_rhs => rw [← e.sum_repr w]
  simp only [vecMul, dotProduct, Function.comp_apply, logarithmicMatrix_apply, map_sum,
    sum_apply, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul A, map_smul, smul_apply, smul_eq_mul]

/-- The coordinate decomposition of Lei, Loeffler and Zerbes: the {lean}`b`-coordinates of
{lean}`j (f z)` are the Coleman coordinates of {lean}`z`, mapped to {lean}`A`, times the logarithmic
matrix of {lean}`j`. -/
theorem colemanCoordinates_vecMul_logarithmicMatrix {H : Type*} [AddCommMonoid H] [Module R H]
    [Fintype κ] (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (f : H →ₗ[R] W)
    (j : W →ₗ[R] Y) (z : H) :
    (algebraMap R A ∘ colemanCoordinates e f z) ᵥ* logarithmicMatrix e b j = b.repr (j (f z)) :=
  repr_vecMul_logarithmicMatrix e b j (f z)

/-- For a family $`v : \iota \to W`, the transposed matrix of {lean}`v` in the basis {lean}`e`,
mapped to {lean}`A`, times the logarithmic matrix of {lean}`j` has as its {lean}`i`-th row the
{lean}`b`-coordinates of {lean}`j (v i)`. -/
theorem basis_toMatrix_transpose_map_mul_logarithmicMatrix_apply [Fintype κ]
    (e : Module.Basis κ R W) (v : ι → W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) (i : ι)
    (k : κ') :
    ((e.toMatrix v)ᵀ.map (algebraMap R A) * logarithmicMatrix e b j) i k = b.repr (j (v i)) k := by
  have hrow : (e.toMatrix v)ᵀ.map (algebraMap R A) i = algebraMap R A ∘ e.repr (v i) := by
    ext
    simp [Module.Basis.toMatrix_apply]
  rw [mul_apply_eq_vecMul, hrow, repr_vecMul_logarithmicMatrix]

/-- The logarithmic matrix of $`j \circ g` is the transposed matrix of {lean}`g`, mapped to
{lean}`A`, times the logarithmic matrix of {lean}`j`. -/
theorem logarithmicMatrix_comp [Fintype ι] [Fintype κ] [DecidableEq ι] (d : Module.Basis ι R V)
    (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) (g : V →ₗ[R] W) :
    logarithmicMatrix d b (j ∘ₗ g) =
      (LinearMap.toMatrix d e g)ᵀ.map (algebraMap R A) * logarithmicMatrix e b j := by
  ext i k
  rw [LinearMap.toMatrix_eq_basisToMatrix, basis_toMatrix_transpose_map_mul_logarithmicMatrix_apply,
    logarithmicMatrix_apply, LinearMap.comp_apply, Function.comp_apply]

/-- Changing the basis of the source: if {lean}`e'` is another basis of {lean}`W` with
$`e'(i) = \sum_l U(i, l) \cdot e(l)`, then the logarithmic matrix in {lean}`e'` is $`U`, mapped to
{lean}`A`, times the logarithmic matrix in {lean}`e`. Here $`U` is the transpose of
{lean}`e.toMatrix e'`. -/
theorem basis_toMatrix_transpose_map_mul_logarithmicMatrix [Fintype κ] (e : Module.Basis κ R W)
    (e' : Module.Basis ι R W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) :
    (e.toMatrix e')ᵀ.map (algebraMap R A) * logarithmicMatrix e b j = logarithmicMatrix e' b j := by
  ext i k
  rw [basis_toMatrix_transpose_map_mul_logarithmicMatrix_apply, logarithmicMatrix_apply]

end Expansion

section TargetBasisChange

variable {R A W Y κ κ' ι' : Type*} [Semiring R] [CommSemiring A] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Y] [Module A Y] [Module R Y]

/-- For commutative {lean}`A`, the logarithmic matrix is the transpose of the matrix expressing the
family $`j \circ e` in the basis {lean}`b`. -/
theorem logarithmicMatrix_eq_transpose_basis_toMatrix (e : Module.Basis κ R W)
    (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) :
    logarithmicMatrix e b j = (b.toMatrix (j ∘ e))ᵀ := by
  ext i k
  rw [logarithmicMatrix_apply, transpose_apply, Module.Basis.toMatrix_apply, Function.comp_apply]

/-- Changing the basis of the target: if {lean}`b'` is another basis of {lean}`Y`, the logarithmic
matrix in {lean}`b` is the logarithmic matrix in {lean}`b'` times the transpose of
{lean}`b.toMatrix b'`, the matrix expressing {lean}`b'` in {lean}`b`. -/
theorem logarithmicMatrix_mul_basis_toMatrix_transpose [Fintype ι'] (e : Module.Basis κ R W)
    (b : Module.Basis κ' A Y) (b' : Module.Basis ι' A Y) (j : W →ₗ[R] Y) :
    logarithmicMatrix e b' j * (b.toMatrix b')ᵀ = logarithmicMatrix e b j := by
  rw [logarithmicMatrix_eq_transpose_basis_toMatrix, logarithmicMatrix_eq_transpose_basis_toMatrix,
    ← transpose_mul, b.toMatrix_mul_toMatrix]

end TargetBasisChange

section Commutative

variable {R A W Y Z ι κ κ' ι' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid W] [Module R W] [AddCommMonoid Y] [Module A Y] [Module R Y]
  [IsScalarTower R A Y] [AddCommMonoid Z] [Module A Z] [Module R Z] [IsScalarTower R A Z]

/-- The logarithmic matrix of $`h \circ j`, for an {lean}`A`-linear map {lean}`h`, is the
logarithmic matrix of {lean}`j` times the transposed matrix of {lean}`h`. -/
theorem logarithmicMatrix_restrictScalars_comp [Fintype κ'] [DecidableEq κ'] [Finite ι']
    (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (c : Module.Basis ι' A Z) (j : W →ₗ[R] Y)
    (h : Y →ₗ[A] Z) :
    logarithmicMatrix e c (h.restrictScalars R ∘ₗ j) =
      logarithmicMatrix e b j * (LinearMap.toMatrix b c h)ᵀ := by
  ext i k
  have hrow : logarithmicMatrix e b j i = ⇑(b.repr (j (e i))) :=
    funext (logarithmicMatrix_apply e b j i)
  rw [mul_apply_eq_vecMul, vecMul_transpose, hrow, LinearMap.toMatrix_mulVec_repr,
    logarithmicMatrix_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]

/-- Constant change of both bases. Let {lean}`e'` and {lean}`b'` be new bases of {lean}`W` and
{lean}`Y`, with $`e' = U e` and $`b' = B b` for the transposes $`U` of {lean}`e.toMatrix e'` and
$`B` of {lean}`b.toMatrix b'`. Then the new logarithmic matrix is $`U M B^{-1}`, with $`U` mapped to
{lean}`A`; here $`B^{-1}` is the transpose of {lean}`b'.toMatrix b`. -/
theorem basis_toMatrix_transpose_map_mul_logarithmicMatrix_mul_basis_toMatrix_transpose
    [Fintype κ] [Fintype κ'] (e : Module.Basis κ R W) (e' : Module.Basis ι R W)
    (b : Module.Basis κ' A Y) (b' : Module.Basis ι' A Y) (j : W →ₗ[R] Y) :
    (e.toMatrix e')ᵀ.map (algebraMap R A) * logarithmicMatrix e b j * (b'.toMatrix b)ᵀ =
      logarithmicMatrix e' b' j := by
  rw [basis_toMatrix_transpose_map_mul_logarithmicMatrix,
    logarithmicMatrix_mul_basis_toMatrix_transpose]

/-- For commutative {lean}`A`, the logarithmic matrix of {lean}`j` is the transpose of the matrix,
in the {lean}`A`-bases $`1 \otimes e` and {lean}`b`, of the {lean}`A`-linear extension
from $`A \otimes_R W` to $`Y` of {lean}`j`. -/
theorem logarithmicMatrix_eq_transpose_linearMap_toMatrix_liftBaseChange [Fintype κ]
    [DecidableEq κ] [Finite κ'] (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) :
    logarithmicMatrix e b j =
      (LinearMap.toMatrix (Algebra.TensorProduct.basis A e) b (j.liftBaseChange A))ᵀ := by
  ext i k
  simp [LinearMap.toMatrix_apply]

end Commutative

end TauCeti
