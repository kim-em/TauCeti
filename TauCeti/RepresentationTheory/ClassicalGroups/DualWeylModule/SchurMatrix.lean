/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur matrices

Let $`R` be a commutative ring, $`\mu` a Young diagram and $`z` an $`N' \times N` matrix over $`R`.
Replacing the $`N' \times n` matrix of variables by the $`N' \times n` matrix $`z \cdot y`, $`y` the
$`N \times n` matrix of variables ({name}`Matrix.mvPolynomialMulLeft`), acts on the rows and
commutes with the column operations, so it maps the dual Weyl module $`\nabla_R(d)` in $`N'` rows
into the one in $`N` rows ({name}`TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`).
Expanding the image of a standard bideterminant in the standard basis gives the *Schur matrix*
{forward}`TauCeti.DualWeylModule.schurMatrix` μ z, with rows indexed by the semistandard tableaux of
shape $`\mu` in $`N'` letters and columns by those in $`N` letters:

$`b_T(z \cdot y) = \sum_U \operatorname{schurMatrix}(\mu, z)_{T U} \, b_U(y)`,

$`b_T` the bideterminant of the tableau $`T`
({forward}`TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant`). The coefficients are unique,
since the standard bideterminants are linearly independent over every ring, and they do not depend
on the number {forward_lean}`n ≥ (μ : YoungDiagram).colLen 0` of columns of the matrix of variables.
Uniqueness gives everything else: base change, $`S(g \cdot z) = S(g) \cdot S(z)` by substituting
twice, and the action of diagonal matrices, under which the standard bideterminants are weight
vectors ({name}`TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant`).

For $`N' = N` the Schur matrices form a representation of $`\operatorname{GL}_N(R)` on
$`R^{\operatorname{BoundedSSYT}(N, \mu)}`. Read a vector $`v` as the linear functional $`\lambda` on
$`\nabla_R(\mu)` with $`\lambda(b_U) = v(U)`. Then $`S(g) \cdot v` is the functional
$`f \mapsto \lambda(f(g \cdot y))`: $`S(g)` acts on the linear functionals by precomposition with
the substitution $`f \mapsto f(g \cdot y)`, a right action on $`\nabla_R(\mu)`, so that
$`g \mapsto S(g)` is a left action on the functionals. For instance $`S(g)` moves the evaluation at
a matrix $`y`, whose vector $`ev_y` holds the values of the standard bideterminants at $`y`, to the
evaluation at $`g \cdot y`: $`S(g) \cdot ev_y = ev_{g \cdot y}`. The character of the representation
is the Schur polynomial.

A shape may have columns of the full height $`N`, and its tableaux in $`N` letters hold
$`0, \ldots, N - 1` in these columns. Let $`\nu` be a shape $`\mu` with $`d` columns of height $`N`
prepended, both with at most $`N` rows. Deleting these columns
({name}`TauCeti.BoundedSSYT.fullColumnsEquiv`, written $`e`) turns the bideterminant of a tableau of
shape $`\nu` into $`\Delta(y)^d` times that of a tableau of shape $`\mu`, $`\Delta(y)` the minor of
$`y` on all rows and the first $`N` columns
({name}`TauCeti.DualWeylModule.bideterminant_ssytFilling_eq_pow_mul`). So the matrix $`S(z)`,
the Schur matrix ({name}`TauCeti.DualWeylModule.schurMatrix`) of $`\nu` at $`z` with its columns
reindexed along $`e^{-1}` ({name}`Matrix.submatrix`), is the unique matrix of the expansion
$`b_T(z \cdot y) = \Delta(y)^d \sum_U S(z)_{T U} \, b_U(y)` over the tableaux $`U` of the shape
$`\mu` left after deleting the first $`d` full columns
({forward}`TauCeti.DualWeylModule.submatrix_schurMatrix_eq_iff`); $`\mu` has no full column only
when $`d` is the number of full columns of $`\nu`. Evaluated at a matrix $`y` with leading
$`N \times N` block $`y_0`, this reads $`\det(y_0)^d \, (S(z) \cdot ev_y) = ev_{z \cdot y}`, the two
evaluation vectors being those of $`\mu` and $`\nu`. For square $`g` the Schur matrix of $`\nu` is
$`\det g^d` times that of $`\mu`
({forward}`TauCeti.DualWeylModule.schurMatrix_eq_det_pow_smul_submatrix`), so that
$`S(z \cdot g) = \det g^d \cdot (S(z) \cdot \operatorname{schurMatrix}(\mu, g))`
({forward}`TauCeti.DualWeylModule.submatrix_schurMatrix_mul_eq_det_pow_smul`). A shape with a column
taller than $`N` has no tableau in $`N` letters, and then $`b_T(z \cdot y) = 0`.

## Main definitions

* {forward}`TauCeti.DualWeylModule.schurMatrix` μ z: the Schur matrix of $`z`.
* {forward}`TauCeti.DualWeylModule.schurMatrixHom` μ and {forward}`TauCeti.DualWeylModule.schurRep`
  μ e: the Schur matrices of square matrices as a monoid homomorphism, and the representation
  $`g \mapsto \det(g)^e \cdot \operatorname{schurMatrix}(\mu, g)` of $`\operatorname{GL}_N(R)`.

## Main results

* {forward}`TauCeti.DualWeylModule.schurMatrix_apply`: the entries are the coordinates in the
  standard basis.
* {forward}`TauCeti.DualWeylModule.schurMatrix_eq_iff`: the Schur matrix is the unique matrix of
  coefficients of the expansion.
* {forward}`TauCeti.DualWeylModule.schurMatrix_map` and
  {forward}`TauCeti.DualWeylModule.map_schurMatrix_mvPolynomialX`: base change for
  {forward (full := TauCeti.DualWeylModule.schurMatrix)}`schurMatrix`; its entries are polynomials
  with integer coefficients in the entries of $`z`, the same over every ring.
* {forward}`TauCeti.DualWeylModule.schurRep_map`: base change for the determinant-twisted
  representation {forward (full := TauCeti.DualWeylModule.schurRep)}`schurRep`.
* {forward}`TauCeti.DualWeylModule.conjTranspose_schurMatrix`:
  $`S(z)^{\mathsf{H}} = S(\overline{z})^{\mathsf{T}}`, $`\overline{z}` the entrywise {name}`star` of
  $`z` over a commutative star ring.
* {forward}`TauCeti.DualWeylModule.continuous_schurMatrix` and
  {forward}`TauCeti.DualWeylModule.continuous_coe_schurRep_comp`: continuity of
  {forward (full := TauCeti.DualWeylModule.schurMatrix)}`schurMatrix` over a topological ring and of
  {forward (full := TauCeti.DualWeylModule.schurRep)}`schurRep` along continuous families in
  $`\operatorname{GL}_N(K)` over a topological field $`K` with continuous inversion.
* {forward}`TauCeti.DualWeylModule.schurMatrix_one`,
  {forward}`TauCeti.DualWeylModule.schurMatrix_mul` and
  {forward}`TauCeti.DualWeylModule.schurMatrix_smul`: $`S(1) = 1`, $`S(g \cdot z) = S(g) \cdot S(z)`
  for rectangular matrices, and $`S(t \cdot z) = t^{|\mu|} \cdot S(z)`.
* {forward}`TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector` and
  {forward}`TauCeti.DualWeylModule.kroneckerPi_schurMatrix_mulVec_prod_evalVector`:
  $`S(z) \cdot ev_y = ev_{z \cdot y}` and its multi-place Kronecker-product lift.
* {forward}`TauCeti.DualWeylModule.schurMatrix_mulVec_single_highestWeight`: $`S(z)` sends the
  highest-weight basis vector to the evaluation vector $`ev_z`.
* {forward}`TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector_one_of_blockTriangular`:
  upper-triangular matrices act on {name}`TauCeti.DualWeylModule.evalVector` μ hμ 1 by the weight
  {forward_lean}`(μ : YoungDiagram).rowLen`.
* {forward}`TauCeti.DualWeylModule.schurMatrix_diagonal`: a diagonal matrix acts diagonally, by the
  monomial of the content of each tableau.
* {forward}`TauCeti.DualWeylModule.trace_schurMatrix_diagonal` and
  {forward}`TauCeti.DualWeylModule.trace_schurMatrix_diagonal_mul_det`: the character is the Schur
  polynomial, and Weyl's character formula in the cross-multiplied form: the character times the
  alternant $`\det (x_a^{N - 1 - b})` is the alternant
  $`\det (x_a^{\operatorname{rowLen}(\mu, b) + N - 1 - b})`.
* {forward}`TauCeti.DualWeylModule.trace_schurMatrix_eq_of_mul_eq_mul`: the character is a class
  function.
* {forward}`TauCeti.DualWeylModule.trace_schurMatrix_eq_eval_of_mul_eq_mul_diagonal` and
  {forward}`TauCeti.DualWeylModule.trace_schurMatrix_mul_det_of_mul_eq_mul_diagonal`: the same two
  formulas at a conjugate $`P \cdot \operatorname{diagonal}(x) \cdot P^{-1}` of a diagonal matrix,
  the second for $`\mu` with at most $`N` rows.
* {forward}`TauCeti.DualWeylModule.schurMatrix_eq_det_pow_smul_submatrix`,
  {forward}`TauCeti.DualWeylModule.submatrix_schurMatrix_eq_iff`,
  {forward}`TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant_eq_pow_mul`,
  {forward}`TauCeti.DualWeylModule.det_pow_smul_submatrix_schurMatrix_mulVec_evalVector`,
  {forward}`TauCeti.DualWeylModule.submatrix_schurMatrix_mul_eq_det_pow_smul` and
  {forward (full := TauCeti.DualWeylModule.prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector)}`prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector`
  (in the namespace TauCeti.DualWeylModule): full columns split off as powers of the determinant
  (single-place and multi-place).

## References

* C. De Concini, D. Eisenbud, C. Procesi, _Young diagrams and determinantal varieties_,
  Invent. Math. *56* (1980), 129-165.
* K. Akin, D. A. Buchsbaum, J. Weyman, _Schur functors and Schur complexes_, Adv. Math. *44*
  (1982), 207-278.

The definition of the Schur matrix as the unique coefficients of the expansion, and the proofs of
its properties from that uniqueness, follow the method of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
[src/Lib/GLn/SchurModule/SchurMatrix.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/SchurMatrix.lean)
(the source's definition of the Schur matrix, the source's base change lemma, the source's left
multiplication lemma, the source's diagonal lemma, the source's Weyl character lemma, the source's
lemma on evaluation vectors), where it is set up for the semi-invariants of a Borel subgroup and a
basis that is not identified with the semistandard tableaux.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

/-! ### The Schur matrix -/

section SchurMatrix

variable {R : Type*} [CommRing R] {N N' N'' n : ℕ} (μ : YoungDiagram)

/-- The *Schur matrix* of an $`N' \times N` matrix {lean}`z` for the Young diagram {lean}`μ`: the
matrix of the coefficients of the expansion
$`b_T(z \cdot y) = \sum_U \operatorname{schurMatrix}(\mu, z)_{T U} \, b_U(y)` of the standard
bideterminant of a tableau $`T` in {lean}`N'` letters, at $`z \cdot y`, in the standard
bideterminants of the tableaux $`U` in {lean}`N` letters
({forward}`TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant`). It is read off in the matrix
of variables with {lean}`μ.colLen 0` columns; by
{forward}`TauCeti.DualWeylModule.schurMatrix_eq_iff` any number
{forward_lean}`n ≥ (μ : YoungDiagram).colLen 0` of columns gives the same matrix. -/
noncomputable def schurMatrix (z : Matrix (Fin N') (Fin N) R) :
    Matrix (BoundedSSYT N' μ) (BoundedSSYT N μ) R :=
  Matrix.of fun T U => (standardBasis R N (n := μ.colLen 0) le_rfl).repr
    ⟨mvPolynomialMulLeft z (bideterminant R μ le_rfl (ssytFilling T)),
      mvPolynomialMulLeft_mem_dualWeylModule z (bideterminant_mem_dualWeylModule R μ le_rfl _)⟩ U

/-- *The entries of the Schur matrix are coordinates in the standard basis.* The entry of the Schur
matrix of {lean}`z` at the tableaux {lean}`T` and {lean}`U` is the coordinate at $`b_U` of
$`b_T(z \cdot y)` in the standard basis of the dual Weyl module of the
$`N \times \operatorname{colLen}(\mu, 0)` matrix of variables $`y`. -/
theorem schurMatrix_apply (z : Matrix (Fin N') (Fin N) R) (T : BoundedSSYT N' μ)
    (U : BoundedSSYT N μ) :
    schurMatrix μ z T U = (standardBasis R N (n := μ.colLen 0) le_rfl).repr
      ⟨mvPolynomialMulLeft z (bideterminant R μ le_rfl (ssytFilling T)),
        mvPolynomialMulLeft_mem_dualWeylModule z (bideterminant_mem_dualWeylModule R μ le_rfl _)⟩
      U :=
  (rfl)

/-- The expansion that defines the Schur matrix, in the matrix of variables with {lean}`μ.colLen 0`
columns. -/
private theorem mvPolynomialMulLeft_bideterminant_colLen (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' μ) :
    mvPolynomialMulLeft z (bideterminant R μ le_rfl (ssytFilling T)) =
      ∑ U, schurMatrix μ z T U • bideterminant R μ (le_refl (μ.colLen 0)) (ssytFilling U) := by
  simp only [schurMatrix_apply]
  exact (sum_standardBasis_repr_smul le_rfl _).symm

/-- *The Schur matrix expands the substituted bideterminants.* For a tableau {lean}`T` of shape
{lean}`μ` in {lean}`N'` letters and the $`N \times n` matrix of variables $`y`,
{lean}`n ≥ μ.colLen 0`:
$`b_T(z \cdot y) = \sum_U \operatorname{schurMatrix}(\mu, z)_{T U} \, b_U(y)`, the sum running over
the tableaux of shape {lean}`μ` in {lean}`N` letters. -/
theorem mvPolynomialMulLeft_bideterminant (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' μ) :
    mvPolynomialMulLeft z (bideterminant R μ hμ (ssytFilling T)) =
      ∑ U, schurMatrix μ z T U • bideterminant R μ hμ (ssytFilling U) := by
  rw [← rename_bideterminant R μ le_rfl hμ, mvPolynomialMulLeft_rename,
    mvPolynomialMulLeft_bideterminant_colLen, map_sum]
  simp only [map_smul, rename_bideterminant]

/-- *Uniqueness of the Schur matrix.* For any number {lean}`n ≥ μ.colLen 0` of columns of the matrix
of variables, the Schur matrix of {lean}`z` is the only matrix {lean}`A` with
$`b_T(z \cdot y) = \sum_U A_{T U} \, b_U(y)` for every tableau $`T`. -/
theorem schurMatrix_eq_iff (hμ : μ.colLen 0 ≤ n) {z : Matrix (Fin N') (Fin N) R}
    {A : Matrix (BoundedSSYT N' μ) (BoundedSSYT N μ) R} :
    schurMatrix μ z = A ↔ ∀ T, mvPolynomialMulLeft z (bideterminant R μ hμ (ssytFilling T)) =
      ∑ U, A T U • bideterminant R μ hμ (ssytFilling U) := by
  refine ⟨fun h T => h ▸ mvPolynomialMulLeft_bideterminant μ hμ z T, fun h => ?_⟩
  exact matrix_eq_of_sum_smul_bideterminant_eq hμ fun T =>
    (mvPolynomialMulLeft_bideterminant μ hμ z T).symm.trans (h T)

/-! ### Base change and continuity -/

/-- *Base change.* The Schur matrix commutes with every homomorphism of commutative rings
$`\varphi : R \to S`, applied entrywise. -/
theorem schurMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ (z.map φ) = (schurMatrix μ z).map φ := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  have h := congrArg (MvPolynomial.map φ) (mvPolynomialMulLeft_bideterminant μ le_rfl z T)
  rw [map_mvPolynomialMulLeft, map_bideterminant, map_sum] at h
  simpa only [smul_eq_C_mul, map_mul, map_C, map_bideterminant, Matrix.map_apply] using h

/-- The conjugate transpose of a Schur matrix is the transpose of the Schur matrix of the
entrywise conjugate matrix, over every commutative star ring {lean}`R`. -/
theorem conjTranspose_schurMatrix [StarRing R] (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ z)ᴴ = (schurMatrix μ (z.map star))ᵀ := by
  have h : (schurMatrix μ z).map (starRingEnd R) = schurMatrix μ (z.map (starRingEnd R)) :=
    (schurMatrix_map μ (starRingEnd R) z).symm
  have hstar : (starRingEnd R : R → R) = star := funext starRingEnd_apply
  rw [hstar] at h
  rw [← Matrix.transpose_transpose (schurMatrix μ z)ᴴ, Matrix.conjTranspose_transpose, h]

/-- *The entries of a Schur matrix are integer polynomials in the entries of the matrix.* The Schur
matrix of {lean}`z` is obtained from the Schur matrix of the generic $`N' \times N` matrix over
$`\mathbb{Z}[x_{b,a}]` by evaluating its entries at $`x_{b,a} = z b a`. -/
theorem map_schurMatrix_mvPolynomialX (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ (mvPolynomialX (Fin N') (Fin N) ℤ)).map (aeval fun p => z p.1 p.2) =
      schurMatrix μ z := by
  have h := schurMatrix_map μ (aeval (R := ℤ) fun p : Fin N' × Fin N => z p.1 p.2).toRingHom
    (mvPolynomialX (Fin N') (Fin N) ℤ)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [← h]
  congr 1
  ext b a
  simp

/-- *Continuity.* Over a topological ring the Schur matrix depends continuously on the matrix:
its entries are polynomials in the entries of $`z`. -/
theorem continuous_schurMatrix [TopologicalSpace R] [IsTopologicalSemiring R] :
    Continuous (schurMatrix (R := R) (N := N) (N' := N') μ) := by
  have h : schurMatrix (R := R) (N := N) (N' := N') μ = fun z =>
      (schurMatrix μ (mvPolynomialX (Fin N') (Fin N) ℤ)).map (aeval fun p => z p.1 p.2) :=
    funext fun z => (map_schurMatrix_mvPolynomialX μ z).symm
  rw [h]
  refine continuous_pi fun T => continuous_pi fun U => ?_
  simp only [Matrix.map_apply, aeval_def, eval₂_eq_eval_map]
  exact (continuous_eval _).comp
    (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

/-! ### Multiplicativity -/

/-- The Schur matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem schurMatrix_one [DecidableEq (BoundedSSYT N μ)] :
    schurMatrix μ (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  simp [Matrix.one_apply, ite_smul]

/-- *Multiplicativity.* For rectangular matrices {lean}`g` ($`N'' \times N'`) and {lean}`z`
($`N' \times N`), the Schur matrix of $`g \cdot z` is the product of the Schur matrices:
substituting $`z \cdot y` into $`b_T(g \cdot y') = \sum_U S(g)_{T U} \, b_U(y')` gives
$`b_T(g \cdot z \cdot y)`. -/
@[simp]
theorem schurMatrix_mul (g : Matrix (Fin N'') (Fin N') R) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ (g * z) = schurMatrix μ g * schurMatrix μ z := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  rw [mvPolynomialMulLeft_mul, AlgHom.comp_apply, mvPolynomialMulLeft_bideterminant μ le_rfl g,
    map_sum]
  simp only [map_smul, mvPolynomialMulLeft_bideterminant μ le_rfl z, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_smul]

/-- The Schur matrices of square matrices, as a monoid homomorphism
{lean}`Matrix (Fin N) (Fin N) R →* Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R`. -/
noncomputable def schurMatrixHom [DecidableEq (BoundedSSYT N μ)] :
    Matrix (Fin N) (Fin N) R →* Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R where
  toFun := schurMatrix μ
  map_one' := schurMatrix_one μ
  map_mul' := schurMatrix_mul μ

@[simp]
theorem schurMatrixHom_apply [DecidableEq (BoundedSSYT N μ)] (g : Matrix (Fin N) (Fin N) R) :
    schurMatrixHom μ g = schurMatrix μ g :=
  (rfl)
/-- The *representation of weight $`(\mu, e)`* of $`\operatorname{GL}_N(R)`, $`e \in \mathbb{Z}`:
the Schur matrices twisted by a power of the determinant,
$`g \mapsto \det(g)^e \cdot \operatorname{schurMatrix}(\mu, g)`. -/
noncomputable def schurRep [DecidableEq (BoundedSSYT N μ)] (e : ℤ) :
    GL (Fin N) R →* GL (BoundedSSYT N μ) R :=
  MonoidHom.toHomUnits
    { toFun g := ((GeneralLinearGroup.det g ^ e : Rˣ) : R) • schurMatrix μ (g : Matrix _ _ R)
      map_one' := by simp
      map_mul' g h := by
        simp only [map_mul, mul_zpow, Units.val_mul, schurMatrix_mul, smul_mul_smul_comm] }

@[simp]
theorem coe_schurRep_apply [DecidableEq (BoundedSSYT N μ)] (e : ℤ) (g : GL (Fin N) R) :
    (schurRep μ e g : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) =
      ((GeneralLinearGroup.det g ^ e : Rˣ) : R) • schurMatrix μ (g : Matrix (Fin N) (Fin N) R) :=
  (rfl)

/-- Base change of {name}`schurRep` along any ring homomorphism {lean}`φ : R →+* S`. -/
theorem schurRep_map {S : Type*} [CommRing S] [DecidableEq (BoundedSSYT N μ)]
    (φ : R →+* S) (e : ℤ) (g : GL (Fin N) R) :
    schurRep μ e (GeneralLinearGroup.map φ g) = GeneralLinearGroup.map φ (schurRep μ e g) := by
  have hg : (GeneralLinearGroup.map φ g : Matrix (Fin N) (Fin N) S) =
      (g : Matrix (Fin N) (Fin N) R).map φ := by
    ext i j
    simp only [GeneralLinearGroup.map_apply, Matrix.map_apply]
  have hdet : ((GeneralLinearGroup.det (GeneralLinearGroup.map φ g) ^ e : Sˣ) : S) =
      φ ((GeneralLinearGroup.det g ^ e : Rˣ) : R) := by
    rw [GeneralLinearGroup.map_det, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  ext i j
  simp only [coe_schurRep_apply, GeneralLinearGroup.map_apply, hg, hdet, schurMatrix_map,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]

/-- *Continuity of {name}`schurRep`.* Over a topological field {lean}`K` with continuous inversion,
if a family of invertible matrices {lean}`g : X → GL (Fin N) K` varies continuously in
{lean}`Matrix (Fin N) (Fin N) K`, then so does $`x \mapsto \operatorname{schurRep}(\mu, e)(g(x))`.
-/
theorem continuous_coe_schurRep_comp {X K : Type*} [TopologicalSpace X] [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) {g : X → GL (Fin N) K}
    (hg : Continuous fun x ↦ (g x : Matrix (Fin N) (Fin N) K)) :
    Continuous fun x ↦ (schurRep μ e (g x) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) K) := by
  have hdet : Continuous fun x ↦ ((g x : Matrix (Fin N) (Fin N) K).det) ^ e :=
    hg.matrix_det.zpow₀ e fun x ↦ Or.inl (Matrix.GeneralLinearGroup.det_ne_zero (g x))
  have hmat : Continuous fun x ↦ schurMatrix μ (g x : Matrix (Fin N) (Fin N) K) :=
    (continuous_schurMatrix (R := K) (N := N) (N' := N) (μ := μ)).comp hg
  have h : (fun x ↦ (schurRep μ e (g x) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) K)) =
      fun x ↦ ((g x : Matrix (Fin N) (Fin N) K).det) ^ e •
        schurMatrix μ (g x : Matrix (Fin N) (Fin N) K) := by
    funext x
    simp [coe_schurRep_apply]
  rw [h]
  exact hdet.smul hmat

/-! ### Evaluation vectors -/

/-- *The Schur matrix acts on evaluation vectors*: $`S(z) \cdot ev_y = ev_{z \cdot y}`. -/
theorem schurMatrix_mulVec_evalVector (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (y : Matrix (Fin N) (Fin n) R) :
    schurMatrix μ z *ᵥ evalVector μ hμ y = evalVector μ hμ (z * y) := by
  ext T
  rw [evalVector_apply, ← eval_mvPolynomialMulLeft, mvPolynomialMulLeft_bideterminant μ hμ,
    map_sum]
  simp [mulVec, dotProduct, smul_eval]

/-- The Schur matrix of {lean}`z` sends the highest-weight basis vector to the evaluation vector at
{lean}`z`: the highest-weight basis vector is $`ev_1`, and $`S(z) \cdot ev_1 = ev_z`. -/
theorem schurMatrix_mulVec_single_highestWeight [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ N) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ z *ᵥ Pi.single (BoundedSSYT.highestWeight μ hμ) 1 = evalVector μ hμ z := by
  rw [← evalVector_one_eq_single_highestWeight, schurMatrix_mulVec_evalVector, Matrix.mul_one]

/-- *Multi-place evaluation identity (without full columns):*
{name (full := Matrix.kroneckerPi)}`kroneckerPi` of rectangular Schur matrices acts on a pure tensor
of evaluation vectors by left-multiplying each array $`y \tau` by $`z \tau`.
-/
theorem kroneckerPi_schurMatrix_mulVec_prod_evalVector
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ
        (fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) (y τ) (j τ)) =
      fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) (z τ * y τ) (j τ) := by
  rw [Matrix.kroneckerPi_mulVec_prod]
  funext j
  exact Finset.prod_congr rfl fun τ _ ↦
    congrFun (schurMatrix_mulVec_evalVector (μ τ) (hμ τ) (z τ) (y τ)) (j τ)

/-- Upper-triangular matrices act on the identity evaluation vector
{lean}`evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)` by the weight {lean}`μ.rowLen`. -/
theorem schurMatrix_mulVec_evalVector_one_of_blockTriangular (hμ : μ.colLen 0 ≤ N)
    {B : Matrix (Fin N) (Fin N) R} (hB : B.BlockTriangular id) :
    schurMatrix μ B *ᵥ evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R) =
      (∏ a : Fin N, B a a ^ μ.rowLen a) • evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R) := by
  rw [schurMatrix_mulVec_evalVector, Matrix.mul_one, evalVector_of_blockTriangular hμ hB]

/-- Right multiplication by an upper triangular matrix scales evaluation vectors by the
character of their column degrees. -/
theorem evalVector_mul_of_isUpperTriangular (hμ : μ.colLen 0 ≤ n)
    (Y : Matrix (Fin N) (Fin n) R) {B : Matrix (Fin n) (Fin n) R}
    (hB : B.IsUpperTriangular) :
    evalVector μ hμ (Y * B) =
      (∏ i : Fin n, B i i ^ μ.rowLen i) • evalVector μ hμ Y := by
  calc
    evalVector μ hμ (Y * B) =
        schurMatrix μ Y *ᵥ (schurMatrix μ B *ᵥ evalVector μ hμ 1) := by
      simp only [schurMatrix_mulVec_evalVector, Matrix.mul_one]
    _ = (∏ i : Fin n, B i i ^ μ.rowLen i) • evalVector μ hμ Y := by
      rw [schurMatrix_mulVec_evalVector_one_of_blockTriangular μ hμ hB, mulVec_smul,
        schurMatrix_mulVec_evalVector, Matrix.mul_one]

/-! ### Diagonal matrices and the character -/

/-- *Diagonal matrices act diagonally.* The Schur matrix of $`\operatorname{diagonal}(x)` is
diagonal, with entry $`\prod_a x(a)^{c_a}` at the tableau $`U`, $`c_a` the number of entries of $`U`
equal to $`a`. -/
theorem schurMatrix_diagonal [DecidableEq (BoundedSSYT N μ)] (x : Fin N → R) :
    schurMatrix μ (diagonal x) = diagonal fun U => ∏ a, x a ^ BoundedSSYT.weight U a := by
  rw [schurMatrix_eq_iff μ le_rfl]
  intro T
  rw [mvPolynomialMulLeft_diagonal_bideterminant]
  simp [diagonal_apply, ite_smul, BoundedSSYT.weight_apply]

/-- Scaling just row {lean}`j` acts diagonally on the Schur coordinates, with eigenvalue
$`z` to the power {name}`TauCeti.BoundedSSYT.weight` of $`T` at $`j` on the tableau $`T`. -/
theorem schurMatrix_diagonal_update [DecidableEq (BoundedSSYT N μ)] (j : Fin N) (z : R) :
    schurMatrix μ (diagonal (Function.update 1 j z)) =
      diagonal fun T : BoundedSSYT N μ ↦ z ^ T.weight j := by
  rw [schurMatrix_diagonal]
  congr 1
  funext T
  simp [Function.update_apply]

/-- *Homogeneity.* The Schur matrix of $`t \cdot z` is $`t^{|\mu|}` times that of {lean}`z`,
$`|\mu|` the number of cells of {lean}`μ`. -/
@[simp]
theorem schurMatrix_smul (t : R) (z : Matrix (Fin N') (Fin N) R) :
    schurMatrix μ (t • z) = t ^ μ.card • schurMatrix μ z := by
  classical
  rw [smul_eq_diagonal_mul, schurMatrix_mul, schurMatrix_diagonal]
  ext T U
  simp only [diagonal_mul, Finset.prod_pow_eq_pow_sum, BoundedSSYT.sum_weight, Matrix.smul_apply,
    smul_eq_mul]

/-- *The character is the Schur polynomial.* The trace of the Schur matrix of
$`\operatorname{diagonal}(x)` is the Schur polynomial of {lean}`μ` in {lean}`N` variables evaluated
at {lean}`x`. -/
theorem trace_schurMatrix_diagonal (x : Fin N → R) :
    trace (schurMatrix μ (diagonal x)) = eval x (diagramSchurPoly N R μ) := by
  classical
  rw [schurMatrix_diagonal, trace_diagonal, eval_diagramSchurPoly]

/-- *Weyl's character formula.* For a Young diagram {lean}`μ` with at most {lean}`N` rows, the trace
of the Schur matrix of $`\operatorname{diagonal}(x)` times the alternant $`\det (x a^{N - 1 - b})`
is the alternant $`\det (x(a)^{\operatorname{rowLen}(\mu, b) + N - 1 - b})`. -/
theorem trace_schurMatrix_diagonal_mul_det (hμ : μ.colLen 0 ≤ N) (x : Fin N → R) :
    trace (schurMatrix μ (diagonal x)) * det (of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ))) =
      det (of fun a b : Fin N => x a ^ (μ.rowLen b + (N - 1 - b))) := by
  have h := congrArg (eval x) (diagramSchurPoly_mul_alternant (R := R) N μ hμ)
  rw [map_mul, eval_alternant, eval_alternant] at h
  simp only [YoungDiagram.betaNumber_def] at h
  rw [trace_schurMatrix_diagonal, h]

/-! ### The character at conjugates of diagonal matrices -/

/-- *The character is a class function.* If $`A \cdot P = P \cdot B` for an invertible {lean}`P`,
the Schur matrices of {lean}`A` and {lean}`B` have the same trace. -/
theorem trace_schurMatrix_eq_of_mul_eq_mul {A B : Matrix (Fin N) (Fin N) R} {P : GL (Fin N) R}
    (h : A * P = P * B) : trace (schurMatrix μ A) = trace (schurMatrix μ B) := by
  classical
  have hc := trace_units_conj' (Units.map (schurMatrixHom μ) P) (schurMatrix μ A)
  rw [Units.coe_map_inv, Units.coe_map, schurMatrixHom_apply, schurMatrixHom_apply] at hc
  rw [(Units.eq_inv_mul_iff_mul_eq P).2 h.symm, ← mul_assoc, schurMatrix_mul, schurMatrix_mul, hc]

/-- *The character at a conjugate of a diagonal matrix.* If
$`A \cdot P = P \cdot \operatorname{diagonal}(x)` for an invertible {lean}`P`, the trace of the
Schur matrix of {lean}`A` is the Schur polynomial of {lean}`μ` evaluated at {lean}`x`. -/
theorem trace_schurMatrix_eq_eval_of_mul_eq_mul_diagonal {A : Matrix (Fin N) (Fin N) R}
    {P : GL (Fin N) R} {x : Fin N → R} (h : A * P = P * diagonal x) :
    trace (schurMatrix μ A) = eval x (diagramSchurPoly N R μ) := by
  rw [trace_schurMatrix_eq_of_mul_eq_mul μ h, trace_schurMatrix_diagonal]

/-- *Weyl's character formula at a conjugate of a diagonal matrix.* If
$`A \cdot P = P \cdot \operatorname{diagonal}(x)` for an invertible {lean}`P` and {lean}`μ` has at
most {lean}`N` rows, the trace of the Schur matrix of {lean}`A` times the alternant
$`\det (x a^{N - 1 - b})` is the alternant
$`\det (x(a)^{\operatorname{rowLen}(\mu, b) + N - 1 - b})`. -/
theorem trace_schurMatrix_mul_det_of_mul_eq_mul_diagonal (hμ : μ.colLen 0 ≤ N)
    {A : Matrix (Fin N) (Fin N) R} {P : GL (Fin N) R} {x : Fin N → R}
    (h : A * P = P * diagonal x) :
    trace (schurMatrix μ A) * det (of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ))) =
      det (of fun a b : Fin N => x a ^ (μ.rowLen b + (N - 1 - b))) := by
  rw [trace_schurMatrix_eq_of_mul_eq_mul μ h, trace_schurMatrix_diagonal_mul_det μ hμ]

end SchurMatrix

/-! ### Full columns -/

section FullColumns

variable {R : Type*} [CommRing R] {N N' n d : ℕ} {μ ν : YoungDiagram}

variable (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
include hμ hν h

/-- *Uniqueness of the Schur matrix with the full columns split off.* Let {lean}`ν` be {lean}`μ`
with {lean}`d` columns of the full height {lean}`N` prepended, both with at most {lean}`N` rows,
$`e` deleting the full columns, and $`N \le n`. For an $`N' \times N` matrix {lean}`z`,
$`\operatorname{schurMatrix}(\nu, z)` reindexed by $`\operatorname{id}` on the rows and $`e^{-1}` on
the columns is the only matrix {lean}`A` with
$`b_T(z \cdot y) = \Delta(y)^d \sum_U A_{T U} \, b_U(y)` for every tableau $`T` of shape {lean}`ν`
in {lean}`N'` letters, the sum running over the tableaux $`U` of shape {lean}`μ` in {lean}`N`
letters and $`\Delta(y)` the minor of $`y` on all rows and the first {lean}`N` columns. -/
theorem submatrix_schurMatrix_eq_iff (hN : N ≤ n) {z : Matrix (Fin N') (Fin N) R}
    {A : Matrix (BoundedSSYT N' ν) (BoundedSSYT N μ) R} :
    (schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm = A ↔
      ∀ T, mvPolynomialMulLeft z (bideterminant R ν (hν.trans hN) (ssytFilling T)) =
        mvPolynomialMinor R id (Fin.castLE hN) ^ d *
          ∑ U, A T U • bideterminant R μ (hμ.trans hN) (ssytFilling U) := by
  -- Multiplied by `Δ ^ d`, the standard bideterminants of shape `μ` are those of shape `ν`, so the
  -- expansion is the defining expansion of the Schur matrix of `ν`.
  have hA (T : BoundedSSYT N' ν) : mvPolynomialMinor R id (Fin.castLE hN) ^ d *
      ∑ U, A T U • bideterminant R μ (hμ.trans hN) (ssytFilling U) =
        ∑ V, A.submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h) T V •
          bideterminant R ν (hν.trans hN) (ssytFilling V) := by
    rw [Finset.mul_sum, ← (BoundedSSYT.fullColumnsEquiv hμ hν h).sum_comp]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, submatrix_apply, id, mul_smul_comm]
  simp only [hA, ← schurMatrix_eq_iff ν (hν.trans hN)]
  constructor
  · rintro rfl
    ext T V
    simp
  · intro hS
    ext T U
    simp [hS]

/-- *Schur matrices of rectangular matrices with the full columns split off.* Let {lean}`ν` be
{lean}`μ` with {lean}`d` columns of the full height {lean}`N` prepended, both with at most {lean}`N`
rows, and $`N \le n`. For an $`N' \times N` matrix {lean}`z` and a tableau {lean}`T` of shape
{lean}`ν` in {lean}`N'` letters,
$`b_T(z \cdot y) = \Delta(y)^d \sum_U \operatorname{schurMatrix}(\nu, z)_{T, e^{-1}(U)} \, b_U(y)`,
the sum running over the tableaux $`U` of shape {lean}`μ` in {lean}`N` letters, $`e` deleting the
full columns and $`\Delta(y)` the minor of $`y` on all rows and the first {lean}`N` columns. -/
theorem mvPolynomialMulLeft_bideterminant_eq_pow_mul (hN : N ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' ν) :
    mvPolynomialMulLeft z (bideterminant R ν (hν.trans hN) (ssytFilling T)) =
      mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        ∑ U, schurMatrix ν z T ((BoundedSSYT.fullColumnsEquiv hμ hν h).symm U) •
          bideterminant R μ (hμ.trans hN) (ssytFilling U) := by
  simpa only [submatrix_apply, id] using (submatrix_schurMatrix_eq_iff hμ hν h hN).mp rfl T

/-- *The full columns of a Schur matrix.* Let {lean}`ν` be {lean}`μ` with {lean}`d` columns of the
full height {lean}`N` prepended, both with at most {lean}`N` rows. The Schur matrix of an
$`N \times N` matrix {lean}`g` for {lean}`ν` is $`\det g^d` times its Schur matrix for {lean}`μ`,
the tableaux being matched by deleting the full columns
({name}`TauCeti.BoundedSSYT.fullColumnsEquiv`). -/
theorem schurMatrix_eq_det_pow_smul_submatrix (g : Matrix (Fin N) (Fin N) R) :
    schurMatrix ν g = g.det ^ d • (schurMatrix μ g).submatrix
      (BoundedSSYT.fullColumnsEquiv hμ hν h) (BoundedSSYT.fullColumnsEquiv hμ hν h) := by
  -- Substituting `g * y` multiplies `Δ(y)` by `det g`, so the expansion of `b_T(g * y)` along
  -- `Δ(y) ^ d` has the coefficients `det g ^ d • schurMatrix μ g`.
  have key := (submatrix_schurMatrix_eq_iff hμ hν h le_rfl (z := g)
    (A := (g.det ^ d • schurMatrix μ g).submatrix (BoundedSSYT.fullColumnsEquiv hμ hν h) id)).mpr
      fun T => by
        rw [bideterminant_ssytFilling_eq_pow_mul hμ hν h le_rfl, map_mul, map_pow,
          mvPolynomialMulLeft_mvPolynomialMinor, mvPolynomialMulLeft_bideterminant μ]
        simp only [submatrix_apply, id, Matrix.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul,
          map_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ => by ring
  ext T V
  simpa using congrFun (congrFun key T) (BoundedSSYT.fullColumnsEquiv hμ hν h V)

/-- *Evaluation vectors with the full columns split off.* Let {lean}`ν` be {lean}`μ` with {lean}`d`
columns of the full height {lean}`N` prepended, both with at most {lean}`N` rows, $`e` deleting the
full columns, and $`S(z)` the matrix
{lean}`(schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm`. For
$`N \le n`, an $`N' \times N` matrix {lean}`z` and an $`N \times n` matrix {lean}`y` with leading
$`N \times N` block $`y_0`,
$`\det(y_0)^d \, (S(z) \cdot ev_{\mu}(y)) = ev_{\nu}(z \cdot y)`, $`ev_{\mu}` and $`ev_{\nu}` the
evaluation vectors of the shapes {lean}`μ` and {lean}`ν`. -/
theorem det_pow_smul_submatrix_schurMatrix_mulVec_evalVector (hN : N ≤ n)
    (z : Matrix (Fin N') (Fin N) R) (y : Matrix (Fin N) (Fin n) R) :
    (y.submatrix id (Fin.castLE hN)).det ^ d •
        ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ
          evalVector μ (hμ.trans hN) y) =
      evalVector ν (hν.trans hN) (z * y) := by
  have hΔ : eval (fun p => y p.1 p.2) (mvPolynomialMinor R id (Fin.castLE hN)) =
      (y.submatrix id (Fin.castLE hN)).det := by
    rw [← aeval_eq_eval, aeval_mvPolynomialMinor]
  ext T
  rw [evalVector_apply ν, ← eval_mvPolynomialMulLeft,
    mvPolynomialMulLeft_bideterminant_eq_pow_mul hμ hν h hN, map_mul, map_pow, hΔ, map_sum]
  simp [mulVec, dotProduct, smul_eval]

/-- *Multiplicativity with the full columns split off.* Let {lean}`ν` be {lean}`μ` with {lean}`d`
columns of the full height {lean}`N` prepended, both with at most {lean}`N` rows, and normalise the
Schur matrix of an $`N' \times N` matrix {lean}`z` as $`S(z)`, the matrix
$`\operatorname{schurMatrix}(\nu, z)` reindexed by $`\operatorname{id}` on the rows and $`e^{-1}` on
the columns ({name}`Matrix.submatrix`),, $`e` deleting the full columns. Then
$`S(z \cdot g) = \det g^d \cdot S(z) \cdot \operatorname{schurMatrix}(\mu, g)` for every
$`N \times N` matrix {lean}`g`. -/
theorem submatrix_schurMatrix_mul_eq_det_pow_smul (z : Matrix (Fin N') (Fin N) R)
    (g : Matrix (Fin N) (Fin N) R) :
    (schurMatrix ν (z * g)).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm =
      g.det ^ d • ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *
        schurMatrix μ g) := by
  rw [schurMatrix_mul, schurMatrix_eq_det_pow_smul_submatrix hμ hν h g]
  ext T U
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.mul_apply, id, smul_eq_mul,
    Finset.mul_sum, Equiv.apply_symm_apply]
  rw [← (BoundedSSYT.fullColumnsEquiv hμ hν h).sum_comp]
  refine Finset.sum_congr rfl fun V _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

end FullColumns

/-- *Multi-place evaluation vectors with the full columns split off.* At each place $`\tau`, let
$`\nu \tau` be $`\mu \tau` with $`d \tau` columns of the full height $`N \tau` prepended, both with
at most $`N \tau` rows, $`e \tau` the value at $`\tau` of
{lean}`fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)` deleting the full columns, and
$`S(z \tau)` the value at $`\tau` of
{lean}`fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm`.
For $`N \tau \le n \tau`,
$`N' \tau \times N \tau` matrices $`z \tau` and $`N \tau \times n \tau` matrices $`y \tau` with
leading $`N \tau \times N \tau` blocks $`y_{\tau,0}`,
$`\left(\prod_\tau \det(y_{\tau,0})^{d \tau}\right) \cdot (\operatorname{kroneckerPi}(\tau \mapsto S(z \tau)) \cdot ev_{\mu}(y)) = ev_{\nu}(z \cdot y)`,
where $`ev_{\mu}(y)` and $`ev_{\nu}(z \cdot y)` are the pure tensors of evaluation vectors of shapes
$`\mu \tau` and $`\nu \tau`. -/
theorem prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector
    {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' n : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    (∏ τ, ((y τ).submatrix id (Fin.castLE (hN τ))).det ^ d τ) •
        (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
            (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ
          fun j ↦ ∏ τ, evalVector (μ τ) ((hμ τ).trans (hN τ)) (y τ) (j τ)) =
      fun j ↦ ∏ τ, evalVector (ν τ) ((hν τ).trans (hN τ)) (z τ * y τ) (j τ) := by
  rw [Matrix.kroneckerPi_mulVec_prod]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (det_pow_smul_submatrix_schurMatrix_mulVec_evalVector
      (hμ := hμ τ) (hν := hν τ) (h := h τ) (hN τ) (z τ) (y τ)) (j τ)

end DualWeylModule

end TauCeti
