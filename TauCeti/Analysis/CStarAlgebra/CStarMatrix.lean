/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.LinearAlgebra.Matrix.MurrayVonNeumann
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.PartialIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic, structural, and norm API for {name}`CStarMatrix`

We record associativity and conjugate-transpose identities for rectangular C⋆-matrices, together
with their conversion to ordinary matrices, and basic algebraic, structural, and norm API for
{name}`CStarMatrix` that Mathlib lacks: entries of finite sums and of $`1 \times 1` matrices,
entrywise images under sums and scalar multiples of linear maps, the transpose as a linear map, the
star algebra isomorphism $`M_m(M_n(A)) \simeq M_{m \times n}(A)`, the diagonal embeddings
$`b \mapsto \operatorname{diag}(b, \ldots, b)` and
$`d \mapsto \operatorname{diag}(d_1, \ldots, d_n)`, corner embeddings into block-diagonal matrices,
norms of diagonal and block-diagonal matrices, and topological identifications with
$`\operatorname{GL}(n, A)` and unitary matrices.

For matrix-unit identities and the scalar matrix units $`e_{ij}`, see
{module -checked}`TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit`. For the quadratic-form
positivity criterion and positivity-preserving matrix operations, see
{module -checked}`TauCeti.Analysis.CStarAlgebra.Matrix.Order`. For scalar compression of
C⋆-matrices, see {module -checked}`TauCeti.Analysis.CStarAlgebra.Matrix.Compression`.

## Main declarations

* {forward}`CStarMatrix.instNonUnitalContinuousFunctionalCalculusReal`: the real continuous
  functional calculus of {forward_lean}`CStarMatrix n n A`, which instance search does not find on
  its own.
* {forward}`CStarMatrix.instIsSimpleRing`: square matrices over a simple ring form a simple ring.
* {forward}`CStarMatrix.instSeparableSpace`: finite matrices over a separable C⋆-algebra form a
  separable space.
* {forward}`CStarMatrix.instModuleFinite`: {forward_lean}`CStarMatrix m n A` is a finite module over
  finite index types when $`A` is finite, so {forward_lean}`CStarMatrix m n ℂ` is
  finite-dimensional.
* {forward}`CStarMatrix.ofMatrix_symm_mul`, {forward}`CStarMatrix.ofMatrix_symm_conjTranspose`,
  {forward}`CStarMatrix.ofMatrix_symm_star`: reading a C⋆-matrix as an ordinary matrix preserves
  rectangular multiplication and conjugate transpose, and sends {name}`star` to conjugate transpose;
  the companions {forward}`CStarMatrix.ofMatrix_symm_zero`,
  {forward (full := CStarMatrix.ofMatrix_symm_one)}`ofMatrix_symm_one`,
  {forward (full := CStarMatrix.ofMatrix_symm_add)}`ofMatrix_symm_add`,
  {forward (full := CStarMatrix.ofMatrix_symm_neg)}`ofMatrix_symm_neg`,
  {forward (full := CStarMatrix.ofMatrix_symm_sub)}`ofMatrix_symm_sub`,
  {forward (full := CStarMatrix.ofMatrix_symm_smul)}`ofMatrix_symm_smul`,
  {forward (full := CStarMatrix.ofMatrix_symm_sum)}`ofMatrix_symm_sum`,
  {forward}`CStarMatrix.ofMatrixL_symm_apply`,
  {forward}`CStarMatrix.trace_ofMatrix_symm_unitary_conj`, and
  {forward}`CStarMatrix.continuous_trace_ofMatrix_symm` do the same for the other algebraic
  operations, the inverse {name}`ContinuousLinearEquiv.symm` of {name}`CStarMatrix.ofMatrixL`, and
  unitary invariance and continuity of the matrix trace.
* {forward}`Matrix.GeneralLinearGroup.toCStarMatrixUnits`: invertible matrices over a unital
  C⋆-algebra $`A` as the invertible elements of {forward_lean}`CStarMatrix n n A`, an isomorphism of
  topological groups.
* {forward}`Matrix.toCStarMatrixUnitary`: unitary matrices over a unital C⋆-algebra $`A` as the
  unitaries of {forward_lean}`CStarMatrix n n A`, a homeomorphism.
* {forward}`CStarMatrix.isStarProjection_ofMatrix_symm_iff`,
  {forward}`CStarMatrix.isStarProjection_ofMatrix_iff`: a C⋆-matrix is a star projection exactly
  when the underlying matrix is; companions {forward}`CStarMatrix.isSelfAdjoint_ofMatrix_iff` and
  {forward}`CStarMatrix.ofMatrix_mem_unitary_iff` do the same for self-adjoint and unitary matrices.
* {forward}`CStarMatrix.mul_eq_self_of_conjTranspose_mul_eq`: over a star-ordered ring with proper
  star, a rectangular matrix is supported on its initial projection.
* {forward}`CStarMatrix.sum_apply`, {forward}`CStarMatrix.toOneByOne_apply`,
  {forward}`CStarMatrix.reindexₐ_apply_apply`: entries of finite sums, of $`1 \times 1` C⋆-matrices
  and of reindexed matrices, with {forward}`CStarMatrix.norm_toOneByOne`: $`\|[a]\| = \|a\|`, and
  {forward}`CStarMatrix.norm_map_toOneByOne_linearMap`: $`\|[\varphi a]\| = \|\varphi a\|` for a
  linear map $`\varphi`.
* {forward}`CStarMatrix.norm_map_reindexₐ_linearMap`: reindexing preserves the norm of the entrywise
  image under a linear map.
* {forward}`CStarMatrix.transposeₗ`: the transpose of C⋆-matrices, as a linear map.
* {forward}`CStarMatrix.compStarAlgEquiv`: {name}`Matrix.comp` as a star algebra isomorphism
  $`M_m(M_n(A)) \simeq M_{m \times n}(A)`.
* {forward}`CStarMatrix.piStarAlgEquiv`: a matrix over a product is the family of its components,
  $`M_m(\Pi B_i) \simeq \Pi M_m(B_i)`, as a star algebra isomorphism.
* {forward}`CStarMatrix.diagonalNonUnitalStarAlgHom`: the diagonal embedding
  $`b \mapsto \operatorname{diag}(b, \ldots, b)` of $`B` in $`M_n(B)`, with
  {forward}`CStarMatrix.norm_diagonalNonUnitalStarAlgHom_le` and
  {forward}`CStarMatrix.norm_map_toSpanSingleton_le`: $`\|[x_{ij} \cdot a]\| \le \|x\| \|a\|` for a
  scalar matrix $`x`.
* {forward}`CStarMatrix.diagonalStarAlgHom`: the diagonal embedding
  $`d \mapsto \operatorname{diag}(d_1, \ldots, d_n)` of $`n \to A` in $`M_n(A)`, as a star algebra
  homomorphism.
* {forward}`CStarMatrix.blockDiagonalSingle`: the corner embedding of $`M_{n i}(B)` as the $`i`-th
  diagonal block of $`M_{\Sigma i, n i}(B)`, with {forward}`CStarMatrix.sum_blockDiagonalSingle`: a
  block-diagonal matrix is the sum of its corner embeddings.
* {forward}`CStarMatrix.blockDiagonalNonUnitalStarAlgHom`: the block-diagonal embedding
  $`\Pi i, M_{n i}(B) \to M_{\Sigma i, n i}(B)`, $`x \mapsto \operatorname{diag}(x_i)`, an injective
  star homomorphism.
* {forward}`CStarMatrix.map_zero_linearMap`, {forward}`CStarMatrix.map_add_linearMap`,
  {forward}`CStarMatrix.map_smul_linearMap`: applying $`0`, $`f + g` or $`c \cdot f` to every entry.
* {forward}`CStarMatrix.norm_ofMatrix_diagonal`: a diagonal matrix
  $`\operatorname{diag}(d_1, \ldots, d_n)` over a C⋆-algebra has norm $`\max_i \|d_i\|`, the sup
  norm of $`d`; {forward}`CStarMatrix.norm_ofMatrix_diagonal_fin_two` is the $`2 \times 2` case
  $`\|\operatorname{diag}(a, b)\| = \max(\|a\|, \|b\|)`, and
  {forward}`CStarMatrix.norm_ofMatrix_blockDiagonal'` the block-diagonal case
  $`\|\operatorname{diag}(x_i)\| = \max_i \|x_i\|`.
-/

public section

open Matrix

namespace CStarMatrix

section Comp

variable (R m n A : Type*) [Fintype m] [Fintype n] [AddCommMonoid A] [Mul A] [Star A] [SMul R A]

/-- An $`m \times m` matrix of $`n \times n` matrices is an $`(m \times n) \times (m \times n)`
matrix: {name}`Matrix.comp` as a star algebra isomorphism of C⋆-matrices. Multiplication of
C⋆-matrices is multiplication of the underlying matrices, so it is preserved by
{name}`Matrix.compRingEquiv`. -/
def compStarAlgEquiv :
    CStarMatrix m m (CStarMatrix n n A) ≃⋆ₐ[R] CStarMatrix (m × n) (m × n) A where
  toFun M := ofMatrix (Matrix.comp m m n n A M)
  invFun M := (Matrix.comp m m n n A).symm (ofMatrix.symm M)
  left_inv := (Matrix.comp m m n n A).left_inv
  right_inv := (Matrix.comp m m n n A).right_inv
  map_add' _ _ := rfl
  map_mul' := (Matrix.compRingEquiv m n A).map_mul
  map_smul' _ _ := rfl
  map_star' M := by
    ext ⟨i, k⟩ ⟨j, l⟩
    -- `Matrix.comp` takes a `Matrix` of `Matrix`es, so `Matrix.comp_apply` does not rewrite it at
    -- the C⋆-matrix `star M`; `change` reads both entries through the definition of `comp`.
    change (star M) i j k l = star (M j i l k)
    simp only [CStarMatrix.star_apply]

variable {R m n A}

@[simp]
theorem compStarAlgEquiv_apply (M : CStarMatrix m m (CStarMatrix n n A)) (i j : m × n) :
    compStarAlgEquiv R m n A M i j = M i.1 j.1 i.2 j.2 :=
  (rfl)

@[simp]
theorem compStarAlgEquiv_symm_apply (M : CStarMatrix (m × n) (m × n) A) (i j : m) (k l : n) :
    (compStarAlgEquiv R m n A).symm M i j k l = M (i, k) (j, l) :=
  (rfl)

/-- Applying a map entrywise commutes with {name}`compStarAlgEquiv`. -/
theorem compStarAlgEquiv_map {B : Type*} [AddCommMonoid B] [Mul B] [Star B] [SMul R B]
    (M : CStarMatrix m m (CStarMatrix n n A)) (f : A → B) :
    compStarAlgEquiv R m n B (M.map (·.map f)) = (compStarAlgEquiv R m n A M).map f :=
  (rfl)

end Comp

section Pi

variable (R m : Type*) {ι : Type*} (B : ι → Type*) [Fintype m] [∀ i, AddCommMonoid (B i)]
  [∀ i, Mul (B i)] [∀ i, Star (B i)] [∀ i, SMul R (B i)]

/-- A matrix over a product is the family of its components: $`M_m(\Pi B_i) \simeq \Pi M_m(B_i)`, as
a star algebra isomorphism of C⋆-matrices ({name}`Matrix.piRingEquiv` with the star structure). -/
def piStarAlgEquiv : CStarMatrix m m (∀ i, B i) ≃⋆ₐ[R] ∀ i, CStarMatrix m m (B i) where
  toFun M i := M.map (· i)
  invFun f := ofMatrix (Matrix.of fun j l i ↦ f i j l)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' := (Matrix.piRingEquiv (n := m) (β := B)).map_mul
  map_smul' _ _ := rfl
  map_star' M := by
    ext i j l
    simp [CStarMatrix.star_apply]

variable {R m B}

@[simp]
theorem piStarAlgEquiv_apply (M : CStarMatrix m m (∀ i, B i)) (i : ι) (j l : m) :
    piStarAlgEquiv R m B M i j l = M j l i :=
  (rfl)

@[simp]
theorem piStarAlgEquiv_symm_apply (f : ∀ i, CStarMatrix m m (B i)) (j l : m) (i : ι) :
    (piStarAlgEquiv R m B).symm f j l i = f i j l :=
  (rfl)

end Pi

section Diagonal

variable (R n B : Type*) [Fintype n] [DecidableEq n] [Monoid R] [NonUnitalNonAssocSemiring B]
  [StarAddMonoid B] [DistribMulAction R B]

/-- The diagonal embedding $`b \mapsto \operatorname{diag}(b, \ldots, b)` of {lean}`B` in
{lean}`CStarMatrix n n B`. The operations of C⋆-matrices are those of the underlying matrices, so
each field is the corresponding identity for {name}`Matrix.diagonal`. -/
def diagonalNonUnitalStarAlgHom : B →⋆ₙₐ[R] CStarMatrix n n B where
  toFun b := ofMatrix (Matrix.diagonal fun _ => b)
  map_smul' c b := congrArg ofMatrix (Matrix.diagonal_smul c fun _ : n => b)
  map_zero' := congrArg ofMatrix Matrix.diagonal_zero
  map_add' a b := congrArg ofMatrix (Matrix.diagonal_add (fun _ : n => a) fun _ => b).symm
  map_mul' a b := congrArg ofMatrix (Matrix.diagonal_mul_diagonal (fun _ : n => a) fun _ => b).symm
  map_star' b := congrArg ofMatrix (Matrix.diagonal_conjTranspose fun _ : n => b).symm

variable {R n B}

@[simp]
theorem diagonalNonUnitalStarAlgHom_apply (b : B) (i j : n) :
    diagonalNonUnitalStarAlgHom R n B b i j = if i = j then b else 0 :=
  Matrix.diagonal_apply ..

end Diagonal

section DiagonalStarAlgHom

variable (R n A : Type*) [Fintype n] [DecidableEq n] [CommSemiring R] [Semiring A] [StarRing A]
  [Algebra R A]

/-- The diagonal embedding $`d \mapsto \operatorname{diag}(d_1, \ldots, d_n)` of $`n \to A` in
{lean}`CStarMatrix n n A`, as a star algebra homomorphism: {name}`Matrix.diagonalAlgHom` commutes
with {name}`star` by {name}`Matrix.diagonal_conjTranspose`. -/
def diagonalStarAlgHom : (n → A) →⋆ₐ[R] CStarMatrix n n A where
  toAlgHom := Matrix.diagonalAlgHom R
  map_star' d := congrArg ofMatrix (Matrix.diagonal_conjTranspose d).symm

variable {R n A}

@[simp]
theorem diagonalStarAlgHom_apply (d : n → A) (i j : n) :
    diagonalStarAlgHom R n A d i j = if i = j then d i else 0 :=
  Matrix.diagonal_apply ..

end DiagonalStarAlgHom

section Algebraic

variable {n R A : Type*}

/-- Scalars commute past matrix multiplication on the left, as for {name}`Matrix`. -/
instance instIsScalarTowerSelf [Fintype n] [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [IsScalarTower R A A] :
    IsScalarTower R (CStarMatrix n n A) (CStarMatrix n n A) :=
  ⟨fun r M N => smul_mul r M N⟩

/-- Scalars commute past matrix multiplication on the right, as for {name}`Matrix`. -/
instance instSMulCommClassSelf [Fintype n] [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [SMulCommClass R A A] :
    SMulCommClass R (CStarMatrix n n A) (CStarMatrix n n A) :=
  ⟨fun r M N => (mul_smul M r N).symm⟩

/-- Matrices over finite index types with entries in a finite module form a finite module. In
particular {lean}`CStarMatrix m n ℂ` is finite-dimensional. -/
instance instModuleFinite {m : Type*} [Finite m] [Finite n] [Semiring R] [AddCommMonoid A]
    [Module R A] [Module.Finite R A] : Module.Finite R (CStarMatrix m n A) :=
  inferInstanceAs (Module.Finite R (m → n → A))

/-- Reading a C⋆-matrix as an ordinary matrix respects multiplication. -/
@[simp]
lemma ofMatrix_symm_mul {m k : Type*} [Fintype n] [Mul A] [AddCommMonoid A]
    (M : CStarMatrix m n A) (N : CStarMatrix n k A) :
    ofMatrix.symm (M * N) = ofMatrix.symm M * ofMatrix.symm N := (rfl)

/-- Reading a rectangular C⋆-matrix as an ordinary matrix preserves conjugate transpose. -/
@[simp]
lemma ofMatrix_symm_conjTranspose {m : Type*} [Star A] (M : CStarMatrix m n A) :
    ofMatrix.symm M.conjTranspose = (ofMatrix.symm M)ᴴ := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix sends {name}`star` to the conjugate transpose. -/
@[simp]
lemma ofMatrix_symm_star [Star A] (M : CStarMatrix n n A) :
    ofMatrix.symm (star M) = (ofMatrix.symm M)ᴴ := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix sends $`0` to $`0`. -/
@[simp]
lemma ofMatrix_symm_zero {m : Type*} [Zero A] : ofMatrix.symm (0 : CStarMatrix m n A) = 0 := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix sends $`1` to $`1`. -/
@[simp]
lemma ofMatrix_symm_one [DecidableEq n] [Zero A] [One A] :
    ofMatrix.symm (1 : CStarMatrix n n A) = 1 := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects addition. -/
@[simp]
lemma ofMatrix_symm_add [Add A] (M N : CStarMatrix n n A) :
    ofMatrix.symm (M + N) = ofMatrix.symm M + ofMatrix.symm N := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects negation. -/
@[simp]
lemma ofMatrix_symm_neg [Neg A] (M : CStarMatrix n n A) :
    ofMatrix.symm (-M) = -ofMatrix.symm M := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects subtraction. -/
@[simp]
lemma ofMatrix_symm_sub [Sub A] (M N : CStarMatrix n n A) :
    ofMatrix.symm (M - N) = ofMatrix.symm M - ofMatrix.symm N := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects scalar multiplication. -/
@[simp]
lemma ofMatrix_symm_smul {m : Type*} [SMul R A] (r : R) (M : CStarMatrix m n A) :
    ofMatrix.symm (r • M) = r • ofMatrix.symm M := (rfl)

/-- Reading the entrywise nonunital star-algebra homomorphism as an ordinary matrix applies
its underlying star-ring homomorphism to each entry. -/
@[simp↓]
lemma ofMatrix_symm_mapₙₐ {B : Type*} [Fintype n] [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
    [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
    (f : A →⋆ₙₐ[R] B) (M : CStarMatrix n n A) :
    ofMatrix.symm (mapₙₐ f M) = (ofMatrix.symm M).map (NonUnitalStarRingHom.ofClass f) :=
  (rfl)

/-- {name}`CStarMatrix.ofMatrixₗ` is {name}`CStarMatrix.ofMatrix`. -/
@[simp]
lemma ofMatrixₗ_apply {m : Type*} [AddCommMonoid A] [Semiring R] [Module R A]
    (M : Matrix m n A) : ofMatrixₗ (R := R) M = ofMatrix M := (rfl)

/-- The inverse of {name}`CStarMatrix.ofMatrixₗ` is the inverse of {name}`CStarMatrix.ofMatrix`. -/
@[simp]
lemma ofMatrixₗ_symm_apply {m : Type*} [AddCommMonoid A] [Semiring R] [Module R A]
    (M : CStarMatrix m n A) : (ofMatrixₗ (R := R)).symm M = ofMatrix.symm M := (rfl)

/-- Reading a finite sum of C⋆-matrices as an ordinary matrix distributes over the sum. -/
@[simp]
lemma ofMatrix_symm_sum {m α : Type*} [AddCommMonoid A] (s : Finset α)
    (f : α → CStarMatrix m n A) :
    ofMatrix.symm (∑ x ∈ s, f x) = ∑ x ∈ s, ofMatrix.symm (f x) := by
  simpa only [ofMatrixₗ_symm_apply] using map_sum (ofMatrixₗ (R := ℕ)).symm f s

/-- Rectangular matrix multiplication is associative. -/
lemma mul_assoc_rectangular {m k l : Type*} [Fintype n] [Fintype k] [NonUnitalSemiring A]
    (M : CStarMatrix m n A) (N : CStarMatrix n k A) (P : CStarMatrix k l A) :
    (M * N) * P = M * (N * P) := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_mul, Matrix.mul_assoc]

/-- Conjugate transpose reverses rectangular multiplication. -/
@[simp]
lemma conjTranspose_mul {m k : Type*} [Fintype n] [NonUnitalNonAssocSemiring A] [StarRing A]
    (M : CStarMatrix m n A) (N : CStarMatrix n k A) :
    (M * N).conjTranspose = N.conjTranspose * M.conjTranspose := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, Matrix.conjTranspose_mul]

/-- Conjugate transpose of rectangular matrices is involutive. -/
@[simp]
lemma conjTranspose_conjTranspose {m : Type*} [InvolutiveStar A] (M : CStarMatrix m n A) :
    M.conjTranspose.conjTranspose = M := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- A C⋆-matrix is a star projection exactly when the underlying matrix is. -/
@[simp]
lemma isStarProjection_ofMatrix_symm_iff [Fintype n] [NonUnitalSemiring A] [StarRing A]
    {M : CStarMatrix n n A} : IsStarProjection (ofMatrix.symm M) ↔ IsStarProjection M := by
  have h₁ : ofMatrix.symm M * ofMatrix.symm M = ofMatrix.symm M ↔ M * M = M := by
    rw [← ofMatrix_symm_mul, ofMatrix.symm.injective.eq_iff]
  have h₂ : star (ofMatrix.symm M) = ofMatrix.symm M ↔ star M = M := by
    rw [Matrix.star_eq_conjTranspose, ← ofMatrix_symm_star, ofMatrix.symm.injective.eq_iff]
  simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, h₁, h₂]

/-- A matrix is a star projection exactly when it is one as a C⋆-matrix. -/
@[simp]
lemma isStarProjection_ofMatrix_iff [Fintype n] [NonUnitalSemiring A] [StarRing A]
    {M : Matrix n n A} : IsStarProjection (ofMatrix M) ↔ IsStarProjection M := by
  rw [← isStarProjection_ofMatrix_symm_iff, Equiv.symm_apply_apply]

/-- An element {lean}`v` of {lean}`CStarMatrix n n A` with {lean}`star v * v = p` and
$`v v^\star = q` makes the underlying matrices of the projections {lean}`p` and {lean}`q` Murray–von
Neumann equivalent. -/
theorem isMurrayVonNeumannEquivalent_of_star_mul_self_eq [Fintype n] [NonUnitalSemiring A]
    [StarRing A] {p q v : CStarMatrix n n A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h₁ : star v * v = p) (h₂ : v * star v = q) :
    Matrix.IsMurrayVonNeumannEquivalent (ofMatrix.symm p) (ofMatrix.symm q) :=
  ⟨isStarProjection_ofMatrix_symm_iff.2 hp, isStarProjection_ofMatrix_symm_iff.2 hq,
    ofMatrix.symm v, by rw [← ofMatrix_symm_star, ← ofMatrix_symm_mul, h₁],
    by rw [← ofMatrix_symm_star, ← ofMatrix_symm_mul, h₂]⟩

/-- A matrix is self-adjoint exactly when it is self-adjoint as a C⋆-matrix. -/
@[simp]
lemma isSelfAdjoint_ofMatrix_iff [Star A] {M : Matrix n n A} :
    IsSelfAdjoint (ofMatrix M) ↔ IsSelfAdjoint M :=
  Iff.rfl

/-- A C⋆-matrix is self-adjoint exactly when the underlying matrix is. -/
@[simp]
lemma isSelfAdjoint_ofMatrix_symm_iff [Star A] {M : CStarMatrix n n A} :
    IsSelfAdjoint (ofMatrix.symm M) ↔ IsSelfAdjoint M :=
  Iff.rfl

/-- A matrix is unitary exactly when it is unitary as a C⋆-matrix. -/
@[simp]
lemma ofMatrix_mem_unitary_iff [Fintype n] [DecidableEq n] [Semiring A] [StarRing A]
    {M : Matrix n n A} : ofMatrix M ∈ unitary (CStarMatrix n n A) ↔ M ∈ unitary (Matrix n n A) :=
  Iff.rfl

/-- A C⋆-matrix is unitary exactly when the underlying matrix is. -/
@[simp]
lemma ofMatrix_symm_mem_unitary_iff [Fintype n] [DecidableEq n] [Semiring A] [StarRing A]
    {M : CStarMatrix n n A} :
    ofMatrix.symm M ∈ unitary (Matrix n n A) ↔ M ∈ unitary (CStarMatrix n n A) :=
  Iff.rfl

/-- Over a star-ordered ring with proper star, a rectangular matrix whose initial Gram matrix is
an idempotent {lean}`p` is supported on {lean}`p`. -/
lemma mul_eq_self_of_conjTranspose_mul_eq {m : Type*} [Fintype m] [Fintype n] [NonUnitalRing A]
    [StarRing A] [PartialOrder A] [StarOrderedRing A] [IsProperStar A] {p : CStarMatrix m m A}
    (v : CStarMatrix n m A) (hp : IsIdempotentElem p) (hv : v.conjTranspose * v = p) :
    v * p = v := by
  have hp' : IsIdempotentElem (v.conjTranspose * v) := by
    rw [hv]
    exact hp
  have hpM := congrArg ofMatrix.symm hp'.eq
  simp only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose] at hpM
  have h := Matrix.mul_conjTranspose_mul_self_of_isIdempotentElem (ofMatrix.symm v) hpM
  rw [← hv]
  apply ofMatrix.symm.injective
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, Matrix.mul_assoc] using h

/-- Entries of a finite sum of C⋆-matrices are the sums of the entries. -/
theorem sum_apply {m : Type*} [AddCommMonoid A] {ι : Type*} (s : Finset ι)
    (f : ι → CStarMatrix m n A) (i : m) (j : n) : (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j :=
  Matrix.sum_apply i j s f

/-- The entry of the $`1 \times 1` C⋆-matrix associated to {lean}`a`. -/
@[simp]
theorem toOneByOne_apply [Unique n] [Semiring R] [AddCommMonoid A] [Mul A] [Star A] [Module R A]
    (a : A) (i j : n) : toOneByOne n R A a i j = a :=
  rfl

/-- The entries of a reindexed C⋆-matrix. Mathlib's {name}`CStarMatrix.reindexₐ_apply` has
right-hand side {lean}`Matrix.reindex e e M i j` with {lean}`M` a {name}`CStarMatrix`, which is not
type-correct at instance transparency, so neither {tactic}`simp` nor {tactic}`rw` can continue from
it to {name}`Matrix.reindex_apply`; this states the entry directly, and {tactic}`simp` tries it
first. -/
@[simp high]
theorem reindexₐ_apply_apply {m : Type*} [Fintype m] [Fintype n] [Semiring R] [AddCommMonoid A]
    [Mul A] [Star A] [Module R A] (e : m ≃ n) (M : CStarMatrix m m A) (i j : n) :
    reindexₐ R A e M i j = M (e.symm i) (e.symm j) :=
  (rfl)

variable (R) in
/-- The transpose of C⋆-matrices, as a linear map. -/
def transposeₗ {m : Type*} [Semiring R] [AddCommMonoid A] [Module R A] :
    CStarMatrix m n A →ₗ[R] CStarMatrix n m A where
  toFun M := M.transpose
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem transposeₗ_apply {m : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (M : CStarMatrix m n A) : transposeₗ R M = M.transpose :=
  (rfl)

/-- Applying a map entrywise commutes with {name}`reindexₐ`. -/
theorem reindexₐ_map {m B : Type*} [Fintype m] [Fintype n] [Semiring R] [AddCommMonoid A] [Mul A]
    [Star A] [Module R A] [AddCommMonoid B] [Mul B] [Star B] [Module R B] (e : m ≃ n)
    (M : CStarMatrix m m A) (f : A → B) :
    reindexₐ R B e (M.map f) = (reindexₐ R A e M).map f :=
  (rfl)

/-- Applying the zero linear map to every entry gives the zero matrix. -/
@[simp]
theorem map_zero_linearMap {m B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (M : CStarMatrix m n A) : M.map ⇑(0 : A →ₗ[R] B) = 0 := by
  ext
  simp [zero_apply]

/-- Applying a sum of linear maps to every entry gives the sum of the entrywise images. -/
theorem map_add_linearMap {m B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (M : CStarMatrix m n A) (f g : A →ₗ[R] B) :
    M.map ⇑(f + g) = M.map f + M.map g := by
  ext
  simp [add_apply]

/-- Applying a scalar multiple of a linear map to every entry gives the scalar multiple of the
entrywise image. -/
theorem map_smul_linearMap {m B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (M : CStarMatrix m n A) (c : R) (f : A →ₗ[R] B) :
    M.map ⇑(c • f) = c • M.map f := by
  ext
  simp [smul_apply]

end Algebraic

section BlockDiagonal

variable {ι : Type*} [DecidableEq ι] {n : ι → Type*} [∀ i, Fintype (n i)]

section NonUnital

variable {R B : Type*} [Monoid R] [NonUnitalNonAssocSemiring B] [StarAddMonoid B]
  [DistribMulAction R B]

variable (R B) in
/-- The corner embedding $`x \mapsto \operatorname{diag}(0, \ldots, x, \ldots, 0)` of
{lean}`CStarMatrix (n i) (n i) B` as the {lean}`i`-th diagonal block of
{lean}`CStarMatrix (Σ i, n i) (Σ i, n i) B`, as a non-unital star algebra homomorphism. -/
def blockDiagonalSingle [Fintype ι] (i : ι) :
    CStarMatrix (n i) (n i) B →⋆ₙₐ[R] CStarMatrix (Σ i, n i) (Σ i, n i) B where
  toFun x := ofMatrix (Matrix.blockDiagonal' (Pi.single i (ofMatrix.symm x)))
  map_smul' c x := ofMatrix.symm.injective <| by
    simp [Pi.single_smul, Matrix.blockDiagonal'_smul]
  map_zero' := ofMatrix.symm.injective <| by simp
  map_add' x y := ofMatrix.symm.injective <| by simp [Pi.single_add, Matrix.blockDiagonal'_add]
  map_mul' x y := ofMatrix.symm.injective <| by
    simp only [Equiv.symm_apply_apply, ofMatrix_symm_mul, ← Matrix.blockDiagonal'_mul]
    exact congrArg _ (Pi.single_mul i _ _)
  map_star' x := ofMatrix.symm.injective <| by
    simp only [Equiv.symm_apply_apply, ofMatrix_symm_star, Matrix.blockDiagonal'_conjTranspose]
    congr 1
    ext j : 1
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The corner embedding places {lean}`x` as the block {lean}`i` of a block-diagonal matrix. -/
theorem blockDiagonalSingle_apply [Fintype ι] (i : ι) (x : CStarMatrix (n i) (n i) B) :
    blockDiagonalSingle R B i x =
      ofMatrix (Matrix.blockDiagonal' (Pi.single i (ofMatrix.symm x))) :=
  (rfl)

/-- The block {lean}`i` of the corner embedding at {lean}`i` is {lean}`x`. -/
@[simp]
theorem blockDiagonalSingle_apply_same [Fintype ι] (i : ι) (x : CStarMatrix (n i) (n i) B)
    (j k : n i) : blockDiagonalSingle R B i x ⟨i, j⟩ ⟨i, k⟩ = x j k := by
  simp [blockDiagonalSingle_apply, ofMatrix_apply, Matrix.blockDiagonal'_apply_eq]

/-- The corner embedding at {lean}`i` vanishes on the diagonal blocks $`j \ne i`. -/
@[simp]
theorem blockDiagonalSingle_apply_diag_of_ne [Fintype ι] {i j : ι} (h : j ≠ i)
    (x : CStarMatrix (n i) (n i) B) (p q : n j) :
    blockDiagonalSingle R B i x ⟨j, p⟩ ⟨j, q⟩ = 0 := by
  simp [blockDiagonalSingle_apply, ofMatrix_apply, Matrix.blockDiagonal'_apply_eq, h]

/-- The corner embedding vanishes off the diagonal blocks. -/
theorem blockDiagonalSingle_apply_ne [Fintype ι] (i : ι) (x : CStarMatrix (n i) (n i) B)
    {j j' : ι} (p : n j) (q : n j') (h : j ≠ j') :
    blockDiagonalSingle R B i x ⟨j, p⟩ ⟨j', q⟩ = 0 := by
  rw [blockDiagonalSingle_apply, ofMatrix_apply, Matrix.blockDiagonal'_apply_ne _ p q h]

/-- Corner embeddings at distinct blocks are orthogonal. -/
theorem blockDiagonalSingle_mul_of_ne [Fintype ι] {i j : ι} (h : i ≠ j)
    (x : CStarMatrix (n i) (n i) B) (y : CStarMatrix (n j) (n j) B) :
    blockDiagonalSingle R B i x * blockDiagonalSingle R B j y = 0 := by
  apply ofMatrix.symm.injective
  rw [blockDiagonalSingle_apply, blockDiagonalSingle_apply, ofMatrix_symm_mul, ofMatrix_symm_zero,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_zero]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk]

/-- A block-diagonal matrix is the sum of its corner embeddings. -/
theorem sum_blockDiagonalSingle [Fintype ι] (x : ∀ i, CStarMatrix (n i) (n i) B) :
    ∑ i, blockDiagonalSingle R B i (x i) =
      ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i)) := by
  rw [← Finset.univ_sum_single fun i => ofMatrix.symm (x i)]
  -- `ofMatrix` is the identity equivalence, so this is additivity of `Matrix.blockDiagonal'`.
  exact (map_sum (Matrix.blockDiagonal'AddMonoidHom n n B) _ _).symm

variable (R B) in
/-- The *block-diagonal embedding* $`x \mapsto \operatorname{diag}(x_i)` of
{lean}`Π i, CStarMatrix (n i) (n i) B` into {lean}`CStarMatrix (Σ i, n i) (Σ i, n i) B`, as a
non-unital star algebra homomorphism: the C⋆-matrix form of {name}`Matrix.blockDiagonal'RingHom`. -/
def blockDiagonalNonUnitalStarAlgHom [Fintype ι] :
    (Π i, CStarMatrix (n i) (n i) B) →⋆ₙₐ[R] CStarMatrix (Σ i, n i) (Σ i, n i) B where
  toFun x := ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i))
  -- each law is the corresponding law of `Matrix.blockDiagonal'`, applied blockwise
  map_smul' c x := ofMatrix.symm.injective <| by
    simp only [Pi.smul_apply, ofMatrix_symm_smul, Equiv.symm_apply_apply, MonoidHom.id_apply,
      ← Pi.smul_def, Matrix.blockDiagonal'_smul]
  map_zero' := ofMatrix.symm.injective <| by
    simp only [Pi.zero_apply, ofMatrix_symm_zero, Equiv.symm_apply_apply, ← Pi.zero_def,
      Matrix.blockDiagonal'_zero]
  map_add' x y := ofMatrix.symm.injective <| by
    simp only [Pi.add_apply, ofMatrix_symm_add, Equiv.symm_apply_apply, ← Pi.add_def,
      Matrix.blockDiagonal'_add]
  map_mul' x y := ofMatrix.symm.injective <| by
    simp only [Pi.mul_apply, ofMatrix_symm_mul, Equiv.symm_apply_apply, ← Pi.mul_def]
    -- `exact`, not `simp`: the blockwise products come from the rectangular `Matrix` product
    exact Matrix.blockDiagonal'_mul _ _
  map_star' x := ofMatrix.symm.injective <| by
    simp only [Pi.star_apply, ofMatrix_symm_star, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_conjTranspose]

/-- The block-diagonal embedding sends {lean}`x` to the block-diagonal matrix with blocks $`x_i`. -/
@[simp]
theorem blockDiagonalNonUnitalStarAlgHom_apply [Fintype ι] (x : Π i, CStarMatrix (n i) (n i) B) :
    blockDiagonalNonUnitalStarAlgHom R B x =
      ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i)) :=
  (rfl)

/-- The block-diagonal embedding is injective. -/
theorem blockDiagonalNonUnitalStarAlgHom_injective [Fintype ι] :
    Function.Injective (blockDiagonalNonUnitalStarAlgHom R B (n := n)) := fun _ _ h =>
  funext fun i => ofMatrix.symm.injective <|
    congrFun (Matrix.blockDiagonal'_injective (ofMatrix.injective h)) i

end NonUnital

/-- The identity matrix is the sum of the corner embeddings of the identity matrices. -/
theorem sum_blockDiagonalSingle_one [Fintype ι] [∀ i, DecidableEq (n i)] (R : Type*)
    {B : Type*} [Monoid R] [NonAssocSemiring B] [StarAddMonoid B] [DistribMulAction R B] :
    ∑ i, blockDiagonalSingle R B i (1 : CStarMatrix (n i) (n i) B) = 1 := by
  apply ofMatrix.symm.injective
  simp only [sum_blockDiagonalSingle, Equiv.symm_apply_apply, ofMatrix_symm_one]
  rw [← Pi.one_def, Matrix.blockDiagonal'_one]

end BlockDiagonal

/-- Square matrices over a simple ring form a simple ring: their two-sided ideals are the matrices
over the two-sided ideals of the coefficient ring. -/
instance instIsSimpleRing {n A : Type*} [Fintype n] [Nonempty n] [Ring A] [IsSimpleRing A] :
    IsSimpleRing (CStarMatrix n n A) :=
  inferInstanceAs (IsSimpleRing (Matrix n n A))

/-- A matrix space over a separable C⋆-algebra with finite index types is separable. -/
instance instSeparableSpace {m n A : Type*} [Finite m] [Finite n] [NonUnitalCStarAlgebra A]
    [TopologicalSpace.SeparableSpace A] :
    TopologicalSpace.SeparableSpace (CStarMatrix m n A) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (m → n → A))

variable {n A : Type*} [Fintype n] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! The real continuous functional calculus of the C⋆-algebra {forward_lean}`CStarMatrix n n A` is
not found by instance search, because the real scalar action on {forward_lean}`CStarMatrix n n A` is
the entrywise one rather than the restriction of the complex action through which the general
C⋆-algebra instances are stated. The two actions agree definitionally, so we register the instances
directly. -/

instance instNonUnitalContinuousFunctionalCalculusReal :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix n n A) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

instance instNonnegSpectrumClassReal : NonnegSpectrumClass ℝ (CStarMatrix n n A) :=
  inferInstance

/-- The diagonal matrix $`\operatorname{diag}(a, \ldots, a)` has norm at most $`\|a\|`. -/
theorem norm_diagonalNonUnitalStarAlgHom_le [DecidableEq n] (a : A) :
    ‖diagonalNonUnitalStarAlgHom ℂ n A a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ a

/-- The $`1 \times 1` C⋆-matrix associated to {lean}`a` has norm $`\|a\|`. -/
@[simp]
theorem norm_toOneByOne {ι : Type*} [Unique ι] (a : A) : ‖toOneByOne ι ℂ A a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (toOneByOne ι ℂ A) a

omit [PartialOrder A] [StarOrderedRing A] in
/-- Reindexing a square matrix does not change the norm of its entrywise image under a linear
map. -/
theorem norm_map_reindexₐ_linearMap {κ ι B : Type*} [Fintype κ] [Fintype ι]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : CStarMatrix κ κ A)
    (e : κ ≃ ι) (φ : A →ₗ[ℂ] B) : ‖(reindexₐ ℂ A e x).map φ‖ = ‖x.map φ‖ := by
  rw [← reindexₐ_map, StarAlgEquiv.norm_map]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The entrywise image of the $`1 \times 1` C⋆-matrix $`[a]` under a linear map {lean}`φ` has norm
{lean}`‖φ a‖`. -/
@[simp]
theorem norm_map_toOneByOne_linearMap {ι B : Type*} [Unique ι] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (a : A) (φ : A →ₗ[ℂ] B) :
    ‖(toOneByOne ι ℂ A a).map φ‖ = ‖φ a‖ := by
  have hmap : (toOneByOne ι ℂ A a).map φ = toOneByOne ι ℂ B (φ a) := by
    ext
    simp
  rw [hmap, norm_toOneByOne]

open scoped ComplexOrder in
/-- The entrywise image of the scalar matrix {lean}`x` under $`z \mapsto z \cdot a` has norm at most
$`\|x\| \|a\|`. In matrices over the unitization of {lean}`A` it is the product of {lean}`x` and
$`\operatorname{diag}(a, \ldots, a)`, and the inclusion of {lean}`A` in its unitization is isometric
on matrices. -/
theorem norm_map_toSpanSingleton_le (a : A) (x : CStarMatrix n n ℂ) :
    ‖x.map (LinearMap.toSpanSingleton ℂ A a)‖ ≤ ‖x‖ * ‖a‖ := by
  classical
  let ι : A →⋆ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalStarAlgHom ℂ A
  let ιₙ := mapₙₐ (n := n) ι
  have hιₙ : Function.Injective ιₙ := map_injective Unitization.inr_injective
  let α := mapₙₐ (n := n) ((StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom)
  have hfac : ιₙ (x.map (LinearMap.toSpanSingleton ℂ A a)) =
      α x * diagonalNonUnitalStarAlgHom ℂ n _ (ι a) := by
    refine ext fun i j ↦ ?_
    simp [ιₙ, α, ι, mul_apply, Unitization.algebraMap_eq_inl, Unitization.inl_mul_inr,
      Unitization.inr_smul]
  rw [← NonUnitalStarAlgHom.norm_map ιₙ hιₙ, hfac]
  refine (norm_mul_le _ _).trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le α x) ?_
    (norm_nonneg _) (norm_nonneg _))
  exact (norm_diagonalNonUnitalStarAlgHom_le _).trans (Unitization.norm_inr a).le

section DiagonalNorm

open WithCStarModule CStarModule

variable {n A : Type*} [Fintype n] [DecidableEq n] [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A]

/-- A diagonal matrix over a C⋆-algebra has norm the largest norm of its diagonal entries: the
diagonal matrices form a copy of $`A^n` with the sup norm. -/
theorem norm_ofMatrix_diagonal (d : n → A) : ‖ofMatrix (diagonal d)‖ = ‖d‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [norm_def]
    refine (toCLM (ofMatrix (diagonal d))).opNorm_le_bound (norm_nonneg d) fun v => ?_
    have hv : toCLM (ofMatrix (diagonal d)) v = (equiv A (n → A)).symm fun j => v j * d j := by
      simp [toCLM_apply_eq_sum, diagonal_apply]
    rw [hv, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq A (x := v),
      norm_sq_eq A (x := (equiv A (n → A)).symm _), pi_inner, pi_inner]
    simp only [equiv_symm_pi_apply, inner_def]
    -- Each term `vⱼ dⱼ (vⱼ dⱼ)⋆` is the conjugate of `dⱼ dⱼ⋆ ≤ ‖d‖²` by `vⱼ`.
    calc ‖∑ j, v j * d j * star (v j * d j)‖ ≤ ‖∑ j, ‖d‖ ^ 2 • (v j * star (v j))‖ := by
          refine CStarAlgebra.norm_le_norm_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_)
            (Finset.sum_nonneg fun j _ => mul_star_self_nonneg _)
          calc v j * d j * star (v j * d j) = v j * (d j * star (d j)) * star (v j) := by
                simp [star_mul, mul_assoc]
            _ ≤ ‖d j * star (d j)‖ • (v j * star (v j)) :=
                CStarAlgebra.star_right_conjugate_le_norm_smul _ _
            _ ≤ ‖d‖ ^ 2 • (v j * star (v j)) := by
                refine smul_le_smul_of_nonneg_right ?_ (mul_star_self_nonneg _)
                rw [CStarRing.norm_self_mul_star, ← sq]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d j) 2
      _ = ‖d‖ ^ 2 * ‖∑ j, v j * star (v j)‖ := by
          rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (by positivity)]
  · simpa using norm_entry_le_norm (M := ofMatrix (diagonal d)) (i := i) (j := i)

/-- A $`2 \times 2` diagonal matrix $`\operatorname{diag}(a, b)` over a C⋆-algebra has norm
$`\max \|a\| \|b\|`. -/
theorem norm_ofMatrix_diagonal_fin_two (a b : A) :
    ‖ofMatrix (diagonal ![a, b])‖ = max ‖a‖ ‖b‖ := by
  rw [norm_ofMatrix_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (max_le (norm_le_pi_norm ![a, b] 0) (norm_le_pi_norm ![a, b] 1))
  fin_cases i <;> simp

/-- A block-diagonal matrix over a C⋆-algebra has norm the largest norm of its diagonal blocks:
$`\|\operatorname{diag}(x_i)\| = \max_i \|x_i\|`, the sup norm of {lean}`x`, since the
block-diagonal embedding is an injective star homomorphism of C⋆-algebras. -/
theorem norm_ofMatrix_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] (x : Π i, CStarMatrix (n i) (n i) A) :
    ‖ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i))‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map _ (blockDiagonalNonUnitalStarAlgHom_injective (R := ℂ) (B := A)) x

end DiagonalNorm

/-- The inverse of {name}`CStarMatrix.ofMatrixL` agrees with {lean}`CStarMatrix.ofMatrix.symm`. -/
@[simp]
lemma ofMatrixL_symm_apply {m n A : Type*} [NonUnitalCStarAlgebra A] (M : CStarMatrix m n A) :
    ofMatrixL.symm M = ofMatrix.symm M :=
  ofMatrixL.symm_apply_eq.mpr <| by rw [← ofMatrix_eq_ofMatrixL, Equiv.apply_symm_apply]

/-- The matrix trace on {lean}`CStarMatrix n n A` is invariant under unitary conjugation. -/
theorem trace_ofMatrix_symm_unitary_conj {n A : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring A] [StarRing A] {u : CStarMatrix n n A}
    (hu : u ∈ unitary (CStarMatrix n n A)) (x : CStarMatrix n n A) :
    Matrix.trace (ofMatrix.symm (u * x * star u)) = Matrix.trace (ofMatrix.symm x) := by
  rw [ofMatrix_symm_mul, ofMatrix_symm_mul, ofMatrix_symm_star, Matrix.trace_mul_cycle,
    ← ofMatrix_symm_star, ← ofMatrix_symm_mul, Unitary.star_mul_self_of_mem hu,
    ofMatrix_symm_one, Matrix.one_mul]

/-- The matrix trace {lean}`fun x : CStarMatrix n n A ↦ Matrix.trace (ofMatrix.symm x)` on
{lean}`CStarMatrix n n A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_trace_ofMatrix_symm {n A : Type*} [Fintype n] [NonUnitalCStarAlgebra A] :
    Continuous fun x : CStarMatrix n n A ↦ Matrix.trace (ofMatrix.symm x) := by
  simpa only [← ofMatrixL_symm_apply] using ofMatrixL.symm.continuous.matrix_trace

end CStarMatrix

namespace Matrix.GeneralLinearGroup

variable {n A : Type*} [Fintype n] [DecidableEq n] [CStarAlgebra A]

/-- Invertible matrices over a unital C⋆-algebra {lean}`A` are the invertible elements of the
C⋆-algebra {lean}`CStarMatrix n n A`, as an isomorphism of topological groups. -/
noncomputable def toCStarMatrixUnits : GL n A ≃ₜ* (CStarMatrix n n A)ˣ :=
  Units.mapContinuousMulEquiv
    { CStarMatrix.ofMatrixRingEquiv.toMulEquiv with
      continuous_toFun := CStarMatrix.ofMatrixL.continuous
      continuous_invFun := CStarMatrix.ofMatrixL.symm.continuous }

@[simp]
theorem coe_toCStarMatrixUnits (u : GL n A) :
    (toCStarMatrixUnits u : CStarMatrix n n A) = CStarMatrix.ofMatrix (u : Matrix n n A) :=
  (rfl)

@[simp]
theorem coe_toCStarMatrixUnits_symm (u : (CStarMatrix n n A)ˣ) :
    (toCStarMatrixUnits.symm u : Matrix n n A) =
      CStarMatrix.ofMatrix.symm (u : CStarMatrix n n A) :=
  (rfl)

end Matrix.GeneralLinearGroup

namespace Matrix

variable {n A : Type*} [Fintype n] [DecidableEq n] [CStarAlgebra A]

/-- Unitary matrices over a unital C⋆-algebra {lean}`A` are the unitaries of the C⋆-algebra
{lean}`CStarMatrix n n A`, as a homeomorphism. -/
noncomputable def toCStarMatrixUnitary : unitary (Matrix n n A) ≃ₜ unitary (CStarMatrix n n A) where
  toFun w := ⟨CStarMatrix.ofMatrix w, CStarMatrix.ofMatrix_mem_unitary_iff.2 w.prop⟩
  invFun w := ⟨CStarMatrix.ofMatrix.symm w, CStarMatrix.ofMatrix_symm_mem_unitary_iff.2 w.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (CStarMatrix.ofMatrixL.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (CStarMatrix.ofMatrixL.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The C⋆-matrix underlying the image of a unitary matrix is the matrix itself. -/
@[simp]
theorem coe_toCStarMatrixUnitary (w : unitary (Matrix n n A)) :
    (toCStarMatrixUnitary w : CStarMatrix n n A) = CStarMatrix.ofMatrix (w : Matrix n n A) :=
  (rfl)

/-- The matrix underlying the preimage of a unitary C⋆-matrix is the C⋆-matrix itself. -/
@[simp]
theorem coe_toCStarMatrixUnitary_symm (w : unitary (CStarMatrix n n A)) :
    (toCStarMatrixUnitary.symm w : Matrix n n A) =
      CStarMatrix.ofMatrix.symm (w : CStarMatrix n n A) :=
  (rfl)

end Matrix
