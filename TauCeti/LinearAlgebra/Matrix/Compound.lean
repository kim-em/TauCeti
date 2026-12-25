/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.Order.Hom.PowersetCard

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.Order.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compound matrices and higher adjugates

For a matrix $`A` of type {forward_lean (ns := Matrix)}`Matrix ι κ R` over a commutative ring $`R`
with linearly ordered row and column index types, the $`r`-th compound matrix
{forward}`Matrix.compound` $`A` $`r` is indexed by $`r`-element subsets $`S` in
{forward_lean (ns := Matrix)}`Set.powersetCard ι r` and $`T` in
{forward_lean (ns := Matrix)}`Set.powersetCard κ r`, with $`(S, T)`-entry the $`r \times r` minor on
the rows $`S` and columns $`T` listed in increasing order via the inverse of
{name}`Set.powersetCard.ofFinEmbEquiv`. When $`\iota` and $`\kappa` are finite,
{forward}`Matrix.compound` $`A` $`r` is the matrix of the exterior-power map
{name}`exteriorPower.map` $`r` applied to {name}`Matrix.toLin'` $`A`, in the exterior-power bases
associated to the standard bases.

For a square matrix $`A` of type {forward_lean (ns := Matrix)}`Matrix ι ι R` on a finite linearly
ordered index type $`\iota`, the $`r`-th higher adjugate {forward}`Matrix.higherAdjugate` $`A` $`r`
has $`(T, S)`-entry equal to the signed complementary $`(\#\iota - r) \times (\#\iota - r)` minor
$`(\operatorname{sign}(S) \cdot \operatorname{sign}(T)) \cdot \det A[S^c, T^c]`. Over
{forward_lean}`ι = Fin m`, the sign $`\operatorname{sign}(S) \cdot \operatorname{sign}(T)` is
{forward_lean}`(-1) ^ (∑ i ∈ S, i + ∑ j ∈ T, j)`. Generalised Laplace expansion yields higher
Cramer's rule
$`\operatorname{compound}_r(A) \cdot \operatorname{higherAdjugate}_r(A) = \det(A) \cdot 1` (and
$`\operatorname{higherAdjugate}_r(A) \cdot \operatorname{compound}_r(A) = \det(A) \cdot 1`), showing
that for any endomorphism $`\varphi` of a finite free module $`F`, the determinant
{name}`LinearMap.det` of $`\varphi` multiplies $`{\bigwedge}_R^r F` into
the range {name}`LinearMap.range` of {name}`exteriorPower.map` $`r` $`\varphi` to control
exterior-power cokernels via Fitting ideals.

## Main definitions

* {forward}`Matrix.compound`: the $`r`-th compound matrix of $`A`, indexed by $`r`-subsets of the
  row and column index types.
* {forward}`Matrix.higherAdjugate`: the $`r`-th higher adjugate of a square matrix $`A` on a finite
  linearly ordered index type.

## Main results

* {forward}`Module.Basis.toMatrix_exteriorPower_map_eq_compound` and
  {forward}`Matrix.toMatrix_exteriorPower_map_toLin'`: {forward}`Matrix.compound` $`A` $`r`
  represents {name}`exteriorPower.map` $`r` in the exterior-power bases.
* {forward}`Matrix.compound_mul`: the Cauchy–Binet formula
  $`\operatorname{compound}_r(AB) = \operatorname{compound}_r(A) \cdot \operatorname{compound}_r(B)`,
  from {name}`Matrix.det_submatrix_mul_eq_sum`.
* {forward}`Matrix.compound_zero`, {forward}`Matrix.compound_one`,
  {forward}`Matrix.compound_diagonal`, {forward}`Matrix.compound_zero_right`,
  {forward}`Matrix.compound_ofSingleton`, {forward}`Matrix.compound_two_eq_pairMinor`,
  {forward}`Matrix.compound_card`: the zero, unit, and diagonal rules and the cases
  $`r = 0, 1, 2, \#\iota`.
* {forward}`Matrix.trace_compound`: the trace of the $`r`-th compound matrix is the sum of the
  $`r \times r` principal minors.
* {forward}`Matrix.sum_sign_compound_mul_compound_compl`,
  {forward}`Matrix.sum_compound_mul_compound_compl`,
  {forward}`Matrix.det_eq_sum_compound_mul_compound_compl`,
  {forward}`Matrix.sum_compound_mul_compound_compl_eq_zero`: the generalised Laplace expansion along
  an $`r`-element set of rows.
* {forward}`Matrix.compound_mul_higherAdjugate`, {forward}`Matrix.higherAdjugate_mul_compound`,
  {forward}`Matrix.higherAdjugate_eq_det_smul_compound_inv`, and
  {forward}`Matrix.compound_compl_eq_det_mul_compound_inv_transpose`: higher Cramer's rule and
  Jacobi's complementary minor identity for invertible matrices.
* {forward}`Matrix.compound_mul_revPerm_eq_sign_mul_topBlock`: right-multiplying by the
  order-reversing permutation matrix moves the initial $`r`-block to the complementary top block up
  to a sign.
* {forward}`Matrix.higherAdjugate_zero`, {forward}`Matrix.higherAdjugate_one`,
  {forward}`Matrix.higherAdjugate_diagonal`, {forward}`Matrix.higherAdjugate_smul`, and
  {forward}`Matrix.higherAdjugate_mul_distrib`: zero, unit, diagonal, scalar, and multiplicative
  laws for {forward}`Matrix.higherAdjugate`.
* {forward}`Matrix.submatrix_higherAdjugate_ofSingleton`,
  {forward}`Matrix.reindex_ofSingleton_symm_higherAdjugate`, and
  {forward}`Matrix.higherAdjugate_ofSingleton`: for $`r = 1`, the higher adjugate agrees with
  {name}`Matrix.adjugate` on any finite linearly ordered index type.
* {forward}`LinearMap.det_smul_mem_range_exteriorPower_map`: for an endomorphism $`\varphi` of a
  finite free module $`F`, the determinant {name}`LinearMap.det` of $`\varphi` multiplies
  $`{\bigwedge}_R^r F` into the range ({name}`LinearMap.range`) of {name}`exteriorPower.map` applied
  to $`r` and $`\varphi`.

## Implementation notes

{forward}`Matrix.higherAdjugate` is defined for any finite linearly ordered index type $`\iota` and
any $`r : \mathbb{N}`, without a cardinality side-condition $`r \le \operatorname{card}(\iota)`:
every element $`S` in {forward_lean (ns := Matrix)}`Set.powersetCard ι r` carries the bound
$`r \le \operatorname{card}(\iota)` ({name}`Set.powersetCard.sub_add_eq_card`), while for
$`r > \operatorname{card}(\iota)` the index type is empty and the identity
$`\operatorname{compound}_r(A) \cdot \operatorname{higherAdjugate}_r(A) = \det(A) \cdot 1` holds
unconditionally.

## References

* N. Bourbaki, _Algebra I, Chapters 1–3_, Chapter III, §8.
* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023), Lemma 3.9.
-/

public section

open Set.powersetCard

namespace Matrix

variable {R : Type*} [CommRing R]

section Compound

variable {ι κ ν : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder ν]

/-- *The {lean}`r`-th compound matrix* of {lean}`A : Matrix ι κ R`, indexed by {lean}`r`-subsets of
{lean}`ι` and {lean}`κ`, whose $`(S, T)`-entry is the $`r \times r` minor of {lean}`A` on the rows
$`S` and columns $`T` listed in increasing order. -/
noncomputable def compound (A : Matrix ι κ R) (r : ℕ) :
    Matrix (Set.powersetCard ι r) (Set.powersetCard κ r) R :=
  Matrix.of fun S T ↦
    (A.submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm T)).det

/-- The $`(S, T)`-entry of {lean}`A.compound r` is the $`r \times r` minor on the increasing
enumerations of {lean}`S` and {lean}`T`. -/
theorem compound_apply (A : Matrix ι κ R) (r : ℕ)
    (S : Set.powersetCard ι r) (T : Set.powersetCard κ r) :
    A.compound r S T = (A.submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm T)).det := by
  rfl

/-- Compound matrices commute with transposition. -/
theorem compound_transpose (A : Matrix ι κ R) (r : ℕ) :
    (A.compound r)ᵀ = Aᵀ.compound r := by
  ext T S
  rw [transpose_apply, compound_apply, compound_apply, ← det_transpose, transpose_submatrix]

/-- Compound matrices commute with ring homomorphisms. -/
theorem compound_map {R' : Type*} [CommRing R'] (φ : R →+* R') (A : Matrix ι κ R) (r : ℕ) :
    (A.map φ).compound r = (A.compound r).map φ := by
  ext S T
  rw [compound_apply, map_apply, compound_apply, ← RingHom.map_det_submatrix]

/-- Compound matrices commute with conjugate transposition. -/
@[simp] theorem compound_conjTranspose [StarRing R] (A : Matrix ι κ R) (r : ℕ) :
    Aᴴ.compound r = (A.compound r)ᴴ := by
  ext S T
  rw [compound_apply, conjTranspose_apply, compound_apply, ← det_conjTranspose,
    conjTranspose_submatrix]

/-- Submatrices along order embeddings commute with {name}`Matrix.compound`. -/
@[simp]
theorem compound_submatrix_orderEmbedding {ι' κ' : Type*} [LinearOrder ι'] [LinearOrder κ']
    (e : ι' ↪o ι) (f : κ' ↪o κ) (A : Matrix ι κ R) (r : ℕ) :
    (A.submatrix e f).compound r =
      (A.compound r).submatrix (Set.powersetCard.map r e.toEmbedding)
        (Set.powersetCard.map r f.toEmbedding) := by
  ext S T
  simp [compound_apply, submatrix_submatrix, Function.comp_def]

/-- Submatrices along order isomorphisms commute with {name}`Matrix.compound`. -/
@[simp]
theorem compound_submatrix_orderIso {ι' κ' : Type*} [LinearOrder ι'] [LinearOrder κ']
    (e : ι' ≃o ι) (f : κ' ≃o κ) (A : Matrix ι κ R) (r : ℕ) :
    (A.submatrix e f).compound r =
      (A.compound r).submatrix (Set.powersetCard.map r e.toEmbedding)
        (Set.powersetCard.map r f.toEmbedding) := by
  simpa only [OrderIso.coe_toOrderEmbedding, OrderIso.toOrderEmbedding_toEmbedding] using
    compound_submatrix_orderEmbedding e.toOrderEmbedding f.toOrderEmbedding A r

/-- Scaling a matrix by {lean}`c` scales its {lean}`r`-th compound matrix by $`c^r`. -/
@[simp]
theorem compound_smul (c : R) (A : Matrix ι κ R) (r : ℕ) :
    (c • A).compound r = c ^ r • A.compound r := by
  ext S T
  simp [compound_apply, submatrix_smul]

/-- *The Cauchy–Binet formula in compound-matrix form*: the {lean}`r`-th compound of a product is
the product of the {lean}`r`-th compounds. -/
theorem compound_mul [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ν R) (r : ℕ) :
    (A * B).compound r = A.compound r * B.compound r := by
  ext S U
  simp only [compound_apply, det_submatrix_mul_eq_sum, Matrix.mul_apply]

/-- *The Cauchy–Binet formula for Plücker coordinates*: applying a matrix {lean}`A` to each vector
of a family of {lean}`p` vectors multiplies its Plücker coordinates by the {lean}`p`-th compound
matrix of {lean}`A`. -/
theorem compound_mulVec_plucker [Fintype κ] {p : ℕ} (A : Matrix ι κ R) (x : Fin p → κ → R) :
    A.compound p *ᵥ TauCeti.plucker x = TauCeti.plucker fun i ↦ A *ᵥ x i := by
  ext S
  -- The family `A x` restricted to `S` is a minor of the product `x Aᵀ`.
  have hx : (Matrix.of fun i j ↦ (A *ᵥ x i) (ofFinEmbEquiv.symm S j)) =
      (Matrix.of x * Aᵀ).submatrix id (ofFinEmbEquiv.symm S) := by
    ext i j
    simp [mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  rw [TauCeti.plucker_apply, hx, det_submatrix_mul_eq_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [mul_comm, compound_apply, ← det_transpose (A.submatrix _ _), transpose_submatrix,
    TauCeti.plucker_apply]
  congr 2

/-- For $`r \ne 0`, the {lean}`r`-th compound of the zero matrix is $`0`. -/
@[simp]
theorem compound_zero {r : ℕ} (hr : r ≠ 0) : (0 : Matrix ι κ R).compound r = 0 := by
  ext S T
  have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  simp [compound_apply]

/-- The {lean}`r`-th compound of a diagonal matrix is diagonal with entries the products of
{lean}`d` over each {lean}`r`-subset. -/
@[simp]
theorem compound_diagonal (d : ι → R) (r : ℕ) :
    (diagonal d).compound r =
      diagonal fun S : Set.powersetCard ι r ↦ ∏ i ∈ (S : Finset ι), d i := by
  ext S T
  by_cases hST : S = T
  · subst hST
    simp [compound_apply, submatrix_diagonal d _ (ofFinEmbEquiv.symm S).injective]
  · simp only [compound_apply, diagonal_apply_ne _ hST]
    -- Since `S ≠ T` have the same cardinality, some element of `S` does not belong to `T`,
    -- giving a zero row of the submatrix of `diagonal d`.
    obtain ⟨x, hxS, hxT⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne S T).mp hST
    obtain ⟨a, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hxS
    refine det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    have hne : ofFinEmbEquiv.symm S a ≠ ofFinEmbEquiv.symm T b := fun heq ↦
      hxT ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨b, heq.symm⟩)
    simp [diagonal_apply_ne _ hne]

/-- The {lean}`r`-th compound of the identity matrix is the identity matrix. -/
@[simp]
theorem compound_one (r : ℕ) : (1 : Matrix ι ι R).compound r = 1 := by
  rw [← diagonal_one, compound_diagonal]
  simp

/-- The compound of a unitary matrix is unitary. -/
theorem compound_mem_unitaryGroup [StarRing R] [Fintype ι] {A : Matrix ι ι R}
    (hA : A ∈ unitaryGroup ι R) (r : ℕ) : A.compound r ∈ unitaryGroup _ R := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← compound_conjTranspose, ← compound_mul]
  rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hA, compound_one]

/-- Compound matrices commute with matrix powers. -/
@[simp]
theorem compound_pow [Fintype ι] (A : Matrix ι ι R) (r k : ℕ) :
    (A ^ k).compound r = A.compound r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, compound_mul, ih, pow_succ]

/-- Every entry of the $`0`-th compound matrix is $`1`. -/
theorem compound_zero_right_apply (A : Matrix ι κ R)
    (S : Set.powersetCard ι 0) (T : Set.powersetCard κ 0) :
    A.compound 0 S T = 1 := by
  simp [compound_apply]

/-- The $`0`-th compound of a square matrix is $`1`. -/
@[simp]
theorem compound_zero_right (A : Matrix ι ι R) : A.compound 0 = 1 := by
  ext S T
  obtain rfl : S = T := Subsingleton.elim S T
  rw [compound_zero_right_apply, one_apply_eq]

/-- The first compound matrix evaluates on singletons $`\{i\}` and $`\{k\}` to {lean}`A i k`. -/
@[simp]
theorem compound_ofSingleton (A : Matrix ι κ R) (i : ι) (k : κ) :
    A.compound 1 (ofSingleton i) (ofSingleton k) = A i k := by
  simp [compound_apply]

/-- Pulling back the first compound matrix along {name}`Set.powersetCard.ofSingleton` recovers
{lean}`A`. -/
@[simp]
theorem submatrix_compound_ofSingleton (A : Matrix ι κ R) :
    (A.compound 1).submatrix ofSingleton ofSingleton = A := by
  ext i k
  simp

/-- Reindexing the first compound matrix along {lean}`Set.powersetCard.ofSingleton.symm` recovers
{lean}`A`. -/
theorem reindex_ofSingleton_symm_compound (A : Matrix ι κ R) :
    Matrix.reindex ofSingleton.symm ofSingleton.symm (A.compound 1) = A := by
  simp

/-- The second compound matrix evaluates on $`\{i, j\}` ($`i < j`) and $`\{k, l\}` ($`k < l`) to
{lean}`Matrix.pairMinor A (i, j) (k, l)`. -/
theorem compound_two_eq_pairMinor (A : Matrix ι κ R)
    {S : Set.powersetCard ι 2} {T : Set.powersetCard κ 2} {i j : ι} {k l : κ}
    (hij : i < j) (hkl : k < l) (hS : S.val = {i, j}) (hT : T.val = {k, l}) :
    A.compound 2 S T = A.pairMinor (i, j) (k, l) := by
  rw [compound_apply, coe_ofFinEmbEquiv_symm_pair hij hS, coe_ofFinEmbEquiv_symm_pair hkl hT,
    det_fin_two, pairMinor_eq]
  simp

/-- On a square matrix indexed by a finite type {lean}`ι`, the top compound
{lean}`A.compound (Fintype.card ι)` has sole entry {lean}`A.det`. -/
theorem compound_card_apply [Fintype ι] (A : Matrix ι ι R)
    (S T : Set.powersetCard ι (Fintype.card ι)) :
    A.compound (Fintype.card ι) S T = A.det := by
  obtain rfl : S = T := Subsingleton.elim S T
  have hbij : Function.Bijective (ofFinEmbEquiv.symm S) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(ofFinEmbEquiv.symm S).injective, Fintype.card_fin _⟩
  exact det_submatrix_equiv_self (Equiv.ofBijective _ hbij) A

/-- On a square matrix indexed by a finite type {lean}`ι`, the top compound
{lean}`A.compound (Fintype.card ι)` is $`\det(A) \cdot 1`. -/
@[simp]
theorem compound_card [Fintype ι] (A : Matrix ι ι R) :
    A.compound (Fintype.card ι) = A.det • 1 := by
  ext S T
  obtain rfl : S = T := Subsingleton.elim S T
  simp [compound_card_apply]

/-- When {lean}`d = Fintype.card ι`, every entry of {lean}`A.compound d` equals {lean}`A.det`. -/
theorem compound_eq_det_of_card_eq [Fintype ι] {d : ℕ} (hd : d = Fintype.card ι)
    (A : Matrix ι ι R) (S T : Set.powersetCard ι d) :
    A.compound d S T = A.det := by
  subst hd
  exact compound_card_apply A S T

/-- When {lean}`d = Fintype.card ι`, {lean}`A.compound d = A.det • 1`. -/
theorem compound_eq_det_smul_one_of_card_eq [Fintype ι] {d : ℕ} (hd : d = Fintype.card ι)
    (A : Matrix ι ι R) :
    A.compound d = A.det • 1 := by
  subst hd
  exact compound_card A

/-- On {lean}`Fin m`, the {lean}`m`-th compound matrix has sole entry {lean}`A.det`. -/
theorem compound_self_fin_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (S T : Set.powersetCard (Fin m) m) :
    A.compound m S T = A.det :=
  compound_eq_det_of_card_eq (Fintype.card_fin m).symm A S T

/-- On {lean}`Fin m`, the {lean}`m`-th compound matrix is $`\det(A) \cdot 1`. -/
@[simp]
theorem compound_self_fin {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    A.compound m = A.det • 1 :=
  compound_eq_det_smul_one_of_card_eq (Fintype.card_fin m).symm A

/-- *The trace of a compound matrix* is the sum of the principal minors of the same size. -/
theorem trace_compound [Fintype ι] (A : Matrix ι ι R) (r : ℕ) :
    (A.compound r).trace = ∑ s ∈ Finset.univ.powersetCard r,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [trace, Finset.sum_subtype (Finset.univ.powersetCard r)
    (p := (· ∈ Set.powersetCard ι r)) (by simp [Set.powersetCard])]
  refine Fintype.sum_congr _ _ fun S ↦ ?_
  -- the increasing enumeration of `S` is the inclusion of `S` after an order isomorphism
  rw [diag_apply, compound_apply, ofFinEmbEquiv_symm_apply,
    ← det_submatrix_equiv_self (S.val.orderIsoOfFin S.prop).toEquiv, submatrix_submatrix]
  exact congrArg (fun g ↦ (A.submatrix g g).det)
    (funext fun a ↦ (Finset.coe_orderIsoOfFin_apply S.val S.prop a).symm)

-- Check: `C_1(A)_{{i},{k}} = A i k` for a `2 × 3` matrix.
example (A : Matrix (Fin 2) (Fin 3) R) (i : Fin 2) (k : Fin 3) :
    A.compound 1 (ofSingleton i) (ofSingleton k) = A i k :=
  A.compound_ofSingleton i k

-- Check: `C_2` of `!![a, b; c, d]` has sole entry `a * d - b * c`.
example (a b c d : R) (S T : Set.powersetCard (Fin 2) 2) :
    (!![a, b; c, d]).compound 2 S T = a * d - b * c := by
  rw [compound_self_fin_apply, det_fin_two_of]

-- Check: for `r` larger than the number of rows, `Set.powersetCard (Fin 2) 3` is empty, so `C_3`
-- of a `2 × 3` matrix lives in a subsingleton matrix type.
example : IsEmpty (Set.powersetCard (Fin 2) 3) :=
  ⟨fun S ↦ Nat.not_succ_le_self 2 (Set.powersetCard.le_of_fin S)⟩

end Compound

end Matrix

namespace Module.Basis

/-- *Exterior-power maps have compound matrices*: the matrix of {lean}`exteriorPower.map r f` with
respect to {lean}`b.exteriorPower r` and {lean}`c.exteriorPower r` is the {lean}`r`-th compound of
the matrix of {lean}`f` with respect to {lean}`b` and {lean}`c`. -/
theorem toMatrix_exteriorPower_map_eq_compound {R M N ι κ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [LinearOrder ι] [Finite ι] [LinearOrder κ] [Fintype κ]
    (b : Module.Basis κ R M) (c : Module.Basis ι R N) (r : ℕ) (f : M →ₗ[R] N) :
    LinearMap.toMatrix (b.exteriorPower r) (c.exteriorPower r) (exteriorPower.map r f) =
      (LinearMap.toMatrix b c f).compound r := by
  ext S T
  rw [toMatrix_exteriorPower_map, Matrix.compound_apply, ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp

end Module.Basis

namespace Matrix

variable {R : Type*} [CommRing R]

/-- For {lean}`A : Matrix ι κ R`, the exterior-power map {lean}`exteriorPower.map r A.toLin'` has
matrix {lean}`A.compound r` in the exterior-power bases of the standard bases. -/
theorem toMatrix_exteriorPower_map_toLin' {ι κ : Type*} [LinearOrder ι] [Finite ι]
    [LinearOrder κ] [Fintype κ] (A : Matrix ι κ R) (r : ℕ) :
    LinearMap.toMatrix ((Pi.basisFun R κ).exteriorPower r) ((Pi.basisFun R ι).exteriorPower r)
        (exteriorPower.map r A.toLin') =
      A.compound r := by
  rw [Module.Basis.toMatrix_exteriorPower_map_eq_compound, ← toLin_eq_toLin',
    LinearMap.toMatrix_toLin]

section LaplaceAndHigherAdjugate

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Expanding {lean}`exteriorPower.map d Aᵀ.toLin'` on the standard exterior-power basis vector at
{lean}`X` produces the {lean}`X`-th row of {lean}`A.compound d`. -/
private theorem exteriorPower_map_toLin'_transpose_apply (A : Matrix ι ι R) {d : ℕ}
    (X : Set.powersetCard ι d) :
    exteriorPower.map d Aᵀ.toLin' ((Pi.basisFun R ι).exteriorPower d X) =
      ∑ Y : Set.powersetCard ι d, A.compound d X Y • (Pi.basisFun R ι).exteriorPower d Y := by
  let b := Pi.basisFun R ι
  conv_lhs => rw [← (b.exteriorPower d).sum_repr (exteriorPower.map d Aᵀ.toLin' _)]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  have hmat := congr_fun (congr_fun (toMatrix_exteriorPower_map_toLin' Aᵀ d) Y) X
  rw [LinearMap.toMatrix_apply, ← compound_transpose, transpose_apply] at hmat
  rw [hmat]

/-- *Generalised Laplace expansion (general index form).* For a square matrix
{lean}`A : Matrix ι ι R` on a finite linearly ordered index type {lean}`ι`,
{lean}`k + r = Fintype.card ι`, and {lean}`r`-subsets $`S, S'` of {lean}`ι`, summing
$`(\operatorname{sign}(S') \cdot \operatorname{sign}(T)) \cdot (\det A[S, T] \cdot \det A[S'^c, T^c])`
over all {lean}`r`-subsets $`T` gives {lean}`A.det` when $`S = S'` and $`0` when $`S \ne S'`. -/
theorem sum_sign_compound_mul_compound_compl (A : Matrix ι ι R) {k r : ℕ}
    (hk : k + r = Fintype.card ι) (S S' : Set.powersetCard ι r) :
    ∑ T : Set.powersetCard ι r,
      (Set.powersetCard.sign S' * Set.powersetCard.sign T) •
        (A.compound r S T * A.compound k (compl hk S') (compl hk T)) =
      if S = S' then A.det else 0 := by
  nontriviality R
  let b := Pi.basisFun R ι
  have hcard : Module.finrank R (ι → R) = Fintype.card ι := Module.finrank_eq_card_basis b
  have hkl : r + k = Module.finrank R (ι → R) := by omega
  let vol := b.exteriorPowerFinrankEquiv
  let P := exteriorPower.wedgePairing vol hkl
  have hP (T : Set.powersetCard ι r) (U : Set.powersetCard ι k) :
      P (b.exteriorPower r T) (b.exteriorPower k U) =
        if U = compl hk T then Set.powersetCard.sign T • (1 : R) else 0 := by
    rw [exteriorPower.wedgePairing_exteriorPowerFinrankEquiv_apply b hkl T U]
    simp only [disjoint_comm.trans (Set.powersetCard.disjoint_iff_eq_compl hk)]
  have hlhs :
      P (exteriorPower.map r Aᵀ.toLin' (b.exteriorPower r S))
        (exteriorPower.map k Aᵀ.toLin' (b.exteriorPower k (compl hk S'))) =
        ∑ T : Set.powersetCard ι r,
          Set.powersetCard.sign T •
            (A.compound r S T * A.compound k (compl hk S') (compl hk T)) := by
    rw [exteriorPower_map_toLin'_transpose_apply, exteriorPower_map_toLin'_transpose_apply,
      map_sum P, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_sum (P _), Finset.sum_eq_single (compl hk T)]
    · rw [map_smul, map_smul P, LinearMap.smul_apply, hP, ite_eq_left rfl]
      simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul, mul_one]
      ring
    · intro U _ hU
      rw [map_smul, map_smul P, LinearMap.smul_apply, hP, ite_eq_right hU, smul_zero, smul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hdet := LinearMap.congr_fun₂
    (exteriorPower.wedge_compr₂_compl₁₂_exteriorPower_map_eq_det_smul rfl hkl
      (vol : ⋀[R]^(Module.finrank R (ι → R)) (ι → R) →ₗ[R] R) Aᵀ.toLin')
    (b.exteriorPower r S) (b.exteriorPower k (compl hk S'))
  simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, Matrix.toLin'_apply',
    Matrix.det_mulVecLin,
    det_transpose] at hdet
  -- Multiply `hdet` by `sign S'`, cancelling `(sign S') ^ 2 = 1` on the diagonal.
  have hmul := congrArg (Set.powersetCard.sign S' • ·) (hlhs.symm.trans hdet)
  rw [Finset.smul_sum, smul_comm _ A.det, hP S (compl hk S')] at hmul
  simp only [smul_smul, (compl hk).injective.eq_iff, eq_comm (a := S')] at hmul
  split_ifs at hmul ⊢ with hSS'
  · subst hSS'
    simpa [smul_smul, Int.units_mul_self] using hmul
  · simpa using hmul

/-- *Generalised Laplace expansion.* For an $`m \times m` matrix {lean}`A` and {lean}`r`-subsets
$`S, S'` of {lean}`Fin m`, summing
$`(-1)^{\sum_{i \in S'} i + \sum_{j \in T} j} \cdot \det A[S, T] \cdot \det A[S'^c, T^c]` over all
{lean}`r`-subsets $`T` gives {lean}`A.det` when $`S = S'` and $`0` when $`S \ne S'`. -/
theorem sum_compound_mul_compound_compl {m k r : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (hk : k + r = Fintype.card (Fin m)) (S S' : Set.powersetCard (Fin m) r) :
    ∑ T : Set.powersetCard (Fin m) r,
      (-1 : R) ^ (∑ i ∈ (S' : Finset (Fin m)), (i : ℕ) + ∑ j ∈ (T : Finset (Fin m)), (j : ℕ)) *
        A.compound r S T * A.compound k (compl hk S') (compl hk T) =
      if S = S' then A.det else 0 := by
  rw [← sum_sign_compound_mul_compound_compl A hk S S']
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Set.powersetCard.sign_mul_sign_fin]
  simp [Units.smul_def, mul_assoc]

/-- *Generalised Laplace expansion along the rows {lean}`S`.* For an {lean}`r`-subset {lean}`S` of
{lean}`Fin m` and {lean}`k + r = Fintype.card (Fin m)`, {lean}`A.det` is the signed sum over
{lean}`r`-subsets $`T` of $`\det A[S, T] \cdot \det A[S^c, T^c]`. -/
theorem det_eq_sum_compound_mul_compound_compl {m k r : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (hk : k + r = Fintype.card (Fin m)) (S : Set.powersetCard (Fin m) r) :
    A.det =
      ∑ T : Set.powersetCard (Fin m) r,
        (-1 : R) ^ (∑ i ∈ (S : Finset (Fin m)), (i : ℕ) + ∑ j ∈ (T : Finset (Fin m)), (j : ℕ)) *
          A.compound r S T * A.compound k (compl hk S) (compl hk T) := by
  simpa using (sum_compound_mul_compound_compl A hk S S).symm

/-- *Off-diagonal generalised Laplace expansion.* For distinct {lean}`r`-subsets $`S \ne S'` of
{lean}`Fin m`, the signed sum of $`\det A[S, T] \cdot \det A[S'^c, T^c]` over {lean}`r`-subsets $`T`
vanishes. -/
theorem sum_compound_mul_compound_compl_eq_zero {m k r : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (hk : k + r = Fintype.card (Fin m)) {S S' : Set.powersetCard (Fin m) r} (hSS' : S ≠ S') :
    ∑ T : Set.powersetCard (Fin m) r,
      (-1 : R) ^ (∑ i ∈ (S' : Finset (Fin m)), (i : ℕ) + ∑ j ∈ (T : Finset (Fin m)), (j : ℕ)) *
        A.compound r S T * A.compound k (compl hk S') (compl hk T) = 0 := by
  simpa [hSS'] using sum_compound_mul_compound_compl A hk S S'

/-- *The {lean}`r`-th higher adjugate* of a square matrix {lean}`A : Matrix ι ι R` on a finite
linearly ordered index type {lean}`ι`. Its $`(T, S)`-entry is
$`(\operatorname{sign}(S) \cdot \operatorname{sign}(T)) \cdot \det A[S^c, T^c]`; over
{forward_lean}`ι = Fin m`, this is
$`(-1)^{\sum_{i \in S} i + \sum_{j \in T} j} \cdot \det A[S^c, T^c]`
({forward}`Matrix.higherAdjugate_fin_apply`). -/
noncomputable def higherAdjugate (A : Matrix ι ι R) (r : ℕ) :
    Matrix (Set.powersetCard ι r) (Set.powersetCard ι r) R :=
  Matrix.of fun T S ↦
    (Set.powersetCard.sign S * Set.powersetCard.sign T) •
      A.compound (Fintype.card ι - r)
        (compl (Set.powersetCard.sub_add_eq_card S) S)
        (compl (Set.powersetCard.sub_add_eq_card T) T)

/-- The $`(T, S)`-entry of {lean}`A.higherAdjugate r` written with any proof
{lean}`hk : k + r = Fintype.card ι`. -/
theorem higherAdjugate_apply_of_add_eq (A : Matrix ι ι R) {k r : ℕ}
    (hk : k + r = Fintype.card ι) (T S : Set.powersetCard ι r) :
    A.higherAdjugate r T S =
      (Set.powersetCard.sign S * Set.powersetCard.sign T) •
        A.compound k (compl hk S) (compl hk T) := by
  obtain rfl : k = Fintype.card ι - r := by omega
  rfl

/-- The $`(T, S)`-entry of {lean}`A.higherAdjugate r`. -/
theorem higherAdjugate_apply (A : Matrix ι ι R) (r : ℕ) (T S : Set.powersetCard ι r) :
    A.higherAdjugate r T S =
      (Set.powersetCard.sign S * Set.powersetCard.sign T) •
        A.compound (Fintype.card ι - r)
          (compl (Set.powersetCard.sub_add_eq_card S) S)
          (compl (Set.powersetCard.sub_add_eq_card T) T) := by
  rfl

/-- On {lean}`Fin m`, the $`(T, S)`-entry of {lean}`A.higherAdjugate r` is
$`(-1)^{\sum_{i \in S} i + \sum_{j \in T} j} \cdot \det A[S^c, T^c]`. -/
theorem higherAdjugate_fin_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (r : ℕ)
    (T S : Set.powersetCard (Fin m) r) :
    A.higherAdjugate r T S =
      (-1 : R) ^ (∑ i ∈ (S : Finset (Fin m)), (i : ℕ) + ∑ j ∈ (T : Finset (Fin m)), (j : ℕ)) *
        A.compound (m - r)
          (compl (Set.powersetCard.sub_add_eq_card_fin S) S)
          (compl (Set.powersetCard.sub_add_eq_card_fin T) T) := by
  rw [higherAdjugate_apply_of_add_eq A (Set.powersetCard.sub_add_eq_card_fin S) T S,
    Set.powersetCard.sign_mul_sign_fin]
  simp [Units.smul_def]

/-- Higher adjugates commute with transposition. -/
theorem higherAdjugate_transpose (A : Matrix ι ι R) (r : ℕ) :
    (A.higherAdjugate r)ᵀ = Aᵀ.higherAdjugate r := by
  ext S T
  rw [transpose_apply, higherAdjugate_apply, higherAdjugate_apply,
    mul_comm (Set.powersetCard.sign T), ← compound_transpose, transpose_apply]

/-- Higher adjugates commute with ring homomorphisms. -/
theorem higherAdjugate_map {R' : Type*} [CommRing R'] (φ : R →+* R') (A : Matrix ι ι R) (r : ℕ) :
    (A.map φ).higherAdjugate r = (A.higherAdjugate r).map φ := by
  ext T S
  simp [higherAdjugate_apply, compound_map, Units.smul_def]

/-- Reindexing a square matrix along an order isomorphism commutes with
{name}`Matrix.higherAdjugate`. -/
@[simp]
theorem higherAdjugate_submatrix_orderIso {ι' : Type*} [LinearOrder ι'] [Fintype ι']
    (e : ι' ≃o ι) (A : Matrix ι ι R) (r : ℕ) :
    (A.submatrix e e).higherAdjugate r =
      (A.higherAdjugate r).submatrix (Set.powersetCard.map r e.toEmbedding)
        (Set.powersetCard.map r e.toEmbedding) := by
  ext T S
  have hk' := Set.powersetCard.sub_add_eq_card S
  have hk : Fintype.card ι' - r + r = Fintype.card ι :=
    hk'.trans (Fintype.card_congr e.toEquiv)
  have hlhs :=
    congr_fun (congr_fun (compound_submatrix_orderIso e e A (Fintype.card ι' - r))
      (compl hk' S)) (compl hk' T)
  simp only [Set.powersetCard.map_compl_equiv hk' e.toEquiv, submatrix_apply] at hlhs
  rw [higherAdjugate_apply_of_add_eq (A.submatrix e e) hk' T S, submatrix_apply,
    higherAdjugate_apply_of_add_eq A hk, Set.powersetCard.sign_map_orderIso,
    Set.powersetCard.sign_map_orderIso, hlhs]

/-- Scaling {lean}`A` by {lean}`c` scales {lean}`A.higherAdjugate r` by
{lean}`c ^ (Fintype.card ι - r)`. -/
@[simp]
theorem higherAdjugate_smul (c : R) (A : Matrix ι ι R) (r : ℕ) :
    (c • A).higherAdjugate r = c ^ (Fintype.card ι - r) • A.higherAdjugate r := by
  ext T S
  simp [higherAdjugate_apply, mul_smul_comm]

/-- Higher adjugates reverse multiplication:
{lean}`(A * B).higherAdjugate r = B.higherAdjugate r * A.higherAdjugate r`. -/
theorem higherAdjugate_mul_distrib (A B : Matrix ι ι R) (r : ℕ) :
    (A * B).higherAdjugate r = B.higherAdjugate r * A.higherAdjugate r := by
  ext T S
  have hk := Set.powersetCard.sub_add_eq_card S
  rw [higherAdjugate_apply_of_add_eq (A * B) hk T S, compound_mul, Matrix.mul_apply,
    Matrix.mul_apply, ← (compl hk).sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [higherAdjugate_apply_of_add_eq B hk T U, higherAdjugate_apply_of_add_eq A hk U S]
  have hsign : (Set.powersetCard.sign U * Set.powersetCard.sign T) *
      (Set.powersetCard.sign S * Set.powersetCard.sign U) =
      Set.powersetCard.sign S * Set.powersetCard.sign T := by
    calc (Set.powersetCard.sign U * Set.powersetCard.sign T) *
          (Set.powersetCard.sign S * Set.powersetCard.sign U)
        = (Set.powersetCard.sign S * Set.powersetCard.sign T) *
            (Set.powersetCard.sign U * Set.powersetCard.sign U) := by ac_rfl
      _ = Set.powersetCard.sign S * Set.powersetCard.sign T := by
            rw [Int.units_mul_self, mul_one]
  rw [smul_mul_smul_comm, hsign, mul_comm (B.compound _ _ _)]

/-- *Cramer's rule for compound matrices (right)*:
{lean}`A.compound r * A.higherAdjugate r = A.det • 1`. -/
theorem compound_mul_higherAdjugate (A : Matrix ι ι R) (r : ℕ) :
    A.compound r * A.higherAdjugate r = A.det • (1 : Matrix _ _ R) := by
  ext S S'
  have hk := Set.powersetCard.sub_add_eq_card S
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_eq_mul, mul_one,
    smul_zero, ← sum_sign_compound_mul_compound_compl A hk S S']
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [higherAdjugate_apply_of_add_eq A hk T S', mul_smul_comm]

/-- *Cramer's rule for compound matrices (left)*:
{lean}`A.higherAdjugate r * A.compound r = A.det • 1`. -/
theorem higherAdjugate_mul_compound (A : Matrix ι ι R) (r : ℕ) :
    A.higherAdjugate r * A.compound r = A.det • (1 : Matrix _ _ R) := by
  apply transpose_injective
  rw [transpose_mul, compound_transpose, higherAdjugate_transpose, compound_mul_higherAdjugate,
    det_transpose, transpose_smul, transpose_one]

/-- For {lean}`r ≠ Fintype.card ι`, the {lean}`r`-th higher adjugate of the zero matrix is $`0`. -/
@[simp]
theorem higherAdjugate_zero {r : ℕ} (hr : r ≠ Fintype.card ι) :
    (0 : Matrix ι ι R).higherAdjugate r = 0 := by
  ext T S
  have hsub : Fintype.card ι - r ≠ 0 := by
    have := Set.powersetCard.le_card S
    omega
  simp [higherAdjugate_apply, compound_zero hsub]

/-- The {lean}`r`-th higher adjugate of a diagonal matrix is diagonal with entries the products of
{lean}`d` over the complement of each {lean}`r`-subset. -/
@[simp]
theorem higherAdjugate_diagonal (d : ι → R) (r : ℕ) :
    (diagonal d).higherAdjugate r =
      diagonal fun S : Set.powersetCard ι r ↦ ∏ i ∈ (S : Finset ι)ᶜ, d i := by
  ext T S
  have hk := Set.powersetCard.sub_add_eq_card S
  simp only [higherAdjugate_apply_of_add_eq (diagonal d) hk T S, compound_diagonal, diagonal_apply,
    (compl hk).injective.eq_iff, eq_comm (a := S)]
  split_ifs with hTS
  · subst hTS
    simp [Int.units_mul_self]
  · simp

/-- Every higher adjugate of the identity matrix is the identity matrix. -/
@[simp]
theorem higherAdjugate_one (r : ℕ) : (1 : Matrix ι ι R).higherAdjugate r = 1 := by
  simpa using compound_mul_higherAdjugate (1 : Matrix ι ι R) r

/-- Higher adjugates commute with matrix powers. -/
@[simp]
theorem higherAdjugate_pow (A : Matrix ι ι R) (r k : ℕ) :
    (A ^ k).higherAdjugate r = A.higherAdjugate r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', higherAdjugate_mul_distrib, ih, pow_succ]

/-- The $`0`-th higher adjugate of {lean}`A` is $`\det(A) \cdot 1`. -/
@[simp]
theorem higherAdjugate_zero_right (A : Matrix ι ι R) : A.higherAdjugate 0 = A.det • 1 := by
  simpa using compound_mul_higherAdjugate A 0

/-- The top higher adjugate {lean}`A.higherAdjugate (Fintype.card ι)` is the $`1 \times 1` identity
matrix. -/
@[simp]
theorem higherAdjugate_card (A : Matrix ι ι R) :
    A.higherAdjugate (Fintype.card ι) = 1 := by
  ext T S
  obtain rfl : T = S := Subsingleton.elim T S
  rw [higherAdjugate_apply_of_add_eq A (Nat.zero_add (Fintype.card ι)) T T]
  simp [Int.units_mul_self]

/-- When {lean}`d = Fintype.card ι`, {lean}`A.higherAdjugate d` is the $`1 \times 1` identity
matrix. -/
theorem higherAdjugate_eq_one_of_card_eq {d : ℕ} (hd : d = Fintype.card ι) (A : Matrix ι ι R) :
    A.higherAdjugate d = 1 := by
  subst hd
  exact higherAdjugate_card A

/-- On {lean}`Fin m`, the {lean}`m`-th higher adjugate {lean}`A.higherAdjugate m` is the
$`1 \times 1` identity matrix. -/
@[simp]
theorem higherAdjugate_self_fin {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    A.higherAdjugate m = 1 :=
  higherAdjugate_eq_one_of_card_eq (Fintype.card_fin m).symm A

private theorem higherAdjugate_ofSingleton_fin {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    A.higherAdjugate 1 (ofSingleton i) (ofSingleton j) = A.adjugate i j := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    rw [higherAdjugate_fin_apply, compound_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_compl_ofSingleton,
      Set.powersetCard.ofFinEmbEquiv_symm_compl_ofSingleton,
      adjugate_fin_succ_eq_det_submatrix]
    simp

/-- The first higher adjugate evaluated at singletons $`\{i\}` and $`\{j\}` agrees with
{lean}`Matrix.adjugate A i j`. -/
@[simp]
theorem higherAdjugate_ofSingleton (A : Matrix ι ι R) (i j : ι) :
    A.higherAdjugate 1 (ofSingleton i) (ofSingleton j) = A.adjugate i j := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have h := higherAdjugate_ofSingleton_fin (A.submatrix e e) (e.symm i) (e.symm j)
  have hadj : (A.submatrix e e).adjugate (e.symm i) (e.symm j) = A.adjugate i j := by
    simpa using congr_fun (congr_fun (adjugate_submatrix_equiv_self e.toEquiv A)
      (e.symm i)) (e.symm j)
  rw [higherAdjugate_submatrix_orderIso, submatrix_apply, Set.powersetCard.map_ofSingleton,
    Set.powersetCard.map_ofSingleton, hadj] at h
  simpa using h

/-- Pulling back the first higher adjugate of {lean}`A` along {name}`Set.powersetCard.ofSingleton`
recovers {lean}`A.adjugate`. -/
@[simp]
theorem submatrix_higherAdjugate_ofSingleton (A : Matrix ι ι R) :
    (A.higherAdjugate 1).submatrix ofSingleton ofSingleton = A.adjugate := by
  ext i j
  simp

/-- Reindexing the first higher adjugate of {lean}`A` along
{lean}`Set.powersetCard.ofSingleton.symm` recovers {lean}`A.adjugate`. -/
theorem reindex_ofSingleton_symm_higherAdjugate (A : Matrix ι ι R) :
    Matrix.reindex ofSingleton.symm ofSingleton.symm (A.higherAdjugate 1) = A.adjugate := by
  simp

-- Check: for a `3 × 3` matrix, `adj_1` agrees with `Matrix.adjugate`.
example (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.reindex ofSingleton.symm ofSingleton.symm (A.higherAdjugate 1) = A.adjugate :=
  A.reindex_ofSingleton_symm_higherAdjugate

-- Check: for a `3 × 3` matrix, `adj_3(A) = 1`.
example (A : Matrix (Fin 3) (Fin 3) R) : A.higherAdjugate 3 = 1 :=
  A.higherAdjugate_self_fin

-- Check: `adj_r(1_3) = 1` for every `r`.
example (r : ℕ) : (1 : Matrix (Fin 3) (Fin 3) R).higherAdjugate r = 1 :=
  higherAdjugate_one r

end LaplaceAndHigherAdjugate

end Matrix

namespace LinearMap

/-- *Determinant control of exterior-power ranges.* For an endomorphism {lean}`φ` of a finite free
module {lean}`F` over a commutative ring {lean}`R`, {lean}`LinearMap.det φ` multiplies every element
of {lean}`⋀[R]^r F` into the range of {lean}`exteriorPower.map r φ`. -/
theorem det_smul_mem_range_exteriorPower_map {R F : Type*} [CommRing R] [AddCommGroup F]
    [Module R F] [Module.Free R F] [Module.Finite R F] (φ : F →ₗ[R] F) (r : ℕ)
    (z : ⋀[R]^r F) :
    LinearMap.det φ • z ∈ LinearMap.range (exteriorPower.map r φ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (⋀[R]^r F)
    exact ⟨0, Subsingleton.elim _ _⟩
  · let b := Module.finBasis R F
    let br := b.exteriorPower r
    let adj := (LinearMap.toMatrix b b φ).higherAdjugate r
    refine ⟨Matrix.toLin br br adj z, ?_⟩
    have h :=
      congr(Matrix.toLin br br $((LinearMap.toMatrix b b φ).compound_mul_higherAdjugate r) z)
    rw [Matrix.toLin_mul br br br, ← b.toMatrix_exteriorPower_map_eq_compound b r φ,
      Matrix.toLin_toMatrix, map_smul, Matrix.toLin_one, LinearMap.det_toMatrix] at h
    simpa using h

end LinearMap

namespace Matrix

/-- For a square matrix {lean}`A` on a finite index type {lean}`ι`, {lean}`A.det` multiplies every
element of {lean}`⋀[R]^r (ι → R)` into the range of {lean}`exteriorPower.map r A.toLin'`. -/
theorem det_smul_mem_range_exteriorPower_map_toLin' {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (r : ℕ) (z : ⋀[R]^r (ι → R)) :
    A.det • z ∈ LinearMap.range (exteriorPower.map r A.toLin') := by
  simpa [Matrix.det_mulVecLin] using LinearMap.det_smul_mem_range_exteriorPower_map A.toLin' r z

/-- For a square matrix {lean}`A` with invertible determinant, its {lean}`r`-th higher adjugate
equals {lean}`A.det • A⁻¹.compound r`. -/
theorem higherAdjugate_eq_det_smul_compound_inv {R ι : Type*} [CommRing R] [LinearOrder ι]
    [Fintype ι] {A : Matrix ι ι R} (hA : IsUnit A.det) (r : ℕ) :
    A.higherAdjugate r = A.det • A⁻¹.compound r := by
  have hmul : A⁻¹.compound r * A.compound r = 1 := by
    rw [← Matrix.compound_mul, Matrix.nonsing_inv_mul _ hA, Matrix.compound_one]
  calc A.higherAdjugate r
      = (A⁻¹.compound r * A.compound r) * A.higherAdjugate r := by rw [hmul, Matrix.one_mul]
    _ = A⁻¹.compound r * (A.compound r * A.higherAdjugate r) := Matrix.mul_assoc _ _ _
    _ = A.det • A⁻¹.compound r := by
        rw [Matrix.compound_mul_higherAdjugate, Matrix.mul_smul, Matrix.mul_one]

/-- *Jacobi's complementary-minor identity* in compound-matrix form: for an invertible square matrix
{lean}`A` and {lean}`a`-element subsets $`S, T`, the signed complementary $`b \times b` minor of
{lean}`A` equals {lean}`A.det` times the $`(S, T)` minor of $`A^{-1T}`. -/
theorem compound_compl_eq_det_mul_compound_inv_transpose {R ι : Type*} [CommRing R] [LinearOrder ι]
    [Fintype ι] {a b : ℕ} (hab : b + a = Fintype.card ι) {A : Matrix ι ι R} (hA : IsUnit A.det)
    (S T : Set.powersetCard ι a) :
    (Set.powersetCard.sign S * Set.powersetCard.sign T) •
        A.compound b (Set.powersetCard.compl hab S) (Set.powersetCard.compl hab T) =
      A.det * A⁻¹ᵀ.compound a S T := by
  have hT := congrArg Matrix.transpose (higherAdjugate_eq_det_smul_compound_inv hA a)
  rw [Matrix.higherAdjugate_transpose, Matrix.transpose_smul, Matrix.compound_transpose] at hT
  have hentry := congrFun (congrFun hT S) T
  rw [Matrix.higherAdjugate_apply_of_add_eq Aᵀ hab, ← Matrix.compound_transpose A,
    Matrix.transpose_apply, mul_comm (Set.powersetCard.sign T)] at hentry
  simpa [smul_eq_mul] using hentry

/-- Right-multiplying {lean}`A` by the order-reversal permutation matrix
{lean}`(Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)` carries the leading
{lean}`a`-column minor on rows {lean}`S` to {lean}`(Fin.revPerm : Equiv.Perm (Fin a)).sign` times
the minor on rows {lean}`S` and the top block {lean}`TauCeti.topBlock hab`. -/
theorem compound_mul_revPerm_eq_sign_mul_topBlock {R : Type*} [CommRing R] {N a b : ℕ}
    (hab : b + a = N) (A : Matrix (Fin N) (Fin N) R) (S : Set.powersetCard (Fin N) a) :
    (A * (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)).compound a S
        (Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : a ≤ N))) =
      (((Fin.revPerm : Equiv.Perm (Fin a)).sign : ℤ) : R) *
        A.compound a S (TauCeti.topBlock hab) := by
  simp only [Matrix.compound_apply, Equiv.symm_apply_apply]
  have hsub : (A * (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)).submatrix
      (ofFinEmbEquiv.symm S) (Fin.castLEOrderEmb (by omega : a ≤ N)) =
      (A.submatrix (ofFinEmbEquiv.symm S)
        (ofFinEmbEquiv.symm (TauCeti.topBlock hab))).submatrix id Fin.revPerm := by
    rw [PEquiv.mul_toMatrix_toPEquiv]
    ext i k
    simp only [Matrix.submatrix_apply, id_eq]
    congr 1
    ext
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev,
      Fin.castLEOrderEmb_apply, Fin.val_castLE, TauCeti.val_ofFinEmbEquiv_symm_topBlock]
    omega
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose]

end Matrix
