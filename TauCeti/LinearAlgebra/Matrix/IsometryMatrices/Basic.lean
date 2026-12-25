/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
public import TauCeti.LinearAlgebra.Matrix.IdealEntries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices preserving a Gram matrix

For a square matrix $`A` over a commutative semiring, {forward}`Matrix.isometryMatrices` of $`A` is
the submonoid of matrices $`X` with $`X^T \cdot A \cdot X = A`, the endomorphisms of the coordinate
module that preserve the bilinear form with Gram matrix $`A`. Counting these matrices over the
finite rings {forward_lean}`ZMod (p ^ r)` is how the local density of a quadratic lattice is
defined, and the results here are what that count needs.

* A change of basis $`A \mapsto P^T \cdot A \cdot P` by an invertible $`P` conjugates the submonoid
  by $`P`, so its cardinality does not depend on the basis. Neither does it change under reindexing
  or under a ring isomorphism of the coefficients.
* The invertible elements of the submonoid are the solutions of unit determinant. When the
  determinant of $`A` is a non-zero-divisor, as for a nonsingular Gram matrix over $`\mathbb{Z}`,
  every solution has determinant a square root of $`1`, so every solution is invertible.
* When every solution has unit determinant, the solutions form a group, so for any ring
  homomorphism $`f` their number is the number of their images under $`f` times the number of
  solutions sent to $`1`.
* Let $`f`, a ring homomorphism from $`R` to $`S`, be surjective with square-zero kernel, let $`2`
  be a unit of $`R`, and let $`A` be symmetric with unit determinant. Then every solution over $`S`
  lifts to a solution over $`R`, and the solutions over $`R` lying above a fixed one correspond to
  the skew-symmetric matrices with entries in the kernel. Hence, as an identity of
  {name}`Nat.card`s, the count over $`R` is $`\operatorname{Nat.card}(\ker f)^{\binom{k}{2}}` times
  the count over $`S`, for $`k` the size of the index type; when $`R` is finite these are the actual
  numbers of solutions. This is the infinitesimal lifting property behind the smoothness of the
  orthogonal group of a nondegenerate form away from $`2`, with its relative dimension
  $`k(k - 1) / 2`.

The lift corrects an arbitrary preimage $`M` of the solution: with error
$`E = A - M^T \cdot A \cdot M`, the matrix $`M \cdot (1 + \tfrac{1}{2} A^{-1} E)` is a solution,
since all quadratic terms in the error vanish.

## Main results

* {forward}`Matrix.natCard_isometryMatrices_transpose_mul_mul`: the count is invariant under
  $`A \mapsto P^T \cdot A \cdot P` for invertible $`P`.
* {forward}`Matrix.natCard_isometryMatrices_reindex`,
  {forward}`Matrix.natCard_isometryMatrices_map_ringEquiv`: the count is invariant under reindexing
  and under ring isomorphisms.
* {forward}`Matrix.isUnit_isometryMatrices_iff`: a solution is invertible in the submonoid exactly
  when its determinant is a unit; {forward}`Matrix.isUnit_isometryMatrices_of_isRegular_det` and
  {forward}`Matrix.natCard_units_isometryMatrices`: when the determinant of $`A` is a
  non-zero-divisor, every solution is invertible.
* {forward}`Matrix.natCard_isometryMatrices_eq_mul`: the count is the number of images under a ring
  homomorphism times the size of the fibre above $`1`, when all solutions are invertible.
* {forward}`Matrix.transposeMulMulEquiv`: the solutions of $`Y^T \cdot A \cdot Y = B` only depend on
  $`A` and $`B` up to congruence by invertible matrices.
* {forward}`Matrix.transpose_mul_mul_add_eq_zero_iff`: if $`Y^T \cdot A \cdot Y` is invertible, the
  linear equation $`Y^T \cdot A \cdot Z + D = 0` has a unique solution $`Z`.
* {forward}`Matrix.mul_one_add_mem_isometryMatrices_of_sq_eq_bot`: the explicit correction of a
  matrix preserving $`A` modulo a square-zero ideal.
* {forward}`Matrix.exists_map_eq_of_mem_isometryMatrices_map`: solutions lift across a surjection
  with square-zero kernel.
* {forward}`Matrix.isometryMatricesFiberEquiv`: the solutions congruent to a given one modulo a
  square-zero ideal correspond to the skew-symmetric matrices with entries in the ideal.
* {forward}`Matrix.natCard_isometryMatrices_eq_pow_mul`: the count across such a surjection.

## References

* C. L. Siegel, _Über die analytische Theorie der quadratischen Formen_, Ann. of Math. 36
  (1935), where the local densities are defined by these counts.
-/

public section

namespace Matrix

variable {n R S : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable [CommSemiring R] [CommSemiring S]

/-- The submonoid of matrices $`X` with $`X^T \cdot A \cdot X = A`, the endomorphisms of the
coordinate module that preserve the bilinear form with Gram matrix {lean}`A`. -/
def isometryMatrices (A : Matrix n n R) : Submonoid (Matrix n n R) where
  carrier := {X | Xᵀ * A * X = A}
  one_mem' := by simp
  mul_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    calc (X * Y)ᵀ * A * (X * Y) = Yᵀ * (Xᵀ * A * X) * Y := by
          simp only [transpose_mul, mul_assoc]
      _ = A := by rw [hX, hY]

/-- Membership in {lean}`isometryMatrices A` is the equation $`X^T \cdot A \cdot X = A`. -/
@[simp]
theorem mem_isometryMatrices {A X : Matrix n n R} :
    X ∈ isometryMatrices A ↔ Xᵀ * A * X = A :=
  Iff.rfl

/-- A ring homomorphism carries solutions of $`X^T \cdot A \cdot X = A` to solutions for the image
of {lean}`A`. -/
theorem map_mem_isometryMatrices_map (f : R →+* S) {A X : Matrix n n R}
    (hX : X ∈ isometryMatrices A) : X.map f ∈ isometryMatrices (A.map f) := by
  rw [mem_isometryMatrices] at *
  rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hX]

/-- A matrix preserving {lean}`A` preserves the values $`x^T A y`. -/
theorem mulVec_dotProduct_mulVec_mulVec_of_mem_isometryMatrices {A X : Matrix n n R}
    (hX : X ∈ isometryMatrices A) (x y : n → R) :
    (X *ᵥ x) ⬝ᵥ A *ᵥ (X *ᵥ y) = x ⬝ᵥ A *ᵥ y := by
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
    ← mul_assoc, mem_isometryMatrices.mp hX]

/-- *The count of matrices preserving a Gram matrix does not depend on the indexing*:
reindexing {lean}`A` along an equivalence {lean}`e` reindexes the solutions along {lean}`e`. -/
theorem natCard_isometryMatrices_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n R) :
    Nat.card (isometryMatrices (reindex e e A)) = Nat.card (isometryMatrices A) := by
  refine (Nat.card_congr <| (reindex e e).subtypeEquiv fun X => ?_).symm
  rw [mem_isometryMatrices, mem_isometryMatrices, ← (reindex e e).apply_eq_iff_eq,
    transpose_reindex]
  simp only [reindex_apply, submatrix_mul_equiv]

/-- *The count of matrices preserving a Gram matrix is invariant under ring isomorphisms*: a ring
isomorphism {lean}`e` carries the solutions for {lean}`A` to the solutions for {lean}`A.map e`. -/
theorem natCard_isometryMatrices_map_ringEquiv (e : R ≃+* S) (A : Matrix n n R) :
    Nat.card (isometryMatrices (A.map e)) = Nat.card (isometryMatrices A) := by
  refine (Nat.card_congr <| e.mapMatrix.toEquiv.subtypeEquiv fun X => ?_).symm
  rw [mem_isometryMatrices, mem_isometryMatrices, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    RingEquiv.mapMatrix_apply, ← transpose_map, ← RingEquiv.coe_toRingHom,
    ← Matrix.map_mul, ← Matrix.map_mul, RingEquiv.coe_toRingHom,
    (map_injective e.injective).eq_iff]

end CommSemiring

variable [CommRing R] [CommRing S]

/-- *The square-zero expansion of the isometry equation.* If {lean}`X` preserves a symmetric Gram
matrix {lean}`A` and the entries of {lean}`D` lie in a square-zero ideal, then the quadratic term of
$`(X + D)^T \cdot A \cdot (X + D)` vanishes, leaving $`A + K + K^T` for $`K = X^T \cdot A \cdot D`.
-/
theorem add_transpose_mul_mul_add_of_sq_eq_bot {I : Ideal R} (hI : I ^ 2 = ⊥)
    {A X D : Matrix n n R} (hA : Aᵀ = A) (hX : X ∈ isometryMatrices A) (hD : ∀ i j, D i j ∈ I) :
    (X + D)ᵀ * A * (X + D) = A + Xᵀ * A * D + (Xᵀ * A * D)ᵀ := by
  classical
  have hDD : Dᵀ * (A * D) = 0 :=
    mul_eq_zero_of_mul_eq_bot (sq I ▸ hI) (fun i j => hD j i) ((I.matrix n).mul_mem_left A hD)
  calc (X + D)ᵀ * A * (X + D)
      = Xᵀ * A * X + Xᵀ * A * D + Dᵀ * A * X + Dᵀ * (A * D) := by
        rw [transpose_add]; noncomm_ring
    _ = A + Xᵀ * A * D + (Xᵀ * A * D)ᵀ := by
        rw [mem_isometryMatrices.mp hX, hDD, add_zero, transpose_mul, transpose_mul,
          transpose_transpose, hA]
        simp only [mul_assoc]

/-- A matrix preserving a Gram matrix whose determinant is a non-zero-divisor has unit
determinant, its square being $`1`. Over $`\mathbb{Z}` this applies to every Gram matrix of nonzero
determinant, and the determinant of the matrix is then $`1` or $`-1`. -/
theorem isUnit_det_of_mem_isometryMatrices {A X : Matrix n n R} (hA : IsRegular A.det)
    (hX : X ∈ isometryMatrices A) : IsUnit X.det := by
  have h := congrArg det (mem_isometryMatrices.mp hX)
  rw [det_mul, det_mul, det_transpose] at h
  have h' : X.det * X.det * A.det = 1 * A.det := by linear_combination h
  exact IsUnit.of_mul_eq_one _ (hA.right h')

/-- The inverse of a matrix with unit determinant preserving {lean}`A` also preserves {lean}`A`. -/
theorem nonsing_inv_mem_isometryMatrices {A X : Matrix n n R} (hX : X ∈ isometryMatrices A)
    (hdet : IsUnit X.det) : X⁻¹ ∈ isometryMatrices A := by
  rw [mem_isometryMatrices] at *
  calc X⁻¹ᵀ * A * X⁻¹ = X⁻¹ᵀ * (Xᵀ * A * X) * X⁻¹ := by rw [hX]
    _ = (X * X⁻¹)ᵀ * A * (X * X⁻¹) := by simp only [transpose_mul, mul_assoc]
    _ = A := by rw [mul_nonsing_inv X hdet, transpose_one, one_mul, mul_one]

/-- *The invertible elements of {lean}`isometryMatrices A`* are the matrices of unit determinant:
the inverse of such a matrix preserves {lean}`A` again, so it is an inverse inside the submonoid. -/
theorem isUnit_isometryMatrices_iff {A : Matrix n n R} {X : isometryMatrices A} :
    IsUnit X ↔ IsUnit (X : Matrix n n R).det := by
  refine ⟨fun h ↦ (isUnit_iff_isUnit_det _).mp (h.map (isometryMatrices A).subtype), fun h ↦ ?_⟩
  exact ⟨⟨X, ⟨_, nonsing_inv_mem_isometryMatrices X.property h⟩,
    Subtype.ext (mul_nonsing_inv _ h), Subtype.ext (nonsing_inv_mul _ h)⟩, rfl⟩

/-- If the determinant of {lean}`A` is a non-zero-divisor, every element of
{lean}`isometryMatrices A` is invertible in it, so the submonoid is a group. -/
theorem isUnit_isometryMatrices_of_isRegular_det {A : Matrix n n R} (hA : IsRegular A.det)
    (X : isometryMatrices A) : IsUnit X :=
  isUnit_isometryMatrices_iff.mpr (isUnit_det_of_mem_isometryMatrices hA X.property)

/-- If the determinant of {lean}`A` is a non-zero-divisor, the group of units of
{lean}`isometryMatrices A` has as many elements as the submonoid itself. -/
theorem natCard_units_isometryMatrices {A : Matrix n n R} (hA : IsRegular A.det) :
    Nat.card (isometryMatrices A)ˣ = Nat.card (isometryMatrices A) :=
  Nat.card_congr <| Equiv.ofBijective Units.val
    ⟨Units.val_injective, fun X ↦ ⟨(isUnit_isometryMatrices_of_isRegular_det hA X).unit, rfl⟩⟩

/-- *Counting matrices preserving a Gram matrix fibrewise.* If every matrix preserving {lean}`A` has
unit determinant, these matrices form a group, so the fibres of a ring homomorphism {lean}`f` on
them are the cosets of the fibre above $`1`: their number is the number of their images under
{lean}`f` times the number of them that {lean}`f` sends to $`1`. -/
theorem natCard_isometryMatrices_eq_mul (f : R →+* S) {A : Matrix n n R}
    (hunit : ∀ X ∈ isometryMatrices A, IsUnit X.det) :
    Nat.card (isometryMatrices A) = Nat.card ((isometryMatrices A).map f.mapMatrix) *
      Nat.card {X ∈ isometryMatrices A | X.map f = 1} := by
  set T := isometryMatrices A
  let σ : T.map f.mapMatrix → Matrix n n R := fun y => y.property.choose
  have hσT (y) : σ y ∈ T := y.property.choose_spec.1
  have hσf (y) : (σ y).map f = y := y.property.choose_spec.2
  have hσσ (y) : σ y * (σ y)⁻¹ = 1 := mul_nonsing_inv _ (hunit _ (hσT y))
  have hσσ' (y) : (σ y)⁻¹ * σ y = 1 := nonsing_inv_mul _ (hunit _ (hσT y))
  have hσinv (y) : (σ y)⁻¹.map f * y = 1 := by
    rw [← hσf y, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hσσ', map_one]
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun X => (⟨f.mapMatrix X.val, X.val, X.property, rfl⟩,
        ⟨(σ ⟨f.mapMatrix X.val, X.val, X.property, rfl⟩)⁻¹ * X.val,
          T.mul_mem (nonsing_inv_mem_isometryMatrices (hσT _) (hunit _ (hσT _))) X.property, ?_⟩)
      invFun := fun yK => ⟨σ yK.1 * yK.2.val, T.mul_mem (hσT _) yK.2.property.1⟩
      left_inv := fun X => Subtype.ext ?_
      right_inv := fun yK => ?_ }
  · rw [← RingHom.mapMatrix_apply, map_mul]
    exact hσinv _
  · simp only [← mul_assoc, hσσ, one_mul]
  · obtain ⟨y, K, hKT, hK⟩ := yK
    have hy : (⟨f.mapMatrix (σ y * K), σ y * K, T.mul_mem (hσT y) hKT, rfl⟩ :
        T.map f.mapMatrix) = y := by
      ext1
      simp only [map_mul, RingHom.mapMatrix_apply, hσf, hK, mul_one]
    simp only [hy, Prod.mk.injEq, Subtype.mk.injEq, true_and]
    rw [← mul_assoc, hσσ', one_mul]

section Congruence

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  {A A' P : Matrix m m R} {B B' Q : Matrix k k R}

/-- *Solutions of $`Y^T \cdot A \cdot Y = B` under congruence of {lean}`A` and {lean}`B`.* If
$`P^T \cdot A \cdot P = A'` and $`Q^T \cdot B \cdot Q = B'` for invertible {lean}`P` and {lean}`Q`,
then $`Y \mapsto P \cdot Y \cdot Q^{-1}` matches the solutions of $`Y^T \cdot A' \cdot Y = B'` with
those of $`Y^T \cdot A \cdot Y = B`. -/
noncomputable def transposeMulMulEquiv (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hA : Pᵀ * A * P = A') (hB : Qᵀ * B * Q = B') :
    {Y : Matrix m k R // Yᵀ * A' * Y = B'} ≃ {Y : Matrix m k R // Yᵀ * A * Y = B} where
  toFun Y := ⟨P * Y.val * Q⁻¹, by
    calc (P * Y.val * Q⁻¹)ᵀ * A * (P * Y.val * Q⁻¹)
        = Q⁻¹ᵀ * (Y.valᵀ * (Pᵀ * A * P) * Y.val) * Q⁻¹ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (Q * Q⁻¹)ᵀ * B * (Q * Q⁻¹) := by
          rw [hA, Y.property, ← hB]
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [mul_nonsing_inv Q hQ, transpose_one, Matrix.one_mul, Matrix.mul_one]⟩
  invFun Y := ⟨P⁻¹ * Y.val * Q, by
    calc (P⁻¹ * Y.val * Q)ᵀ * A' * (P⁻¹ * Y.val * Q)
        = Qᵀ * (Y.valᵀ * ((P * P⁻¹)ᵀ * A * (P * P⁻¹)) * Y.val) * Q := by
          rw [← hA]
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = B' := by
          rw [mul_nonsing_inv P hP, transpose_one, Matrix.one_mul, Matrix.mul_one, Y.property, ← hB,
            Matrix.mul_assoc]⟩
  left_inv Y := Subtype.ext <| by
    simp only [← Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul Q hQ, Matrix.mul_one]
  right_inv Y := Subtype.ext <| by
    simp only [← Matrix.mul_assoc, mul_nonsing_inv P hP, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv Q hQ, Matrix.mul_one]

/-- {name}`Matrix.transposeMulMulEquiv` sends a solution {lean}`Y` to $`P \cdot Y \cdot Q^{-1}`. -/
@[simp]
theorem transposeMulMulEquiv_apply_coe (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hA : Pᵀ * A * P = A') (hB : Qᵀ * B * Q = B') (Y : {Y : Matrix m k R // Yᵀ * A' * Y = B'}) :
    (transposeMulMulEquiv hP hQ hA hB Y : Matrix m k R) = P * Y.val * Q⁻¹ :=
  -- `(rfl)` keeps the definitional unfolding of the equivalence out of the exported interface.
  (rfl)

/-- The inverse of {name}`Matrix.transposeMulMulEquiv` sends a solution {lean}`Y` to
$`P^{-1} \cdot Y \cdot Q`. -/
@[simp]
theorem transposeMulMulEquiv_symm_apply_coe (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hA : Pᵀ * A * P = A') (hB : Qᵀ * B * Q = B') (Y : {Y : Matrix m k R // Yᵀ * A * Y = B}) :
    ((transposeMulMulEquiv hP hQ hA hB).symm Y : Matrix m k R) = P⁻¹ * Y.val * Q :=
  (rfl)

omit [Fintype k] [DecidableEq k] in
/-- *Solving a linear equation through a congruence.* If $`Y^T \cdot A \cdot Y = C` with {lean}`C`
invertible, then the equation $`Y^T \cdot A \cdot Z + D = 0` has the unique solution
$`Z = -(Y \cdot C^{-1} \cdot D)`. -/
theorem transpose_mul_mul_add_eq_zero_iff {C Y : Matrix m m R} (hC : IsUnit C.det)
    (hY : Yᵀ * A * Y = C) {Z D : Matrix m k R} :
    Yᵀ * A * Z + D = 0 ↔ Z = -(Y * C⁻¹ * D) := by
  have hinv : Y * (C⁻¹ * (Yᵀ * A)) = 1 := mul_eq_one_comm.mp <| by
    rw [Matrix.mul_assoc, hY, nonsing_inv_mul C hC]
  constructor
  · intro h
    calc Z = Y * (C⁻¹ * (Yᵀ * A)) * Z := by rw [hinv, Matrix.one_mul]
      _ = Y * C⁻¹ * (Yᵀ * A * Z) := by simp only [Matrix.mul_assoc]
      _ = -(Y * C⁻¹ * D) := by rw [eq_neg_of_add_eq_zero_left h, Matrix.mul_neg]
  · rintro rfl
    calc Yᵀ * A * -(Y * C⁻¹ * D) + D = -(Yᵀ * A * Y * C⁻¹ * D) + D := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hY, mul_nonsing_inv C hC, Matrix.one_mul, neg_add_cancel]

end Congruence

/-- *The count of matrices preserving a Gram matrix does not depend on the basis*: for an invertible
{lean}`P`, conjugation by {lean}`P` matches the solutions for $`P^T \cdot A \cdot P` with those for
{lean}`A`. -/
theorem natCard_isometryMatrices_transpose_mul_mul {A P : Matrix n n R} (hP : IsUnit P.det) :
    Nat.card (isometryMatrices (Pᵀ * A * P)) = Nat.card (isometryMatrices A) :=
  Nat.card_congr <| (Equiv.subtypeEquivRight fun _ => mem_isometryMatrices).trans <|
    (transposeMulMulEquiv hP hP rfl rfl).trans <|
      Equiv.subtypeEquivRight fun _ => mem_isometryMatrices.symm

section SquareZero

variable {f : R →+* S}

/-- *The explicit square-zero correction of a matrix preserving a Gram matrix modulo an ideal.* Let
$`2` be invertible, let {lean}`A` be symmetric with unit determinant, and let {lean}`M` preserve
{lean}`A` modulo an ideal {lean}`I` with $`I^2 = \bot`: the error $`E = A - M^T \cdot A \cdot M` has
entries in {lean}`I`. Then $`M \cdot (1 + \tfrac{1}{2} \cdot (A^{-1} \cdot E))` preserves {lean}`A`,
and the correction term $`\tfrac{1}{2} \cdot (A^{-1} \cdot E)` has entries in {lean}`I`, so the
corrected matrix agrees with {lean}`M` modulo {lean}`I`. -/
theorem mul_one_add_mem_isometryMatrices_of_sq_eq_bot [Invertible (2 : R)] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {A M : Matrix n n R} (hA : Aᵀ = A) (hdet : IsUnit A.det)
    (hM : ∀ i j, (A - Mᵀ * A * M) i j ∈ I) :
    M * (1 + (⅟2 : R) • (A⁻¹ * (A - Mᵀ * A * M))) ∈ isometryMatrices A ∧
      ∀ i j, ((⅟2 : R) • (A⁻¹ * (A - Mᵀ * A * M))) i j ∈ I := by
  set E : Matrix n n R := A - Mᵀ * A * M with hE_def
  have hEt : Eᵀ = E := by
    rw [hE_def, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hA,
      mul_assoc]
  set Z : Matrix n n R := (⅟2 : R) • (A⁻¹ * E) with hZ_def
  have hZ : ∀ i j, Z i j ∈ I := fun i j => by
    rw [hZ_def, Matrix.smul_apply, smul_eq_mul]
    exact I.mul_mem_left _ ((I.matrix n).mul_mem_left A⁻¹ hM i j)
  have hcE : ∀ i j, ((⅟2 : R) • E) i j ∈ I := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact I.mul_mem_left _ (hM i j)
  have hAZ : A * Z = (⅟2 : R) • E := by
    rw [hZ_def, Matrix.mul_smul, ← mul_assoc, mul_nonsing_inv A hdet, one_mul]
  have hZA : Zᵀ * A = (⅟2 : R) • E :=
    calc Zᵀ * A = (A * Z)ᵀ := by rw [transpose_mul, hA]
      _ = (⅟2 : R) • E := by rw [hAZ, transpose_smul, hEt]
  have hEE : (⅟2 : R) • E + (⅟2 : R) • E = E := by
    rw [← add_smul, ← two_mul, mul_invOf_self, one_smul]
  have hZt : ∀ i j, Zᵀ i j ∈ I := fun i j => hZ j i
  rw [sq] at hI
  have h₁ : Zᵀ * (A * Z) = 0 := by rw [hAZ]; exact mul_eq_zero_of_mul_eq_bot hI hZt hcE
  have h₂ : E * Z = 0 := mul_eq_zero_of_mul_eq_bot hI hM hZ
  have h₃ : Zᵀ * E = 0 := mul_eq_zero_of_mul_eq_bot hI hZt hM
  refine ⟨?_, hZ⟩
  rw [mem_isometryMatrices]
  have hME : Mᵀ * A * M = A - E := by rw [hE_def, sub_sub_cancel]
  calc (M * (1 + Z))ᵀ * A * (M * (1 + Z))
      = (1 + Zᵀ) * (Mᵀ * A * M) * (1 + Z) := by
        simp only [transpose_mul, transpose_add, transpose_one, mul_assoc]
    _ = A - E + A * Z + Zᵀ * A + Zᵀ * (A * Z) - E * Z - Zᵀ * E - Zᵀ * E * Z := by
        rw [hME]; noncomm_ring
    _ = A := by
        rw [h₁, hAZ, hZA, h₂, h₃, zero_mul, add_assoc (A - E), hEE]
        abel

/-- *Matrices preserving a Gram matrix lift across a square-zero extension.* Let {lean}`f` be a
surjective ring homomorphism whose kernel squares to zero, let $`2` be a unit, and let {lean}`A` be
symmetric with unit determinant. Then every solution of $`Y^T \cdot A \cdot Y = A` over the target
is the image of a solution over the source. -/
theorem exists_map_eq_of_mem_isometryMatrices_map (hf : Function.Surjective f)
    (hker : RingHom.ker f ^ 2 = ⊥) (h2 : IsUnit (2 : R)) {A : Matrix n n R} (hA : Aᵀ = A)
    (hdet : IsUnit A.det) {Y : Matrix n n S} (hY : Y ∈ isometryMatrices (A.map f)) :
    ∃ X ∈ isometryMatrices A, X.map f = Y := by
  obtain ⟨M, rfl⟩ : ∃ M : Matrix n n R, M.map f = Y :=
    ⟨of fun i j => (hf (Y i j)).choose, by ext i j; exact (hf (Y i j)).choose_spec⟩
  let := h2.invertible
  have hE : ∀ i j, (A - Mᵀ * A * M) i j ∈ RingHom.ker f := by
    refine (forall_mem_ker_iff_map_eq_zero (f := f)).mpr ?_
    rw [Matrix.map_sub f (map_sub f), Matrix.map_mul, Matrix.map_mul, transpose_map,
      mem_isometryMatrices.mp hY, sub_self]
  obtain ⟨hX, hZ⟩ := mul_one_add_mem_isometryMatrices_of_sq_eq_bot hker hA hdet hE
  refine ⟨_, hX, ?_⟩
  rw [Matrix.map_mul, Matrix.map_add f (map_add f), Matrix.map_one f f.map_zero f.map_one,
    (forall_mem_ker_iff_map_eq_zero (f := f)).mp hZ, add_zero, mul_one]

/-- *The solutions congruent to a given one modulo a square-zero ideal form a torsor under the
skew-symmetric matrices with entries in the ideal.* Let {lean}`A` be symmetric with unit determinant
and let {lean}`X₀` preserve {lean}`A`. The solutions $`X` with $`X - X_0` having entries in a
square-zero ideal {lean}`I` correspond to the skew-symmetric $`K` with entries in {lean}`I`, via
$`K = X_0^T \cdot A \cdot (X - X_0)` and $`X = X_0 + (X_0^T \cdot A)^{-1} \cdot K`. -/
noncomputable def isometryMatricesFiberEquiv {I : Ideal R} (hI : I ^ 2 = ⊥) {A X₀ : Matrix n n R}
    (hA : Aᵀ = A) (hdet : IsUnit A.det) (hX₀ : X₀ ∈ isometryMatrices A) :
    {X : isometryMatrices A // ∀ i j, X.val i j - X₀ i j ∈ I} ≃
      {K : Matrix n n R // (∀ i j, K i j ∈ I) ∧ Kᵀ = -K} :=
  have hB : IsUnit (X₀ᵀ * A).det := by
    rw [det_mul, det_transpose]
    exact (isUnit_det_of_mem_isometryMatrices hdet.isRegular hX₀).mul hdet
  have hinv : ∀ K : Matrix n n R, (∀ i j, K i j ∈ I) → ∀ i j, ((X₀ᵀ * A)⁻¹ * K) i j ∈ I :=
    fun _ hK => (I.matrix n).mul_mem_left _ hK
  { toFun := fun X => ⟨X₀ᵀ * A * (X.val.val - X₀), (I.matrix n).mul_mem_left _ X.property, by
      have h := add_transpose_mul_mul_add_of_sq_eq_bot (D := X.val.val - X₀) hI hA hX₀ X.property
      rw [add_sub_cancel, mem_isometryMatrices.mp X.val.property, add_assoc, left_eq_add] at h
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h⟩
    invFun := fun K => ⟨⟨X₀ + (X₀ᵀ * A)⁻¹ * K.val, by
      rw [mem_isometryMatrices, add_transpose_mul_mul_add_of_sq_eq_bot hI hA hX₀
          (hinv _ K.property.1),
        ← mul_assoc, mul_nonsing_inv _ hB, one_mul, K.property.2, add_neg_cancel_right]⟩,
      fun i j => by
          simpa only [Matrix.add_apply, add_sub_cancel_left] using hinv _ K.property.1 i j⟩
    left_inv := fun X => by
      ext : 2
      dsimp only
      rw [← mul_assoc, nonsing_inv_mul _ hB, one_mul, add_sub_cancel]
    right_inv := fun K => by
      ext : 1
      dsimp only
      rw [add_sub_cancel_left, ← mul_assoc, mul_nonsing_inv _ hB, one_mul] }

/-- {name}`Matrix.isometryMatricesFiberEquiv` sends a solution {lean}`X` to
$`X_0^T \cdot A \cdot (X - X_0)`. -/
@[simp]
theorem isometryMatricesFiberEquiv_apply_coe {I : Ideal R} (hI : I ^ 2 = ⊥)
    {A X₀ : Matrix n n R} (hA : Aᵀ = A) (hdet : IsUnit A.det) (hX₀ : X₀ ∈ isometryMatrices A)
    (X : {X : isometryMatrices A // ∀ i j, X.val i j - X₀ i j ∈ I}) :
    (isometryMatricesFiberEquiv hI hA hdet hX₀ X : Matrix n n R) = X₀ᵀ * A * (X.val.val - X₀) :=
  -- `(rfl)` opts out of exporting the definitional equality, so the equivalence can remain
  -- opaque while this theorem and the next provide its rewriting interface.
  (rfl)

/-- The inverse of {name}`Matrix.isometryMatricesFiberEquiv` sends a skew-symmetric {lean}`K` to
$`X_0 + (X_0^T \cdot A)^{-1} \cdot K`. -/
@[simp]
theorem isometryMatricesFiberEquiv_symm_apply_coe_coe {I : Ideal R} (hI : I ^ 2 = ⊥)
    {A X₀ : Matrix n n R} (hA : Aᵀ = A) (hdet : IsUnit A.det) (hX₀ : X₀ ∈ isometryMatrices A)
    (K : {K : Matrix n n R // (∀ i j, K i j ∈ I) ∧ Kᵀ = -K}) :
    (((isometryMatricesFiberEquiv hI hA hdet hX₀).symm K : isometryMatrices A) : Matrix n n R) =
      X₀ + (X₀ᵀ * A)⁻¹ * K.val :=
  (rfl)

/-- *Counting matrices preserving a Gram matrix across a square-zero extension.* Let {lean}`f` be a
surjective ring homomorphism whose kernel squares to zero, let $`2` be a unit, and let {lean}`A` be
symmetric with unit determinant. The solutions over the source lying above a solution over the
target are a torsor under the skew-symmetric matrices with entries in $`\ker f`
({name}`Matrix.isometryMatricesFiberEquiv`), so the {name}`Nat.card` of the solutions over the
source is $`\operatorname{Nat.card}(\ker f)^{\binom{k}{2}}` times that over the target, for $`k` the
size of the index type. -/
theorem natCard_isometryMatrices_eq_pow_mul (hf : Function.Surjective f)
    (hker : RingHom.ker f ^ 2 = ⊥) (h2 : IsUnit (2 : R)) {A : Matrix n n R} (hA : Aᵀ = A)
    (hdet : IsUnit A.det) :
    Nat.card (isometryMatrices A) =
      Nat.card (RingHom.ker f) ^ (Fintype.card n).choose 2 *
        Nat.card (isometryMatrices (A.map f)) := by
  choose s hs hsf using fun Y : isometryMatrices (A.map f) =>
    exists_map_eq_of_mem_isometryMatrices_map hf hker h2 hA hdet Y.property
  let red : isometryMatrices A → isometryMatrices (A.map f) :=
    fun X => ⟨X.val.map f, map_mem_isometryMatrices_map f X.property⟩
  have hfiber : ∀ (Y) (X : isometryMatrices A),
      red X = Y ↔ ∀ i j, X.val i j - s Y i j ∈ RingHom.ker f := fun Y X => by
    refine Iff.trans ?_ (forall_mem_ker_iff_map_eq_zero (f := f) (D := X.val - s Y)).symm
    rw [Matrix.map_sub f (map_sub f), hsf, sub_eq_zero, Subtype.ext_iff]
  have hskew : Nat.card {K : Matrix n n R // (∀ i j, K i j ∈ RingHom.ker f) ∧ Kᵀ = -K} =
      Nat.card (RingHom.ker f) ^ (Fintype.card n).choose 2 :=
    natCard_transpose_eq_neg (RingHom.ker f).toAddSubgroup h2.eq_zero_of_add_self_eq_zero
  rw [mul_comm, ← hskew, ← Nat.card_prod]
  -- group the solutions by their reduction; each fibre is a torsor under `hskew`'s matrices
  exact Nat.card_congr <| (Equiv.sigmaFiberEquiv red).symm.trans <|
    (Equiv.sigmaCongrRight fun Y => (Equiv.subtypeEquivRight (hfiber Y)).trans
      (isometryMatricesFiberEquiv hker hA hdet (hs Y))).trans
    (Equiv.sigmaEquivProd _ _)

end SquareZero

end Matrix
