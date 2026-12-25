/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix inverse identities and entrywise bounds

Applying a ring homomorphism $`f` from $`R` to $`S` entrywise commutes with taking the inverse of a
square matrix, provided $`f` is a local homomorphism ({forward}`Matrix.map_nonsing_inv`). The
inverse
{lean}`∀ {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R), A⁻¹ = Ring.inverse (Matrix.det A) • Matrix.adjugate A`
is built from the determinant and the adjugate, which commute with every ring homomorphism
({name}`RingHom.map_det`, {name}`RingHom.map_adjugate`), and a local homomorphism commutes with
{name}`Ring.inverse` ({name}`map_ringInverse`). For the same reason a local homomorphism preserves
and reflects invertibility of square matrices ({forward}`Matrix.isUnit_map_iff`). The determinant
version is {forward}`Matrix.isUnit_det_map_iff`. For an endomorphism $`f`,
{forward}`Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq` transforms $`f(H) A = B H` into
$`f(H^{-1}) B = A H^{-1}`, including the case where the nonsingular inverse is zero.

Locality is needed: {lean}`ℤ →+* ℚ` is not local, and the $`1 \times 1` matrix $`2` over
$`\mathbb{Z}` has inverse $`0`, while its image in $`\mathbb{Q}` has inverse $`1 / 2`. Every ring
homomorphism from a field to a nontrivial ring is local, so the statement applies, for instance, to
the casts $`\mathbb{Q} \to \mathbb{R}` and $`\mathbb{R} \to \mathbb{C}`: an inverse computed over
$`\mathbb{Q}` is the inverse over $`\mathbb{R}`. Consequently the entrywise map
{name (full := RingHom.mapMatrix)}`mapMatrix` of a local homomorphism is again local
({forward}`Matrix.isLocalHom_mapMatrix`).

{forward}`Matrix.inv_submatrix_mul_row_eq_single` normalizes the rows of a matrix whose columns off
a pivot set vanish to coordinate vectors, by the inverse of its pivot submatrix.

Two matrices $`L` and $`M` with the same Gram matrix $`L \cdot L^T = M \cdot M^T`, where $`\det L`
is a unit, differ by the orthogonal matrix $`L^{-1} \cdot M`
({forward}`Matrix.inv_mul_mul_transpose_inv_mul_eq_one`). For $`G = a \cdot (X^T \cdot X)`, the
scaled Gram matrix of $`X \cdot G^{-1}` is $`G^{-1}`
({forward}`Matrix.smul_transpose_mul_mul_inv_eq_inv`).

Scaling a square matrix by a semifield scalar scales its nonsingular inverse by the inverse scalar
({forward}`Matrix.nonsing_inv_smul`), including at zero and for singular matrices. Given a ring
homomorphism $`f` from $`R` to $`A`, a matrix $`w` with right inverse $`w_{\mathrm{inv}}`, and an
invariance relation
{lean}`∀ {n R A : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing A] (f : R →+* A) (M : Matrix n n R) (v w : Matrix n n A), v * M.map f * w = M.map f`,
the mapped inverse satisfies
{lean}`∀ {n R A : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing A] (f : R →+* A) (M : Matrix n n R) (v w : Matrix n n A), w * M⁻¹.map f * v = M⁻¹.map f`
({forward}`Matrix.mul_map_nonsing_inv_mul`).

When $`\det A` is a unit, multiplying a vector by $`A` and by $`A^{-1}`, in either order, returns it
({forward}`Matrix.mulVec_nonsing_inv_mulVec`, {forward}`Matrix.nonsing_inv_mulVec_mulVec`); for
invertible $`A`, $`A (z - A^{-1} b) = -(b - A z)`
({forward}`Matrix.mulVec_sub_nonsing_inv_mulVec`).

If $`G` is invertible, $`S' \cdot S = 1`, and $`P \cdot M \cdot S' = M` for both $`M = G` and
$`M = A`, then $`G^{-1} \cdot A` commutes with $`S`
({forward}`Matrix.commute_inv_mul_of_mul_mul_eq`).

For a splitting $`A = M - N` with $`M` invertible, $`M^{-1} \cdot A = 1 - M^{-1} \cdot N`
({forward}`Matrix.inv_mul_eq_one_sub_inv_mul`). If $`Q = P + d \cdot N` with $`P` and $`Q`
invertible and $`(P^{-1} N) v = c \cdot v`, then $`(1 + d c) \cdot ((Q^{-1} N) v) = c \cdot v`
({forward}`Matrix.smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul`).

{forward}`LinearMap.toMatrix_ringInverse` identifies the matrix of an endomorphism's ring inverse.

On an index type covered by two distinct indices, the entries of the inverse are those of the
$`2 \times 2` adjugate divided by $`M(a, a) \cdot M(b, b) - M(a, b) \cdot M(b, a)`, stated with this
denominator cleared ({forward}`Matrix.inv_apply_mul_eq_of_eq_or_eq`).

By the cofactor formula, the last diagonal entry of the inverse of a matrix of size $`k + 1` is
{name}`Ring.inverse` of its determinant times its leading principal minor of order $`k`
({forward}`Matrix.inv_apply_last_last`).

For invertible matrices $`A`, $`B` over a linearly ordered field, inverse entries bounded by $`L`
and entrywise difference bounded by $`d` give
$`|A^{-1} i j - B^{-1} i j| \le (\operatorname{card} \iota)^2 L^2 d`
({forward}`Matrix.abs_inv_sub_inv_apply_le`). This estimate supplies the inverse-entry Hölder
modulus. It is adapted from the [KLS
formalization](https://github.com/human-ai-mathematics/kls-lean/tree/e60bc39b18ef691263c66e2dba8d64726f18060d/formalization/FunctionalInequalities/Analysis/Matrix).
-/

public section

namespace Matrix

variable {n R S F : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
  [FunLike F R S] [RingHomClass F R S]

/-- A local ring homomorphism applied entrywise commutes with the inverse of a square matrix. -/
@[simp]
theorem map_nonsing_inv (f : F) [IsLocalHom f] (A : Matrix n n R) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  have hdet : f A.det = (A.map f).det := RingHom.map_det (f : R →+* S) A
  have hadj : A.adjugate.map f = (A.map f).adjugate := RingHom.map_adjugate (f : R →+* S) A
  rw [inv_def, inv_def, ← hdet, ← hadj, ← map_ringInverse f]
  ext i j
  simp

/-- The determinant of the entrywise image under a local ring homomorphism is a unit
if and only if the original determinant is a unit. -/
@[simp]
theorem isUnit_det_map_iff (f : F) [IsLocalHom f] (A : Matrix n n R) :
    IsUnit (A.map f).det ↔ IsUnit A.det := by
  have hdet : f A.det = (A.map f).det := RingHom.map_det (f : R →+* S) A
  rw [← hdet, _root_.isUnit_map_iff]

/-- A local ring homomorphism applied entrywise preserves and reflects invertibility of a square
matrix. Every ring homomorphism from a field to a nontrivial ring is local, so this covers the
casts $`\mathbb{Q} \to \mathbb{R}` and $`\mathbb{R} \to \mathbb{C}`. -/
@[simp]
theorem isUnit_map_iff (f : F) [IsLocalHom f] (A : Matrix n n R) :
    IsUnit (A.map f) ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_det_map_iff]

/-- In a twisted intertwining equation {lean}`H.map f * A = B * H`, replacing {lean}`H` by its
nonsingular inverse interchanges the two coefficient matrices (handling singular {lean}`H` via
$`H^{-1} = 0`). -/
theorem map_nonsing_inv_mul_eq_of_map_mul_eq {G : Type*} [FunLike G R R] [RingHomClass G R R]
    (f : G) {A B H : Matrix n n R} (h : H.map f * A = B * H) :
    H⁻¹.map f * B = A * H⁻¹ := by
  by_cases hH : IsUnit H.det
  · have hleft : H⁻¹.map f * H.map f = 1 := by
      rw [← Matrix.map_mul, nonsing_inv_mul H hH, Matrix.map_one _ (map_zero f) (map_one f)]
    calc
      H⁻¹.map f * B = H⁻¹.map f * (B * H) * H⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hH]
      _ = A * H⁻¹ := by rw [← h, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit H hH, Matrix.map_zero _ (map_zero f),
      Matrix.zero_mul, Matrix.mul_zero]

omit [FunLike F R S] [RingHomClass F R S] in
/-- A local ring homomorphism stays local when applied entrywise to square matrices
({name}`Matrix.isUnit_map_iff`). -/
instance isLocalHom_mapMatrix (f : R →+* S) [IsLocalHom f] :
    IsLocalHom (f.mapMatrix : Matrix n n R →+* Matrix n n S) where
  map_nonunit M hM := (isUnit_map_iff f M).mp hM

/-- Scaling a square matrix by a scalar in a semifield scales its nonsingular inverse by the
inverse scalar (including when the scalar is zero or the matrix is singular). -/
theorem nonsing_inv_smul {n R α : Type*} [Fintype n] [DecidableEq n]
    [Semifield R] [CommRing α] [Module R α] [SMulCommClass R α α] [IsScalarTower R α α]
    (r : R) (A : Matrix n n α) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
  by_cases hr : r = 0
  · simp [hr]
  · by_cases hdet : IsUnit A.det
    · refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul, nonsing_inv_mul A hdet]
    · have hrdet : ¬IsUnit (r • A).det := fun hu ↦ hdet <|
        isUnit_det_of_left_inverse (B := r • (r • A)⁻¹) (by
          rw [smul_mul, ← Matrix.mul_smul, nonsing_inv_mul (r • A) hu])
      rw [nonsing_inv_apply_not_isUnit _ hrdet, nonsing_inv_apply_not_isUnit _ hdet, smul_zero]

/-- Invert an invariance equation {lean}`v * M.map f * w = M.map f` across a ring homomorphism
{lean}`f` when {lean}`w` has a right inverse {lean}`w_inv` (handling singular {lean}`M` via
$`M^{-1} = 0`). -/
theorem mul_map_nonsing_inv_mul {n R A F : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Semiring A] [FunLike F R A] [RingHomClass F R A] (f : F)
    {w w_inv v : Matrix n n A} (hw : w * w_inv = 1) {M : Matrix n n R}
    (hinv : v * M.map f * w = M.map f) :
    w * M⁻¹.map f * v = M⁻¹.map f := by
  by_cases hdet : IsUnit M.det
  · set MA := M.map f
    set MiA := M⁻¹.map f
    have hMMi : MA * MiA = 1 := by
      rw [← Matrix.map_mul, mul_nonsing_inv M hdet, Matrix.map_one _ (map_zero f) (map_one f)]
    have hMiM : MiA * MA = 1 := by
      rw [← Matrix.map_mul, nonsing_inv_mul M hdet, Matrix.map_one _ (map_zero f) (map_one f)]
    have hvM : v * MA = MA * w_inv := by
      calc
        v * MA = v * MA * (w * w_inv) := by rw [hw, Matrix.mul_one]
        _ = (v * MA * w) * w_inv := by simp only [Matrix.mul_assoc]
        _ = MA * w_inv := by rw [hinv]
    have hMiv : MiA * v = w_inv * MiA := by
      calc
        MiA * v = MiA * (v * (MA * MiA)) := by rw [hMMi, Matrix.mul_one]
        _ = (MiA * MA) * w_inv * MiA := by
          rw [← Matrix.mul_assoc v MA MiA, hvM]; simp only [Matrix.mul_assoc]
        _ = w_inv * MiA := by rw [hMiM, Matrix.one_mul]
    calc
      w * MiA * v = w * (MiA * v) := by rw [Matrix.mul_assoc]
      _ = (w * w_inv) * MiA := by rw [hMiv, Matrix.mul_assoc]
      _ = MiA := by rw [hw, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ hdet, Matrix.map_zero _ (map_zero f),
      Matrix.mul_zero, Matrix.zero_mul]

/-- If the column change {lean}`Q` kills {lean}`x` off the pivot columns {lean}`e`, then normalizing
by the inverse of the pivot matrix turns the rows of $`x \cdot Q` into coordinate vectors. -/
theorem inv_submatrix_mul_row_eq_single {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} {x : Matrix (Fin p) ι K} {e : Fin p ↪ ι} {Q : Matrix ι ι K}
    (he : IsUnit (x.submatrix id e).det)
    (hred : ∀ i j, (x * Q) i j = if j ∈ Set.range e then x i j else 0) :
    ((x.submatrix id e)⁻¹ * (x * Q)).row = fun i ↦ Pi.single (e i) 1 := by
  set P := x.submatrix id e
  ext i j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨b, rfl⟩ := hj
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) K ↦ M i b)
      (Matrix.nonsing_inv_mul P he)
    simpa [P, Matrix.mul_apply, hred, Pi.single_apply,
      e.injective.eq_iff, Matrix.one_apply, eq_comm] using h
  · have hz : ∀ b, e b ≠ j := fun b h ↦ hj ⟨b, h⟩
    simp [Matrix.mul_apply, hred, hj, hz, Ne.symm]

/-- Selecting the rows {lean}`e` of an invertible matrix {lean}`Q` and multiplying by $`Q^{-1}`
selects the rows {lean}`e` of the identity matrix. -/
theorem submatrix_id_mul_nonsing_inv {ι m α : Type*} [Fintype ι] [DecidableEq ι] [CommRing α]
    {Q : Matrix ι ι α} (hQ : IsUnit Q.det)
    (e : m → ι) : Q.submatrix e id * Q⁻¹ = (1 : Matrix ι ι α).submatrix e id := by
  rw [← submatrix_id_id Q⁻¹, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    mul_nonsing_inv Q hQ]


/-- A principal block with a single index has as inverse the inverse of its only entry. -/
theorem inv_submatrix_apply_of_subsingleton {ι m K : Type*} [Fintype m] [DecidableEq m]
    [Subsingleton m] [Field K] (Q : Matrix ι ι K) (e : m → ι) (a b : m) :
    (Q.submatrix e e)⁻¹ a b = (Q (e a) (e a))⁻¹ := by
  rw [inv_subsingleton, Subsingleton.elim b a, diagonal_apply_eq, Ring.inverse_eq_inv,
    submatrix_apply]

/-- *The inverse on two indices.* If every index is {lean}`a` or {lean}`b`, with $`a \ne b`, and
{lean}`det M` is a unit, then multiplying the entries of $`M^{-1}` by
$`D = M(a, a) \cdot M(b, b) - M(a, b) \cdot M(b, a)` gives the $`2 \times 2` adjugate:
$`M^{-1}(a, a) \cdot D = M(b, b)`, $`M^{-1}(a, b) \cdot D = -M(a, b)`,
$`M^{-1}(b, a) \cdot D = -M(b, a)` and $`M^{-1}(b, b) \cdot D = M(a, a)`. -/
theorem inv_apply_mul_eq_of_eq_or_eq {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m R}
    (hM : IsUnit M.det) {a b : m} (hab : a ≠ b) (hm : ∀ c, c = a ∨ c = b) :
    M⁻¹ a a * (M a a * M b b - M a b * M b a) = M b b ∧
      M⁻¹ a b * (M a a * M b b - M a b * M b a) = -M a b ∧
      M⁻¹ b a * (M a a * M b b - M a b * M b a) = -M b a ∧
      M⁻¹ b b * (M a a * M b b - M a b * M b a) = M a a := by
  -- The four entries of `M * M⁻¹ = 1`, each a sum over the two indices `a` and `b`.
  have h (c d : m) : M c a * M⁻¹ a d + M c b * M⁻¹ b d = (1 : Matrix m m R) c d := by
    rw [← mul_nonsing_inv M hM, Matrix.mul_apply, Finset.sum_eq_add a b hab
      (fun k _ hk ↦ ((hm k).elim hk.1 hk.2).elim) (by simp) (by simp)]
  have e₁ := h a a
  have e₂ := h a b
  have e₃ := h b a
  have e₄ := h b b
  simp only [one_apply_eq, one_apply_ne hab, one_apply_ne hab.symm] at e₁ e₂ e₃ e₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination M b b * e₁ - M a b * e₃
  · linear_combination M b b * e₂ - M a b * e₄
  · linear_combination M a a * e₃ - M b a * e₁
  · linear_combination M a a * e₄ - M b a * e₂

/-- *Corner entry of the inverse.* For a square matrix {lean}`A` of size $`k + 1`, the last diagonal
entry of $`A^{-1}` is {lean}`Ring.inverse (det A)` times the leading principal minor of order
{lean}`k`; over a field this is the minor divided by {lean}`det A`. Both sides are $`0` when
{lean}`det A` is not a unit. -/
theorem inv_apply_last_last {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A⁻¹ (Fin.last k) (Fin.last k) =
      Ring.inverse A.det * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  simp [inv_def, adjugate_last_last_eq_det_submatrix_castSucc]

/-- If {lean}`L` has unit determinant and $`L \cdot L^T = M \cdot M^T`, then $`L^{-1} \cdot M` is
orthogonal: $`(L^{-1} \cdot M) \cdot (L^{-1} \cdot M)^T = 1`. -/
theorem inv_mul_mul_transpose_inv_mul_eq_one {L M : Matrix n n R} (hLdet : IsUnit L.det)
    (hgram : L * Lᵀ = M * Mᵀ) : (L⁻¹ * M) * (L⁻¹ * M)ᵀ = 1 := by
  have hLinvt_right : Lᵀ * L⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul L hLdet, transpose_one]
  rw [transpose_mul]
  calc
    (L⁻¹ * M) * (Mᵀ * L⁻¹ᵀ) = L⁻¹ * (M * Mᵀ) * L⁻¹ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = L⁻¹ * (L * Lᵀ) * L⁻¹ᵀ := by rw [← hgram]
    _ = (L⁻¹ * L) * (Lᵀ * L⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul L hLdet, hLinvt_right, Matrix.one_mul]

/-- The scaled Gram matrix of the dual design is the inverse of the original scaled Gram
matrix. This also holds for singular Gram matrices, where the inverse is zero. -/
theorem smul_transpose_mul_mul_inv_eq_inv {m : Type*} [Fintype m] (X : Matrix m n R) (a : R) :
    let G := a • (Xᵀ * X)
    a • ((X * G⁻¹)ᵀ * (X * G⁻¹)) = G⁻¹ := by
  intro G
  have hG : G.IsSymm := (isSymm_transpose_mul_self X).smul a
  calc
    _ = G⁻¹ * G * G⁻¹ := by
      rw [transpose_mul, hG.inv.eq]
      simp only [G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
      rcases G.nonsing_inv_cancel_or_zero with h | h <;> simp [h]

/-- Multiplying a vector by $`A^{-1}` and then by {lean}`A` returns it, when {lean}`det A` is a
unit. -/
theorem mulVec_nonsing_inv_mulVec {A : Matrix n n R} (h : IsUnit A.det) (v : n → R) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv A h, one_mulVec]

/-- Multiplying a vector by {lean}`A` and then by $`A^{-1}` returns it, when {lean}`det A` is a
unit. -/
theorem nonsing_inv_mulVec_mulVec {A : Matrix n n R} (h : IsUnit A.det) (v : n → R) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul A h, one_mulVec]

/-- For invertible {lean}`A`, multiplying the error {lean}`z - A⁻¹ *ᵥ b` by {lean}`A` gives minus
the residual {lean}`b - A *ᵥ z`. -/
theorem mulVec_sub_nonsing_inv_mulVec {A : Matrix n n R} (hA : IsUnit A) (z b : n → R) :
    A *ᵥ (z - A⁻¹ *ᵥ b) = -(b - A *ᵥ z) := by
  rw [mulVec_sub, mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).1 hA), neg_sub]

/-- For a splitting $`A = M - N` with {lean}`M` invertible, $`M^{-1} \cdot A = 1 - M^{-1} \cdot N`.
-/
theorem inv_mul_eq_one_sub_inv_mul {A M N : Matrix n n R} (hAMN : A = M - N) (hM : IsUnit M) :
    M⁻¹ * A = 1 - M⁻¹ * N := by
  rw [hAMN, Matrix.mul_sub, nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).1 hM)]

/-- Let $`Q = P + d \cdot N` with {lean}`P` and {lean}`Q` invertible. If {lean}`v` is an eigenvector
of $`P^{-1} \cdot N` for {lean}`c`, then {lean}`(1 + d * c) • ((Q⁻¹ * N) *ᵥ v) = c • v`. When
$`1 + d \cdot c` is a unit $`u`, {lean}`v` is therefore an eigenvector of $`Q^{-1} \cdot N` for
$`u^{-1} \cdot c`. -/
theorem smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul {P Q N : Matrix n n R} {d c : R}
    {v : n → R} (hP : IsUnit P) (hQ : IsUnit Q) (hQP : Q = P + d • N)
    (hv : (P⁻¹ * N) *ᵥ v = c • v) :
    (1 + d * c) • ((Q⁻¹ * N) *ᵥ v) = c • v := by
  have hNv : N *ᵥ v = c • (P *ᵥ v) := by
    rw [← mulVec_smul, ← hv, ← mulVec_mulVec,
      mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det P).1 hP)]
  have hQv : Q *ᵥ v = (1 + d * c) • (P *ᵥ v) := by
    rw [hQP, add_mulVec, smul_mulVec, hNv, smul_smul, add_smul, one_smul]
  rw [← mulVec_mulVec, hNv, mulVec_smul, smul_comm, ← mulVec_smul, ← hQv,
    nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det Q).1 hQ)]

end Matrix

namespace LinearMap

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommMonoid M] [Module R M]

/-- The matrix of the ring inverse of an endomorphism is the inverse of its matrix. -/
theorem toMatrix_ringInverse (b : Module.Basis ι R M) (A : M →ₗ[R] M) :
    toMatrix b b (Ring.inverse A) = (toMatrix b b A)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  simpa only [toMatrixAlgEquiv, AlgEquiv.ofLinearEquiv_apply] using
    map_ringInverse (toMatrixAlgEquiv b) A

end LinearMap

section InverseBound

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/--
*Entrywise modulus of the inverse.* For invertible {lean}`A`, {lean}`B` over a linearly ordered
field whose inverse entries are bounded by {lean}`L` and whose entrywise difference is bounded by
{lean}`d`, $`|A^{-1}_{ij} - B^{-1}_{ij}| \le n^2 L^2 d` with $`n = \operatorname{card} \iota`. -/
theorem Matrix.abs_inv_sub_inv_apply_le {A B : Matrix ι ι R} {L d : R}
    (hA : IsUnit A) (hB : IsUnit B)
    (ha : ∀ i j, |A⁻¹ i j| ≤ L) (hb : ∀ i j, |B⁻¹ i j| ≤ L)
    (hab : ∀ i j, |A i j - B i j| ≤ d) (i j : ι) :
    |A⁻¹ i j - B⁻¹ i j| ≤ (Fintype.card ι : R) ^ 2 * L ^ 2 * d := by
  classical
  have hL : 0 ≤ L := (abs_nonneg _).trans (ha i i)
  have hd : 0 ≤ d := (abs_nonneg _).trans (hab i i)
  have hi : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := Matrix.inv_sub_inv ⟨fun _ => hB, fun _ => hA⟩
  calc
    |A⁻¹ i j - B⁻¹ i j| = |∑ k : ι, ∑ l : ι, A⁻¹ i l * (B l k - A l k) * B⁻¹ k j| := by
      rw [← Matrix.sub_apply, hi]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
    _ ≤ ∑ k : ι, ∑ l : ι, |A⁻¹ i l * (B l k - A l k) * B⁻¹ k j| := by
      exact
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _k : ι, ∑ _l : ι, L * d * L := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_mul, abs_sub_comm (B l k) (A l k)]
      exact
        mul_le_mul (mul_le_mul (ha i l) (hab l k) (abs_nonneg _) hL) (hb k j) (abs_nonneg _)
          (mul_nonneg hL hd)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end InverseBound

/-- Composing a rectangular intertwiner with the inverse of an invertible intertwiner
gives an intertwiner between their sources. -/
public theorem Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul {m n l k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype l] [CommRing R]
    {F : Matrix m m R} {F' : Matrix n n R} {A B : Matrix n m R}
    {G : Matrix m k R} {G' : Matrix n l R} {C : Matrix l k R}
    (hf : F' * B = A * F) (hg : G' * C = A * G) (hF : IsUnit F.det) (hF' : IsUnit F'.det) :
    (F'⁻¹ * G') * C = B * (F⁻¹ * G) := by
  have hinv := congrArg (fun M ↦ F'⁻¹ * M * F⁻¹) hf
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hF', Matrix.mul_assoc _ (A * F),
    Matrix.mul_nonsing_inv_cancel_right _ _ hF] at hinv
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, ← hinv, Matrix.mul_assoc]

/-- If {lean}`G` is invertible, $`S' \cdot S = 1`, and both {lean}`G` and {lean}`A` are preserved
under $`M \mapsto P \cdot M \cdot S'`, then $`G^{-1} \cdot A` commutes with {lean}`S`. -/
theorem Matrix.commute_inv_mul_of_mul_mul_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {G A S S' P : Matrix ι ι R}
    (hG : IsUnit G.det) (hS : S' * S = 1) (hG_inv : P * G * S' = G) (hA_inv : P * A * S' = A) :
    (G⁻¹ * A) * S = S * (G⁻¹ * A) := by
  have hG_comm : P * G = G * S := by
    calc P * G = (P * G * S') * S := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = G * S := by rw [hG_inv]
  have hA_comm : P * A = A * S := by
    calc P * A = (P * A * S') * S := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = A * S := by rw [hA_inv]
  exact Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul hG_comm.symm hA_comm.symm hG hG
