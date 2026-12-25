/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Placing a square matrix in the upper-left block of the next size

A square matrix of size $`n` becomes one of size $`n + 1` by putting it in the upper-left block and
filling the last row and column with those of the identity matrix. This file builds that map,
{forward}`Matrix.blockSucc`, and shows it is multiplicative, unital and injective, and that it
leaves the determinant unchanged while adding $`1` to the trace.

The construction is written with {name}`Fin.snoc` rather than as {name}`Matrix.fromBlocks` with
blocks $`M`, $`0`, $`0`, $`1` reindexed along {name}`finSumFinEquiv`, because
{forward_lean}`Fin (n + 1)` is the index type the general linear groups and their standard
representations are stated over: a {forward_lean}`Fin n ⊕ Fin 1` presentation would have to be
reindexed away again at once.

{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ` deduces from this the
*block inclusion*
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ")}`TauCeti.glBlockSucc`,
a monoid homomorphism from $`\operatorname{GL}(\operatorname{Fin}(n), k)` to
$`\operatorname{GL}(\operatorname{Fin}(n + 1), k)`, the embedding that fixes the last basis vector.

## Main definitions

* {forward}`Matrix.blockSucc`: a square matrix placed in the upper-left block of the next size, with
  the last row and column of the identity matrix.
* {forward}`Matrix.blockSuccMonoidHom`: the same map, bundled as a monoid homomorphism. It is _not_
  additive: the last diagonal entry is $`1` for every $`M`, so {forward}`Matrix.blockSucc` of $`0`
  is not $`0`.

## Main results

* {forward}`Matrix.submatrix_blockSucc_castSucc`: the upper-left block of the extension is the
  original matrix.
* {forward}`Matrix.map_blockSucc`: extending a matrix commutes with ring homomorphisms of its
  entries.
* {forward}`Matrix.blockSucc_mulVec`: the extended matrix acts on the first $`n` coordinates by $`M`
  and fixes the last one.
* {forward}`Matrix.transpose_blockSucc`: extending a matrix commutes with transposing it, the last
  row and column of the identity matrix being exchanged with each other.
* {forward}`Matrix.conjTranspose_blockSucc`: the same for the conjugate transpose.
* {forward}`Matrix.blockSucc_mul_diagonal_snoc`: {forward}`Matrix.blockSucc` of $`M` commutes
  with {forward_lean (ns := Matrix)}`diagonal (Fin.snoc 1 s)`.
* {forward}`Matrix.trace_blockSucc` and {forward}`Matrix.det_blockSucc`: the trace grows by one and
  the determinant is unchanged.
-/

public section

universe u

namespace Matrix

variable {k : Type u} {n : ℕ}

section Semiring

variable [Semiring k]

/-- A square matrix of size {lean}`n`, placed in the upper-left block of a square matrix of size
$`n + 1` whose last row and column are those of the identity matrix. -/
def blockSucc (M : Matrix (Fin n) (Fin n) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  .of (Fin.snoc (fun i => Fin.snoc (M i) 0) (Fin.snoc 0 1))

@[simp]
theorem blockSucc_castSucc_castSucc (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    blockSucc M i.castSucc j.castSucc = M i j := by
  simp [blockSucc]

@[simp]
theorem blockSucc_castSucc_last (M : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    blockSucc M i.castSucc (Fin.last n) = 0 := by
  simp [blockSucc]

@[simp]
theorem blockSucc_last_castSucc (M : Matrix (Fin n) (Fin n) k) (j : Fin n) :
    blockSucc M (Fin.last n) j.castSucc = 0 := by
  simp [blockSucc]

@[simp]
theorem blockSucc_last_last (M : Matrix (Fin n) (Fin n) k) :
    blockSucc M (Fin.last n) (Fin.last n) = 1 := by
  simp [blockSucc]

/-- The upper-left block of the extension of a matrix is the matrix itself. -/
@[simp]
theorem submatrix_blockSucc_castSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).submatrix Fin.castSucc Fin.castSucc = M := by
  ext i j
  simp

@[simp]
theorem blockSucc_one : blockSucc (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [(Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last i).ne]
    | cast j => simp [Matrix.one_apply, Fin.castSucc_inj]

/-- The image of stabilization consists of matrices whose last row and column
agree with those of the identity matrix. -/
theorem range_blockSucc :
    Set.range (blockSucc (k := k) (n := n)) =
      {M | M (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n)} ∩
      {M | Mᵀ (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n)} := by
  ext M
  constructor
  · rintro ⟨A, rfl⟩
    constructor <;> funext i <;> induction i using Fin.lastCases <;>
      simp [Ne.symm (Fin.castSucc_ne_last _)]
  · rintro ⟨hr, hc⟩
    refine ⟨M.submatrix Fin.castSucc Fin.castSucc, ?_⟩
    ext i j
    induction i using Fin.lastCases with
    | last =>
      rw [congrFun hr j]
      induction j using Fin.lastCases <;> simp [Ne.symm (Fin.castSucc_ne_last _)]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [Ne.symm (Fin.castSucc_ne_last _)] using (congrFun hc i.castSucc).symm
      | cast j => simp

/-- *Extending a matrix commutes with applying a ring homomorphism to its entries*, since the
new entries $`0` and $`1` are preserved. -/
@[simp]
theorem map_blockSucc {l : Type*} [Semiring l] {F : Type*} [FunLike F k l] [RingHomClass F k l]
    (f : F) (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).map f = blockSucc (M.map f) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Applying a ring homomorphism entrywise to {lean}`diagonal (Fin.snoc 1 s)` maps only the last
diagonal entry {lean}`s`. -/
theorem map_diagonal_snoc_one {l : Type*} [Semiring l] {F : Type*} [FunLike F k l]
    [RingHomClass F k l] (f : F) (s : k) :
    (diagonal (Fin.snoc (1 : Fin n → k) s)).map f = diagonal (Fin.snoc 1 (f s)) := by
  rw [Matrix.diagonal_map (map_zero f)]
  exact congrArg diagonal ((Fin.comp_snoc f 1 s).trans (by rw [map_comp_one]))

/-- *Extending a matrix commutes with transposing it*: the last row and the last column of
{lean}`Matrix.blockSucc M` are those of the identity matrix, so transposing exchanges them with each
other and transposes the upper-left block.  This is what carries orthogonality of a matrix to
orthogonality of its extension. -/
@[simp]
theorem transpose_blockSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M)ᵀ = blockSucc Mᵀ := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Extending a matrix commutes with taking its conjugate transpose, the last row and column being
those of the identity matrix.  This carries the contravariance of the conjugate transpose along the
block inclusion. -/
@[simp]
theorem conjTranspose_blockSucc [StarRing k] (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M)ᴴ = blockSucc Mᴴ := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Extending a product is the product of the extensions: the last row and column of
{lean}`Matrix.blockSucc M` are those of the identity matrix, so the extra index contributes only its
own diagonal entry. This is what makes {forward}`Matrix.blockSuccMonoidHom` and hence the block
inclusion
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ")}`TauCeti.glBlockSucc`
multiplicative. -/
theorem blockSucc_mul (M N : Matrix (Fin n) (Fin n) k) :
    blockSucc (M * N) = blockSucc M * blockSucc N := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [Matrix.mul_apply]

/-- {lean}`Matrix.blockSucc M` commutes with the diagonal matrix
$`\operatorname{diag}(1, \ldots, 1, s)` scaling the last coordinate by {lean}`s`. -/
theorem blockSucc_mul_diagonal_snoc (M : Matrix (Fin n) (Fin n) k) (s : k) :
    blockSucc M * diagonal (Fin.snoc 1 s) = diagonal (Fin.snoc 1 s) * blockSucc M := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- The upper-left block embedding of matrices, bundled as a monoid homomorphism. It is unital
because the last row and column of $`\operatorname{blockSucc}(M)` are those of the identity matrix,
and for the same reason it is not additive. -/
def blockSuccMonoidHom (k : Type u) (n : ℕ) [Semiring k] :
    Matrix (Fin n) (Fin n) k →* Matrix (Fin (n + 1)) (Fin (n + 1)) k where
  toFun := blockSucc
  map_one' := blockSucc_one
  map_mul' := blockSucc_mul

@[simp]
theorem blockSuccMonoidHom_apply (M : Matrix (Fin n) (Fin n) k) :
    blockSuccMonoidHom k n M = blockSucc M :=
  (rfl)

/-- Extending a matrix loses no information: {name}`Matrix.blockSucc` is injective, because the
upper-left block of $`\operatorname{blockSucc}(M)` is $`M`. Use it to transfer an equation between
extended matrices back to the original size;
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ")}`TauCeti.glBlockSucc_injective`
is the group-level form. -/
theorem blockSucc_injective : Function.Injective (blockSucc (k := k) (n := n)) := by
  intro M N h
  ext i j
  simpa using congrArg (fun A => A i.castSucc j.castSucc) h

/-- The extended matrix acts by {lean}`M` on the first {lean}`n` coordinates and fixes the last one.
-/
@[simp]
theorem blockSucc_mulVec (M : Matrix (Fin n) (Fin n) k) (v : Fin (n + 1) → k) :
    blockSucc M *ᵥ v = Fin.snoc (M *ᵥ Fin.init v) (v (Fin.last n)) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Matrix.mulVec, dotProduct, Fin.init]

/-- Extending a matrix adds $`1` to its trace: the new diagonal entry is the last diagonal entry of
the identity matrix. -/
@[simp]
theorem trace_blockSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).trace = M.trace + 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_castSucc]

end Semiring

section CommRing

variable [CommRing k]

/-- Extending a matrix leaves its determinant unchanged, so it takes matrices of determinant $`1`
to matrices of determinant $`1`. -/
@[simp]
theorem det_blockSucc (M : Matrix (Fin n) (Fin n) k) : (blockSucc M).det = M.det := by
  have hsub : (blockSucc M).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = M := by
    ext i j
    simp
  rw [Matrix.det_succ_row _ (Fin.last n),
    Finset.sum_eq_single (Fin.last n) (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [hsub, blockSucc_last_last, mul_one, Fin.val_last,
      Even.neg_one_pow (⟨n, rfl⟩ : Even (n + n)), one_mul]
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    simp

end CommRing

end Matrix
