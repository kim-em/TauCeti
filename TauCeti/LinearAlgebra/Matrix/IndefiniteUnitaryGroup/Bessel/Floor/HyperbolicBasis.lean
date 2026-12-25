/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperbolic bases of the floors

Let $`A` be a commutative ring with involution and $`T` a matrix on a finite type $`\mu`. A
*hyperbolic basis* of $`A^{\mu}` for $`T` ({forward}`TauCeti.HyperbolicBasis`) is a matrix $`F` with
as many columns as rows whose columns have the Gram matrix
$`\operatorname{splitGram}(1, \operatorname{splitGram}(m, 1))`: a first hyperbolic pair, $`m` more
pairs and an orthonormal part indexed by $`\iota`. Its columns give frames with the Gram relations
of a $`\operatorname{IsotropicSplitting}(T, 1, \operatorname{Fin}(1) \oplus \operatorname{Fin}(m))`,
but in the order of {name}`TauCeti.splitGram`, the one in which the Gram matrix of
{forward (full := TauCeti.HyperbolicBasis.floorBasis)}`floorBasis` below comes out. An isotropic
splitting moreover assumes $`T` hermitian and its core invertible; here $`T` is arbitrary.

On $`A^{\operatorname{SplitIndex}(\varrho, \mu)}` with the split form
$`\operatorname{splitGram}(\varrho, T)`, let $`V_b`, for $`b \le \varrho`, be the span of the middle
block and the pairs $`e_a`, $`e^*_a` with $`b \le a`. The matrix
$`\operatorname{floorBasis}(F, \varrho, b)` has as columns the vectors of $`F`, extended by zero,
and these pairs. Its Gram matrix again consists of hyperbolic planes and the identity on $`\iota`.
That its columns are a basis of $`V_b` is not proved here.

## Main definitions

* {forward}`TauCeti.HyperbolicBasis`: a hyperbolic basis of $`A^{\mu}` for $`T`.
* {forward}`TauCeti.FloorIndex`, {forward}`TauCeti.FloorPairs`: the indices $`a` of the pairs
  $`e_a`, $`e^*_a` in $`V_b`, and the indices of the hyperbolic pairs of $`V_b` after the first.
* {forward}`TauCeti.HyperbolicBasis.floorIncl`, {forward}`TauCeti.HyperbolicBasis.floorOrder`: the
  indices of the coordinates of $`V_b`, and the order of the columns of
  $`\operatorname{floorBasis}(F)`.
* {forward}`TauCeti.HyperbolicBasis.middleVector`: a vector of $`F`, extended by zero.
* {forward}`TauCeti.HyperbolicBasis.floorBasis`: the matrix of the vectors of $`F` and the pairs
  $`e_a`, $`e^*_a` with $`b \le a`.

## Main results

* {forward}`TauCeti.HyperbolicBasis.col_floorBasis`: the columns of
  $`\operatorname{floorBasis}(F, \varrho, b)`, with a {tactic}`simp` lemma for each kind of column.
* {forward}`TauCeti.HyperbolicBasis.floorBasis_apply_eq_zero`,
  {forward}`TauCeti.HyperbolicBasis.floorBasis_mulVec_apply_eq_zero`: for $`b \le \varrho` these
  columns and their linear combinations lie in $`V_b`.
* {forward}`TauCeti.HyperbolicBasis.gram_floorBasis`: the Gram matrix of
  $`\operatorname{floorBasis}(F, \varrho, b)`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean][FloorMeasures], declarations the source's
counterpart of {forward}`TauCeti.HyperbolicBasis`, the source's counterpart of
{forward}`TauCeti.FloorPairs`, the source's counterpart of
{forward}`TauCeti.HyperbolicBasis.middleVector`, the source's counterpart of
{forward}`TauCeti.HyperbolicBasis.floorBasis`, the source's counterpart of
{forward}`TauCeti.HyperbolicBasis.col_floorBasis` and the source's counterpart of
{forward}`TauCeti.HyperbolicBasis.gram_floorBasis`. {forward}`TauCeti.FloorIndex`,
{forward}`TauCeti.HyperbolicBasis.floorIncl` and {forward}`TauCeti.HyperbolicBasis.floorOrder` are
the local definitions of grh-lean's
{forward (full := TauCeti.HyperbolicBasis.floorBasis)}`floorBasis`. The first pair of a hyperbolic
basis is indexed as in {name}`TauCeti.splitGram` with first argument $`1`, grh-lean's
$`\operatorname{inclMatrix}(A, f)` is
{forward_lean (ns := TauCeti)}`(1 : Matrix _ _ A).submatrix id f`, and the field on the modulus
of the determinant, which concerns only volumes, is left to the statements that need it.

[FloorMeasures]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean
-/

public section

open Matrix Function

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A]

/-- A *hyperbolic basis* of $`A^{\mu}` for the Gram matrix {lean}`T`: a matrix with as many columns
as rows ({forward (full := TauCeti.HyperbolicBasis.card_eq)}`card_eq`) whose columns have Gram
matrix $`\operatorname{splitGram}(1, \operatorname{splitGram}(m, 1))`, that is a first hyperbolic
pair, {lean}`m` more pairs and an orthonormal part indexed by {lean}`ι`. As this Gram matrix is
invertible, {forward (full := TauCeti.HyperbolicBasis.basisMatrix)}`basisMatrix` has a left inverse;
as {lean}`A` is commutative and {forward (full := TauCeti.HyperbolicBasis.card_eq)}`card_eq` holds,
it is invertible, so its columns are a basis. -/
structure HyperbolicBasis {μ : Type*} [Fintype μ] (T : Matrix μ μ A) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (m : ℕ) where
  /-- The matrix whose columns are the basis vectors. -/
  basisMatrix : Matrix μ (SplitIndex 1 (SplitIndex m ι)) A
  /-- The Gram matrix of the basis for {lean}`T`: $`m + 1` hyperbolic planes and an orthonormal
  part. -/
  gram_eq : basisMatrixᴴ * T * basisMatrix = splitGram 1 (splitGram m (1 : Matrix ι ι A))
  /-- The number of basis vectors is the dimension. -/
  card_eq : Fintype.card μ = Fintype.card (SplitIndex 1 (SplitIndex m ι))

/-- The indices $`a < \varrho` with $`b \le a`: the hyperbolic pairs $`e_a`, $`e^*_a` of the split
form that lie in $`V_b`. -/
abbrev FloorIndex (ϱ b : ℕ) : Type := {a : Fin ϱ // b ≤ (a : ℕ)}

/-- The indices of the hyperbolic pairs of $`V_b` after the first: {lean}`m` pairs of a hyperbolic
basis of the middle block, and the pairs $`e_a`, $`e^*_a` with $`b \le a`. -/
abbrev FloorPairs (ϱ b m : ℕ) : Type := Fin m ⊕ FloorIndex ϱ b

namespace HyperbolicBasis

/-! ### The indices of $`V_b` -/

section Index

variable {μ ι : Type*} {m ϱ : ℕ} (b : ℕ)

variable (μ ϱ) in
/-- The indices of the coordinates of $`V_b`: the middle block, then the $`e_a` and the $`e^*_a`
with $`b \le a`. -/
def floorIncl : μ ⊕ FloorIndex ϱ b ⊕ FloorIndex ϱ b → SplitIndex ϱ μ :=
  Sum.elim (fun i ↦ .inr (.inl i)) (Sum.elim (fun a ↦ .inl a.val) fun a ↦ .inr (.inr a.val))

@[simp]
theorem floorIncl_inl (i : μ) : floorIncl μ ϱ b (.inl i) = .inr (.inl i) := (rfl)

@[simp]
theorem floorIncl_inr_inl (a : FloorIndex ϱ b) : floorIncl μ ϱ b (.inr (.inl a)) = .inl a.val :=
  (rfl)

@[simp]
theorem floorIncl_inr_inr (a : FloorIndex ϱ b) :
    floorIncl μ ϱ b (.inr (.inr a)) = .inr (.inr a.val) := (rfl)

/-- {lean}`floorIncl μ ϱ b` enumerates the coordinates of $`V_b` without repetition. -/
theorem floorIncl_injective : Injective (floorIncl μ ϱ b) := by
  rintro (i | a | a) (j | c | c) <;> simp [Subtype.ext_iff]

variable (ι m ϱ) in
/-- The order of the columns of {forward}`floorBasis`: the first pair of a hyperbolic basis of the
middle block encloses the first vectors of the other pairs, then the $`e_a`, the orthonormal part,
the second vectors of the other pairs, and the $`e^*_a`. -/
def floorOrder : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) ≃
    SplitIndex 1 (SplitIndex m ι) ⊕ FloorIndex ϱ b ⊕ FloorIndex ϱ b where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl (.inl c))) => .inl (.inr (.inl (.inl c)))
    | .inr (.inl (.inl (.inr a))) => .inr (.inl a)
    | .inr (.inl (.inr (.inl i))) => .inl (.inr (.inl (.inr (.inl i))))
    | .inr (.inl (.inr (.inr (.inl c)))) => .inl (.inr (.inl (.inr (.inr c))))
    | .inr (.inl (.inr (.inr (.inr a)))) => .inr (.inr a)
    | .inr (.inr a) => .inl (.inr (.inr a))
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (.inl (.inl c))) => .inr (.inl (.inl (.inl c)))
    | .inl (.inr (.inl (.inr (.inl i)))) => .inr (.inl (.inr (.inl i)))
    | .inl (.inr (.inl (.inr (.inr c)))) => .inr (.inl (.inr (.inr (.inl c))))
    | .inl (.inr (.inr a)) => .inr (.inr a)
    | .inr (.inl a) => .inr (.inl (.inl (.inr a)))
    | .inr (.inr a) => .inr (.inl (.inr (.inr (.inr a))))
  left_inv := by rintro (_ | ((_ | _) | _ | _ | _) | _) <;> rfl
  right_inv := by rintro ((_ | (_ | _ | _) | _) | _ | _) <;> rfl

@[simp]
theorem floorOrder_first (a : Fin 1) :
    floorOrder ι m ϱ b (.inl a) = .inl (.inl a) := (rfl)

@[simp]
theorem floorOrder_left (c : Fin m) :
    floorOrder ι m ϱ b (.inr (.inl (.inl (.inl c)))) = .inl (.inr (.inl (.inl c))) := (rfl)

@[simp]
theorem floorOrder_e (a : FloorIndex ϱ b) :
    floorOrder ι m ϱ b (.inr (.inl (.inl (.inr a)))) = .inr (.inl a) := (rfl)

@[simp]
theorem floorOrder_core (i : ι) :
    floorOrder ι m ϱ b (.inr (.inl (.inr (.inl i)))) = .inl (.inr (.inl (.inr (.inl i)))) := (rfl)

@[simp]
theorem floorOrder_right (c : Fin m) :
    floorOrder ι m ϱ b (.inr (.inl (.inr (.inr (.inl c))))) =
      .inl (.inr (.inl (.inr (.inr c)))) := (rfl)

@[simp]
theorem floorOrder_eStar (a : FloorIndex ϱ b) :
    floorOrder ι m ϱ b (.inr (.inl (.inr (.inr (.inr a))))) = .inr (.inr a) := (rfl)

@[simp]
theorem floorOrder_last (a : Fin 1) :
    floorOrder ι m ϱ b (.inr (.inr a)) = .inl (.inr (.inr a)) := (rfl)

@[simp]
theorem floorOrder_symm_first (a : Fin 1) :
    (floorOrder ι m ϱ b).symm (.inl (.inl a)) = .inl a := (rfl)

@[simp]
theorem floorOrder_symm_left (c : Fin m) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inl (.inl c)))) = .inr (.inl (.inl (.inl c))) := (rfl)

@[simp]
theorem floorOrder_symm_e (a : FloorIndex ϱ b) :
    (floorOrder ι m ϱ b).symm (.inr (.inl a)) = .inr (.inl (.inl (.inr a))) := (rfl)

@[simp]
theorem floorOrder_symm_core (i : ι) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inl (.inr (.inl i))))) =
      .inr (.inl (.inr (.inl i))) := (rfl)

@[simp]
theorem floorOrder_symm_right (c : Fin m) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inl (.inr (.inr c))))) =
      .inr (.inl (.inr (.inr (.inl c)))) := (rfl)

@[simp]
theorem floorOrder_symm_eStar (a : FloorIndex ϱ b) :
    (floorOrder ι m ϱ b).symm (.inr (.inr a)) = .inr (.inl (.inr (.inr (.inr a)))) := (rfl)

@[simp]
theorem floorOrder_symm_last (a : Fin 1) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inr a))) = .inr (.inr a) := (rfl)

end Index

/-! ### The matrix of the vectors of $`V_b` -/

variable {μ ι : Type*} [Fintype μ] [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m ϱ : ℕ}
  (F : HyperbolicBasis T ι m) (b : ℕ)

/-- The vector of index {lean}`j` of the basis {lean}`F` of the middle block, extended by zero to
the coordinates of the $`e_a` and the $`e^*_a`. -/
def middleVector (j : SplitIndex 1 (SplitIndex m ι)) : SplitIndex ϱ μ → A :=
  Sum.elim 0 (Sum.elim (F.basisMatrix · j) 0)

@[simp]
theorem middleVector_inl (j : SplitIndex 1 (SplitIndex m ι)) (a : Fin ϱ) :
    F.middleVector (ϱ := ϱ) j (.inl a) = 0 := (rfl)

@[simp]
theorem middleVector_inr_inl (j : SplitIndex 1 (SplitIndex m ι)) (i : μ) :
    F.middleVector (ϱ := ϱ) j (.inr (.inl i)) = F.basisMatrix i j := (rfl)

@[simp]
theorem middleVector_inr_inr (j : SplitIndex 1 (SplitIndex m ι)) (a : Fin ϱ) :
    F.middleVector (ϱ := ϱ) j (.inr (.inr a)) = 0 := (rfl)

variable [DecidableEq μ]

variable (ϱ) in
/-- The matrix whose columns are the vectors of the basis {lean}`F` of the middle block, extended by
zero, and the pairs $`e_a`, $`e^*_a` with $`b \le a`: the block matrix of {lean}`F.basisMatrix` and
the identity on these pairs, with its rows placed among the indices of the split form and its
columns reordered by {name}`floorOrder`. Its Gram matrix is computed in {forward}`gram_floorBasis`.
-/
def floorBasis :
    Matrix (SplitIndex ϱ μ) (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) A :=
  ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) *
    fromBlocks F.basisMatrix 0 0 1).submatrix id (floorOrder ι m ϱ b)

/-- The matrix {lean}`F.floorBasis ϱ b` as a product: the block matrix of {lean}`F.basisMatrix` and
the identity on the pairs $`e_a`, $`e^*_a` with $`b \le a`, its rows placed by {name}`floorIncl` and
its columns reordered by {name}`floorOrder`. -/
theorem floorBasis_def : F.floorBasis ϱ b =
    ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) *
      fromBlocks F.basisMatrix 0 0 1).submatrix id (floorOrder ι m ϱ b) := (rfl)

/-- The column {lean}`j` of {lean}`F.floorBasis ϱ b` is the vector of {lean}`F` or the basis vector
$`e_a`, $`e^*_a` that {name}`floorOrder` puts in place {lean}`j`. The {tactic}`simp` lemmas below
evaluate it on each kind of index. -/
theorem col_floorBasis (j : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) :
    (F.floorBasis ϱ b).col j =
      Sum.elim F.middleVector (fun a ↦ Pi.single (floorIncl μ ϱ b (.inr a)) 1)
        (floorOrder ι m ϱ b j) := by
  have h_sum (k : Fin ϱ) (a : FloorIndex ϱ b) :
      (∑ x : FloorIndex ϱ b, if k = ↑x then if (x : Fin ϱ) = ↑a then (1 : A) else 0 else 0) =
        if k = ↑a then 1 else 0 := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Subtype.coe_ne_coe.2 hx]) (by simp)]
    simp
  ext k
  rw [floorBasis, col_apply, submatrix_apply, id]
  generalize floorOrder ι m ϱ b j = j'
  rcases j' with j' | a | a <;> rcases k with k | k | k <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, Fintype.sum_sum_type,
      Subtype.ext_iff, h_sum]

@[simp]
theorem col_floorBasis_first (a : Fin 1) :
    (F.floorBasis ϱ b).col (.inl a) = F.middleVector (.inl a) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_left (c : Fin m) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inl (.inl c)))) =
      F.middleVector (.inr (.inl (.inl c))) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_e (a : FloorIndex ϱ b) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inl (.inr a)))) = Pi.single (.inl a.val) 1 := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_core (i : ι) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inr (.inl i)))) =
      F.middleVector (.inr (.inl (.inr (.inl i)))) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_right (c : Fin m) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inr (.inr (.inl c))))) =
      F.middleVector (.inr (.inl (.inr (.inr c)))) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_eStar (a : FloorIndex ϱ b) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inr (.inr (.inr a))))) =
      Pi.single (.inr (.inr a.val)) 1 := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_last (a : Fin 1) :
    (F.floorBasis ϱ b).col (.inr (.inr a)) = F.middleVector (.inr (.inr a)) := by
  simp [col_floorBasis]

/-- For $`b \le \varrho` the columns of {lean}`F.floorBasis ϱ b` lie in $`V_b`: their coordinates of
floor below {lean}`b` vanish. -/
theorem floorBasis_apply_eq_zero {b : ℕ} (hb : b ≤ ϱ) {i : SplitIndex ϱ μ}
    (hi : splitFloor i < b) (j : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) :
    F.floorBasis ϱ b i j = 0 := by
  have h_ne {a : Fin ϱ} (ha : (a : ℕ) < b) (c : FloorIndex ϱ b) : a ≠ c.val := by
    rintro rfl
    exact absurd c.property ha.not_ge
  refine (Matrix.col_apply ..).symm.trans ?_
  rw [F.col_floorBasis]
  generalize floorOrder ι m ϱ b j = j'
  rcases i with a | i | a
  · have := h_ne (by simpa using hi)
    rcases j' with j' | c | c <;> simp [this]
  · exact absurd hb (by simpa using hi)
  · have := h_ne (by simpa using hi)
    rcases j' with j' | c | c <;> simp [this]

/-- For $`b \le \varrho` the matrix {lean}`F.floorBasis ϱ b` takes values in $`V_b`: the coordinates
of floor below {lean}`b` vanish. -/
theorem floorBasis_mulVec_apply_eq_zero {b : ℕ} (hb : b ≤ ϱ)
    (x : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A) {i : SplitIndex ϱ μ}
    (hi : splitFloor i < b) : (F.floorBasis ϱ b *ᵥ x) i = 0 :=
  Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (F.floorBasis_apply_eq_zero hb hi j) _

/-- The Gram matrix of {lean}`F.floorBasis ϱ b` for the split form consists of a hyperbolic plane
for the first pair, one for each pair indexed by {lean}`FloorPairs ϱ b m`, and an orthonormal part
indexed by {lean}`ι`. -/
theorem gram_floorBasis :
    (F.floorBasis ϱ b)ᴴ * splitGram ϱ T * F.floorBasis ϱ b =
      splitGram 1 (hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)) := by
  -- on the coordinates of `V_b` the form is `T` plus hyperbolic planes; `F.gram_eq` handles `T`
  have h_block : ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b))ᴴ *
      splitGram ϱ T * (1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) =
        fromBlocks T 0 0 (fromBlocks 0 1 1 0) := by
    rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
    ext (i | a | a) (j | c | c) <;> simp [Matrix.one_apply, Subtype.ext_iff]
  rw [floorBasis, conjTranspose_submatrix_id_mul_mul_submatrix_id, conjTranspose_mul,
    Matrix.mul_assoc _ _ (splitGram ϱ T), ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (submatrix _ _ _), h_block, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_zero, conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_one, F.gram_eq]
  ext (a | ((c | a) | i | c | a) | a) (a' | ((c' | a') | i' | c' | a') | a') <;>
    simp [Matrix.one_apply, Subtype.ext_iff]

end HyperbolicBasis

end TauCeti
