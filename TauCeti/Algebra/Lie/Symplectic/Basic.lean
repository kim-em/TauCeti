/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Membership in the symplectic Lie algebra

The symplectic Lie algebra {name}`LieAlgebra.Symplectic.sp` applied to $`l` and $`R` is cut out by a
condition relating a matrix to its transpose through the canonical skew-symmetric matrix
{name}`Matrix.J` applied to $`l` and $`R`. This file spells that condition out as
$`A^T \cdot J = -(J \cdot A)`, the symplectic counterpart of Mathlib's
{name}`LieAlgebra.Orthogonal.mem_so`, and rewrites it as a *conjugation by $`J`*,
$`A^T = J \cdot (-A) \cdot J^{-1}`, which is the form the matrix exponential consumes.

Since $`J \cdot J = -1`, all of this is available over an arbitrary commutative ring with no
invertibility side conditions; {name}`Matrix.eq_J_conj_iff_mul_J_eq` is the cancellation that moves
a matrix past $`J`.

## Main results

* {forward}`LieAlgebra.Symplectic.mem_sp`: membership in the symplectic Lie algebra, spelled out as
  $`A^T \cdot J = -(J \cdot A)`.
* {forward}`LieAlgebra.Symplectic.mem_sp_iff_transpose_eq_J_conj_neg`: the same condition as a
  conjugation, $`A^T = J \cdot (-A) \cdot J^{-1}`.
* {forward}`LieAlgebra.Symplectic.mem_sp_iff_J_mul_transpose_mul_J_eq`: the same condition as a
  fixed point, $`J \cdot A^T \cdot J = A`.
* {forward}`LieAlgebra.Symplectic.mul_J_add_J_mul_transpose_eq_zero`: the additive form
  $`A \cdot J + J \cdot A^T = 0`.
* {forward}`LieAlgebra.Symplectic.transpose_mem_sp` and
  {forward}`LieAlgebra.Symplectic.conjTranspose_mem_sp`: the symplectic Lie algebra is stable under
  transpose, and under conjugate transpose over a star ring.
* {forward}`LieAlgebra.Symplectic.J_mul_mem_sp`: $`J` times a symmetric matrix lies in
  $`\operatorname{sp}(l, R)`.
* {forward}`LieAlgebra.Symplectic.J_mem_sp`: $`J` itself lies in $`\operatorname{sp}(l, R)`.
* {forward}`LieAlgebra.Symplectic.J_conj_eq_neg_transpose`: on symplectic Lie matrices, conjugation
  by $`J` is negative transpose.
* {forward}`LieAlgebra.Symplectic.jConj` and {forward}`LieAlgebra.Symplectic.symmetrize`: the linear
  involution $`Z \mapsto J Z^T J` of the matrices, whose fixed points form
  $`\operatorname{sp}(l, R)` ({forward}`LieAlgebra.Symplectic.mem_sp_iff_jConj_eq`), and the
  symmetrization $`Z \mapsto Z + J Z^T J` into $`\operatorname{sp}(l, R)`.
* {forward}`LieAlgebra.Symplectic.lie_symmetrize_symmetrize`: the bracket of two symmetrizations is
  a symmetrization.
* {forward}`Matrix.mem_symplecticLieAlgebra_iff`: the entrywise block criterion, with symmetric
  off-diagonal blocks and opposite transposed diagonal blocks.
* {forward}`Matrix.mem_range_scalar_of_commute_sp`: a matrix commuting with every element of
  $`\operatorname{sp}(l, R)` is scalar, over every commutative ring, and
  {forward}`Matrix.scalar_mem_sp_iff`: a scalar symplectic Lie matrix is zero over a ring without
  zero divisors in which $`2 \ne 0`.
* {forward}`Matrix.J_mulVec`: the action of the standard symplectic matrix on a vector.
* {forward}`LieAlgebra.Symplectic.trace_eq_zero_of_mem_sp`: symplectic Lie matrices have trace zero.
-/

public section

open Matrix

namespace LieAlgebra.Symplectic

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- *Membership in the symplectic Lie algebra*: {lean}`A` is skew-adjoint for the canonical
skew-symmetric form exactly when $`A^T \cdot J = -(J \cdot A)`. The symplectic counterpart of
Mathlib's {name}`LieAlgebra.Orthogonal.mem_so`, whose $`J = 1` makes the two multiplications
disappear. -/
@[simp]
theorem mem_sp (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A ∈ sp l R ↔ Aᵀ * J l R = -(J l R * A) := by
  rw [sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, mul_neg]

/-- *Membership in the symplectic Lie algebra, as a conjugation*:
$`A^T = J \cdot (-A) \cdot J^{-1}`. This is the shape
{name (scope := "Mathlib.Analysis.Normed.Algebra.Exponential")}`NormedSpace.exp` transports, by
{name (scope := "Mathlib.Analysis.Normed.Algebra.MatrixExponential")}`Matrix.exp_conj`. -/
theorem mem_sp_iff_transpose_eq_J_conj_neg (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A ∈ sp l R ↔ Aᵀ = J l R * (-A) * (J l R)⁻¹ := by
  rw [mem_sp, Matrix.eq_J_conj_iff_mul_J_eq, mul_neg]

/-- *Membership in the symplectic Lie algebra, as a fixed point*: {lean}`A` lies in {lean}`sp l R`
exactly when it is fixed by $`Z \mapsto J \cdot Z^T \cdot J`. -/
theorem mem_sp_iff_J_mul_transpose_mul_J_eq (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A ∈ sp l R ↔ J l R * Aᵀ * J l R = A := by
  rw [mem_sp_iff_transpose_eq_J_conj_neg, J_inv]
  simp only [mul_neg, neg_mul, neg_neg]
  constructor
  · intro h
    rw [h, J_mul_mul_J_mul_J]
  · intro h
    rw [← J_mul_mul_J_mul_J Aᵀ, h]

/-- *Membership in the symplectic Lie algebra, in additive form*: $`A \cdot J + J \cdot A^T = 0`.
This is the shape a congruence computation $`X \mapsto X \cdot J \cdot X^T` differentiates to. -/
theorem mul_J_add_J_mul_transpose_eq_zero {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : A ∈ sp l R) :
    A * J l R + J l R * Aᵀ = 0 := by
  rw [(mem_sp_iff_transpose_eq_J_conj_neg A).mp hA, J_inv]
  calc A * J l R + J l R * (J l R * (-A) * (-J l R))
      = A * J l R + (J l R * J l R) * (-A) * (-J l R) := by noncomm_ring
    _ = 0 := by rw [J_squared]; noncomm_ring

/-- Membership in the symplectic Lie algebra is equivalent to the linearized
symplectic-group equation, also in characteristic two. -/
theorem mem_sp_iff_mul_J_add_J_mul_transpose_eq_zero (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A ∈ sp l R ↔ A * J l R + J l R * Aᵀ = 0 := by
  constructor
  · exact mul_J_add_J_mul_transpose_eq_zero
  · intro h
    rw [mem_sp_iff_transpose_eq_J_conj_neg, J_inv]
    have h' : J l R * A * J l R - Aᵀ = 0 := by
      simpa [mul_add, ← mul_assoc, J_squared, sub_eq_add_neg] using
        congrArg (fun X ↦ J l R * X) h
    rw [← sub_eq_zero.mp h']
    noncomm_ring

/-- Transpose preserves the symplectic Lie algebra. -/
theorem transpose_mem_sp {X : Matrix (l ⊕ l) (l ⊕ l) R} (hX : X ∈ sp l R) :
    Xᵀ ∈ sp l R := by
  rw [mem_sp, transpose_transpose, eq_neg_iff_add_eq_zero]
  exact mul_J_add_J_mul_transpose_eq_zero hX

/-- *Conjugate transpose preserves the symplectic Lie algebra*, over any commutative star ring: the
conjugate transpose of $`A \cdot J + J \cdot A^T = 0` is the same equation for $`A^H`, since
$`J^H = -J`. Over $`\mathbb{C}` this makes the complex symplectic Lie algebra a star-closed subspace
of the complex matrices, whose skew-Hermitian elements form the Lie algebra of the compact
symplectic group. -/
theorem conjTranspose_mem_sp [StarRing R] {X : Matrix (l ⊕ l) (l ⊕ l) R} (hX : X ∈ sp l R) :
    Xᴴ ∈ sp l R := by
  have h := congrArg conjTranspose (mul_J_add_J_mul_transpose_eq_zero hX)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (J l R),
    star_J, conjTranspose_zero, conjTranspose_transpose_eq_transpose_conjTranspose] at h
  rw [mem_sp, eq_neg_iff_add_eq_zero, ← neg_eq_zero, ← h]
  noncomm_ring

/-- *{name}`J` times a symmetric matrix is a symplectic Lie matrix*: $`(J S)^T J = S (-J) J = S` and
$`-(J (J S)) = S`, both since $`J \cdot J = -1`. These are the Hamiltonian matrices of quadratic
Hamiltonians. -/
theorem J_mul_mem_sp {S : Matrix (l ⊕ l) (l ⊕ l) R} (hS : S.IsSymm) : J l R * S ∈ sp l R := by
  simp [transpose_mul, hS.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (J l R) (J l R), J_squared]

/-- *{name}`J` is a symplectic Lie matrix*: $`J = J \cdot 1` with $`1` symmetric. -/
theorem J_mem_sp : J l R ∈ sp l R := by
  simpa only [Matrix.mul_one] using J_mul_mem_sp (l := l) (R := R) isSymm_one

/-- On the symplectic Lie algebra, conjugation by {name}`J` is negative transpose. -/
theorem J_conj_eq_neg_transpose {X : Matrix (l ⊕ l) (l ⊕ l) R} (hX : X ∈ sp l R) :
    J l R * X * (J l R)⁻¹ = -Xᵀ := by
  rw [(mem_sp_iff_transpose_eq_J_conj_neg X).mp hX]
  simp

/-- The linear involution $`Z \mapsto J Z^T J` of the matrices, whose fixed points form
{lean}`sp l R`. -/
noncomputable def jConj : Matrix (l ⊕ l) (l ⊕ l) R →ₗ[R] Matrix (l ⊕ l) (l ⊕ l) R :=
  LinearMap.mulLeft R (J l R) ∘ₗ LinearMap.mulRight R (J l R) ∘ₗ
    (transposeLinearEquiv (l ⊕ l) (l ⊕ l) R R).toLinearMap

theorem jConj_apply (Z : Matrix (l ⊕ l) (l ⊕ l) R) : jConj Z = J l R * Zᵀ * J l R := by
  simp [jConj, mul_assoc]

/-- $`Z \mapsto J Z^T J` is an involution. -/
@[simp]
theorem jConj_jConj (Z : Matrix (l ⊕ l) (l ⊕ l) R) : jConj (jConj Z) = Z := by
  simp only [jConj_apply, transpose_mul, J_transpose, transpose_transpose, neg_mul, mul_neg,
    neg_neg, ← mul_assoc]
  simpa only [mul_assoc] using J_mul_mul_J_mul_J Z

/-- The fixed points of $`Z \mapsto J Z^T J` are exactly the symplectic Lie algebra. -/
theorem mem_sp_iff_jConj_eq (A : Matrix (l ⊕ l) (l ⊕ l) R) : A ∈ sp l R ↔ jConj A = A := by
  rw [jConj_apply, mem_sp_iff_J_mul_transpose_mul_J_eq]

/-- $`Z \mapsto J Z^T J` reverses products up to sign. -/
theorem jConj_mul (A B : Matrix (l ⊕ l) (l ⊕ l) R) : jConj (A * B) = -(jConj B * jConj A) := by
  simp only [jConj_apply]
  calc J l R * (A * B)ᵀ * J l R = J l R * Bᵀ * -(J l R * J l R) * Aᵀ * J l R := by
        rw [J_squared, neg_neg, transpose_mul]
        noncomm_ring
    _ = _ := by noncomm_ring

/-- The symmetrization $`Z \mapsto Z + J Z^T J` into {lean}`sp l R`, which is multiplication by two
on {lean}`sp l R`. -/
noncomputable def symmetrize : Matrix (l ⊕ l) (l ⊕ l) R →ₗ[R] sp l R where
  toFun Z := ⟨Z + jConj Z, by
    rw [mem_sp_iff_jConj_eq, map_add, jConj_jConj, add_comm]⟩
  map_add' Z W := by ext1; simp only [map_add, AddMemClass.coe_add]; abel
  map_smul' c Z := by ext1; simp

@[simp]
theorem coe_symmetrize_apply (Z : Matrix (l ⊕ l) (l ⊕ l) R) :
    (symmetrize Z : Matrix (l ⊕ l) (l ⊕ l) R) = Z + jConj Z :=
  (rfl)

/-- The bracket of two symmetrizations is the symmetrization of $`[X, Y] + [X, J Y^T J]`. -/
theorem lie_symmetrize_symmetrize (X Y : Matrix (l ⊕ l) (l ⊕ l) R) :
    ⁅symmetrize X, symmetrize Y⁆ = symmetrize (⁅X, Y⁆ + ⁅X, jConj Y⁆) := by
  ext1
  rw [LieSubalgebra.coe_bracket, coe_symmetrize_apply, coe_symmetrize_apply, coe_symmetrize_apply]
  simp only [Ring.lie_def, map_add, map_sub, jConj_mul, jConj_jConj]
  noncomm_ring

end LieAlgebra.Symplectic

namespace Matrix

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- The standard symplectic matrix acts on a vector as minus that vector multiplied on the left. -/
theorem J_mulVec (v : l ⊕ l → R) : J l R *ᵥ v = -(v ᵥ* J l R) := by
  rw [← mulVec_transpose, J_transpose, neg_mulVec, neg_neg]

/-- A symplectic Lie matrix has symmetric off-diagonal blocks and diagonal blocks
which are negatives of each other's transposes. This criterion includes characteristic two. -/
theorem mem_symplecticLieAlgebra_iff (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A ∈ LieAlgebra.Symplectic.sp l R ↔
      (∀ i j, A (.inl i) (.inr j) = A (.inl j) (.inr i)) ∧
      (∀ i j, A (.inr i) (.inl j) = A (.inr j) (.inl i)) ∧
      (∀ i j, A (.inr i) (.inr j) = -A (.inl j) (.inl i)) := by
  rw [← A.fromBlocks_toBlocks, LieAlgebra.Symplectic.mem_sp]
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg,
    mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add,
    fromBlocks_inj, neg_inj, neg_neg]
  simp only [← Matrix.ext_iff, transpose_apply, toBlocks₁₁, toBlocks₁₂,
    toBlocks₂₁, toBlocks₂₂, Matrix.neg_apply, Matrix.of_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  grind

/-- The long root vector $`E_{i, n + i}` lies in $`\operatorname{sp}(l, R)`. -/
theorem single_inl_inr_mem_sp (i : l) :
    single (Sum.inl i) (Sum.inr i) (1 : R) ∈ LieAlgebra.Symplectic.sp l R := by
  rw [mem_symplecticLieAlgebra_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> grind

/-- The long root vector $`E_{n + i, i}` lies in $`\operatorname{sp}(l, R)`. -/
theorem single_inr_inl_mem_sp (i : l) :
    single (Sum.inr i) (Sum.inl i) (1 : R) ∈ LieAlgebra.Symplectic.sp l R := by
  rw [mem_symplecticLieAlgebra_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> grind

/-- The Levi element $`E_{i, j} - E_{n + j, n + i}` lies in $`\operatorname{sp}(l, R)`. -/
theorem single_inl_inl_sub_single_inr_inr_mem_sp (i j : l) :
    single (Sum.inl i) (Sum.inl j) (1 : R) - single (Sum.inr j) (Sum.inr i) 1 ∈
      LieAlgebra.Symplectic.sp l R := by
  rw [mem_symplecticLieAlgebra_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> grind [Matrix.sub_apply]

/-- *A matrix commuting with the symplectic Lie algebra is scalar*, over every commutative
ring: commuting with the long root vectors $`E_{i, n + i}` and $`E_{n + i, i}` kills the
off-diagonal entries and pairs $`i` with $`n + i`, and commuting with $`E_{i, j} - E_{n + j, n + i}`
compares the diagonal entries at $`i` and $`j`. -/
theorem mem_range_scalar_of_commute_sp (M : Matrix (l ⊕ l) (l ⊕ l) R)
    (hM : ∀ X ∈ LieAlgebra.Symplectic.sp l R, Commute M X) :
    M ∈ Set.range (scalar (l ⊕ l)) := by
  cases isEmpty_or_nonempty l with
  | inl _ => exact ⟨0, by ext a; exact isEmptyElim a⟩
  | inr h =>
  obtain ⟨z⟩ := h
  -- Commuting with the long root vectors makes `M` diagonal, with equal entries at `i` and
  -- `n + i`.
  have hp (i : l) := (hM _ (single_inl_inr_mem_sp (R := R) i)).symm
  have hn (i : l) := (hM _ (single_inr_inl_mem_sp (R := R) i)).symm
  have hoff (a b : l ⊕ l) (hab : a ≠ b) : M a b = 0 := by
    cases b with
    | inl i => exact col_eq_zero_of_commute_single (hp i) hab
    | inr i => exact col_eq_zero_of_commute_single (hn i) hab
  -- Commuting with a Levi element compares the diagonal entries at `i` and `j`.
  have hd (i : l) : M (Sum.inl i) (Sum.inl i) = M (Sum.inl z) (Sum.inl z) := by
    have he := congrArg (fun N : Matrix (l ⊕ l) (l ⊕ l) R ↦ N (Sum.inl i) (Sum.inl z))
      (hM _ (single_inl_inl_sub_single_inr_inr_mem_sp (R := R) i z)).eq
    simpa [mul_sub, sub_mul, mul_apply, single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
      using he
  refine ⟨M (Sum.inl z) (Sum.inl z), ?_⟩
  ext a b
  by_cases hab : a = b
  · subst b
    rw [scalar_apply, diagonal_apply_eq]
    cases a with
    | inl i => exact (hd i).symm
    | inr i => exact ((diag_eq_of_commute_single (hp i)).symm.trans (hd i)).symm
  · simp [scalar_apply, diagonal_apply_ne _ hab, hoff a b hab]

/-- *A scalar matrix lies in $`\operatorname{sp}(l, R)` iff it is zero*, over a ring without zero
divisors in which $`2 \ne 0`. -/
theorem scalar_mem_sp_iff [NoZeroDivisors R] [NeZero (2 : R)] (c : R) :
    scalar (l ⊕ l) c ∈ LieAlgebra.Symplectic.sp l R ↔ scalar (l ⊕ l) c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_mem _⟩
  cases isEmpty_or_nonempty l with
  | inl _ => exact Subsingleton.elim _ _
  | inr hl =>
  obtain ⟨i⟩ := hl
  -- The entry `c` at `n + i` is minus the entry `c` at `i`.
  have hi := ((mem_symplecticLieAlgebra_iff _).mp h).2.2 i i
  simp only [scalar_apply, diagonal_apply_eq] at hi
  have hc : (2 : R) * c = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero, ← hi]
  rw [(mul_eq_zero.mp hc).resolve_left two_ne_zero, map_zero]

end Matrix

namespace LieAlgebra.Symplectic

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- *Symplectic Lie matrices have trace zero*, over every commutative ring: the two diagonal
blocks are negatives of each other's transposes. -/
theorem trace_eq_zero_of_mem_sp {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : A ∈ sp l R) :
    A.trace = 0 := by
  obtain ⟨-, -, h⟩ := (Matrix.mem_symplecticLieAlgebra_iff A).mp hA
  simp [Matrix.trace, Fintype.sum_sum_type, h]

end LieAlgebra.Symplectic
