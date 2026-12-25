/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import scripts.DocRoles

set_option doc.verso true

/-!
# Saturating matrices

Let $`S` be a subalgebra of a commutative ring $`A`, for instance the integral finite adeles
{forward_lean}`Ô` inside the finite adeles $`\mathbb{A}_f` of a number field, and write $`S^n` for
the vectors of $`A^n` with entries in $`S`. For $`g \in \operatorname{GL}_n(A)`, a matrix
$`u \in \operatorname{GL}_n(A)` is *saturating* for $`g`
({forward}`Matrix.GeneralLinearGroup.IsSaturating`) if $`u` and $`g u` have entries in $`S` and
$`u^{-1} = l + m g` for matrices $`l`, $`m` with entries in $`S`. Equivalently, $`g = (g u) u^{-1}`
is a fraction of the two matrices $`g u` and $`u` over $`S` that is right coprime:
$`l u + m (g u) = 1`.

The main point is that a saturating matrix computes the lattice $`S^n \cap g^{-1}S^n`: its columns
span it over $`S` ({forward}`Matrix.GeneralLinearGroup.IsSaturating.span_col_eq`), and two
invertible matrices whose columns span the same $`S`-submodule differ by a matrix of
$`\operatorname{GL}_n(S)` on the right
({name}`Matrix.GeneralLinearGroup.exists_eq_mul_map_of_span_col_eq`). So the class of $`\det u`
modulo the units of $`S` depends on $`g` alone. Saturating matrices are compatible with the
operations on $`g` that this class sees: $`g u` is saturating for $`g^{-1}`, $`k'^{-1} u` for
$`k g k'` with $`k`, $`k' \in \operatorname{GL}_n(S)`, reindexing $`u` is saturating for the
reindexed $`g`, and saturating matrices of two blocks, or of two matrices cut along complementary
idempotents of $`S`, assemble to one of the assembled matrix.

Over the finite adeles of a number field saturating matrices exist, and the class of $`\det u`
modulo the integral units is the multiplier of $`g`
({module -checked}`TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier`).

## Main declarations

* {forward}`Matrix.GeneralLinearGroup.IsSaturating`: saturating matrices.
* {forward}`Matrix.GeneralLinearGroup.IsSaturating.span_col_eq`: $`u S^n = S^n \cap g^{-1} S^n`.
* {forward}`Matrix.GeneralLinearGroup.IsSaturating.exists_eq_mul_map`: two saturating matrices of
  $`g` differ by an element of $`\operatorname{GL}_n(S)`.
* {forward}`Matrix.GeneralLinearGroup.isSaturating_iff_span_col_transpose_eq`: $`u` is saturating
  for $`g` exactly when the columns of $`(u^{-1})^T` span $`S^n + g^T S^n`.
* {forward}`Matrix.GeneralLinearGroup.isSaturating_one_of_mem`: $`1` is saturating for a matrix with
  entries in $`S`.
* {forward}`Matrix.GeneralLinearGroup.IsSaturating.exists_det_eq_mul_of_transpose`: saturating
  matrices of $`g` and of $`g^T` have the same determinant up to a unit of $`S`, by comparing bases
  of $`S^n \cap g^TS^n` and $`S^n + g^TS^n`
  ({name}`TauCeti.exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup`).
* {forward}`Matrix.GeneralLinearGroup.IsSaturating.inv`,
  {forward (full := Matrix.GeneralLinearGroup.IsSaturating.map_mul_mul_map)}`IsSaturating.map_mul_mul_map`,
  {forward (full := Matrix.GeneralLinearGroup.IsSaturating.mul_map)}`IsSaturating.mul_map`,
  {forward (full := Matrix.GeneralLinearGroup.IsSaturating.fromBlocksGL)}`IsSaturating.fromBlocksGL`,
  {forward (full := Matrix.GeneralLinearGroup.IsSaturating.reindexGL)}`IsSaturating.reindexGL`,
  {forward (full := Matrix.GeneralLinearGroup.IsSaturating.cutGL_mul_cutGL_one_sub)}`IsSaturating.cutGL_mul_cutGL_one_sub`,
  {forward (full := Matrix.GeneralLinearGroup.IsSaturating.map)}`IsSaturating.map`: the
  compatibilities with inverses, with $`\operatorname{GL}_n(S)` on both sides, with block-diagonal
  matrices, with reindexing, with cutting along idempotents and with ring homomorphisms.

## References

* G. Shimura, _Euler Products and Eisenstein Series_, CBMS Regional Conference Series in Mathematics
  93, American Mathematical Society, 1997: coprime fractions of matrices over a Dedekind domain and
  the denominator ideal $`\det(c)` of $`x = c^{-1} d` (here in the transposed form
  $`g = (g u) u^{-1}`).

## Attribution

The definition of saturating matrices follows the source's definition
[New.IsSaturating][FiniteMultiplier-519] in the file
[src/Lib/Weil/Construction/FiniteMultiplier.lean][FiniteMultiplier] of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
{forward}`Matrix.GeneralLinearGroup.IsSaturating.map` adapts the source's lemma
[New.IsSaturating.map\_of\_le\_comap][FiniteMultiplier-532] in
[src/Lib/Weil/Construction/FiniteMultiplier.lean][FiniteMultiplier] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from grh-lean), where it is stated
for units of an arbitrary ring.

[FiniteMultiplier]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteMultiplier.lean
[FiniteMultiplier-519]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteMultiplier.lean#L519
[FiniteMultiplier-532]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteMultiplier.lean#L532
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {S : Subalgebra R A}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! # Saturating matrices -/

variable {g u : GL n A}

variable (S) in
/-- For $`g \in \operatorname{GL}_n(A)`, a matrix $`u \in \operatorname{GL}_n(A)` is *saturating*
for {lean}`g`, relative to the subalgebra {lean}`S`, if {lean}`u` and $`g u` have entries in
{lean}`S` and $`u^{-1} = l + m g` for matrices $`l`, $`m` with entries in {lean}`S`. Then the
columns of {lean}`u` span $`S^n \cap g^{-1}S^n` over {lean}`S`
({forward}`Matrix.GeneralLinearGroup.IsSaturating.span_col_eq`). -/
structure IsSaturating (g u : GL n A) : Prop where
  /-- The entries of {lean}`u` lie in {lean}`S`. -/
  val_mem : (u : Matrix n n A) ∈ S.matrix
  /-- The entries of $`g u` lie in {lean}`S`. -/
  mul_val_mem : (g : Matrix n n A) * (u : Matrix n n A) ∈ S.matrix
  /-- $`u^{-1} = l + m g` for matrices $`l`, $`m` with entries in {lean}`S`. -/
  exists_inv_eq : ∃ l ∈ S.matrix, ∃ m ∈ S.matrix,
    ((u⁻¹ : GL n A) : Matrix n n A) = l + m * (g : Matrix n n A)

/-- *A saturating matrix computes $`S^n \cap g^{-1}S^n`.* If {lean}`u` is saturating for {lean}`g`,
the {lean}`S`-span of the columns of {lean}`u` is the set of $`x \in S^n` with $`g x \in S^n`. -/
theorem IsSaturating.span_col_eq (h : IsSaturating S g u) :
    Submodule.span S (Set.range (u : Matrix n n A).col) =
      Submodule.span S (Set.range (1 : Matrix n n A).col) ⊓
        Submodule.span S (Set.range ((g⁻¹ : GL n A) : Matrix n n A).col) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  ext x
  rw [Submodule.mem_inf, mem_span_col_one_iff, mem_span_col_iff_mulVec_inv_mem,
    mem_span_col_iff_mulVec_inv_mem, inv_inv]
  constructor
  · intro hx
    -- `x = u (u⁻¹ x)` and `g x = (g u) (u⁻¹ x)`.
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [mulVec_mulVec] using
        Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 h.val_mem) hx i
    · simpa [mulVec_mulVec, Matrix.mul_assoc] using
        Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 h.mul_val_mem) hx i
  · rintro ⟨hx, hgx⟩ i
    -- `u⁻¹ x = l x + m (g x)`.
    rw [hlm, add_mulVec, ← mulVec_mulVec]
    exact S.add_mem (Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 hl) hx i)
      (Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 hm) hgx i)

/-- *Uniqueness of saturating matrices.* Two saturating matrices {lean}`u`, {lean}`u'` of {lean}`g`
differ by an element of $`\operatorname{GL}_n(S)`: $`u' = u k`. -/
theorem IsSaturating.exists_eq_mul_map {u' : GL n A} (h : IsSaturating S g u)
    (h' : IsSaturating S g u') : ∃ k : GL n S, u' = u * map S.val.toRingHom k :=
  exists_eq_mul_map_of_span_col_eq (h.span_col_eq.trans h'.span_col_eq.symm)

/-- If the columns of $`(u^{-1})^T` span $`S^n + g^T S^n` over {lean}`S`, then {lean}`u` is
saturating for {lean}`g`. -/
private theorem isSaturating_of_span_col_transpose_eq
    (hspan : Submodule.span S (Set.range ((u⁻¹ : GL n A) : Matrix n n A)ᵀ.col) =
      Submodule.span S (Set.range (1 : Matrix n n A).col) ⊔
        Submodule.span S (Set.range (g : Matrix n n A)ᵀ.col)) :
    IsSaturating S g u := by
  -- `w = (u⁻¹)ᵀ` is invertible, with inverse `uᵀ`.
  rw [← coe_inverseTranspose] at hspan
  set w : GL n A := inverseTranspose u
  have hw_inv := coe_inv_inverseTranspose u
  -- The columns of `1` and of `gᵀ` lie in the span of those of `w`, so `w⁻¹ = uᵀ` and
  -- `w⁻¹ gᵀ = (g u)ᵀ` have entries in `S`.
  have hu := inv_mul_mem_matrix_of_col_mem_span w (B := 1) fun j ↦
    hspan.ge (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
  have hgu := inv_mul_mem_matrix_of_col_mem_span w (B := (g : Matrix n n A)ᵀ) fun j ↦
    hspan.ge (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  rw [Matrix.mul_one, hw_inv] at hu
  rw [hw_inv, ← transpose_mul] at hgu
  -- Each column of `w` is `y + gᵀ b` with `y`, `b` in `Sⁿ`.
  have hcol (j : n) : ∃ y : n → A, (∀ i, y i ∈ S) ∧ ∃ b : n → A, (∀ i, b i ∈ S) ∧
      y + (g : Matrix n n A)ᵀ *ᵥ b = (w : Matrix n n A).col j := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hspan.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨b, hb, rfl⟩ := mem_span_col_iff.1 hz
    exact ⟨y, mem_span_col_one_iff.1 hy, b, hb, hyz⟩
  choose y hy b hb hyb using hcol
  -- Then `u⁻¹ = wᵀ = yᵀ + bᵀ g`.
  refine ⟨Subalgebra.mem_matrix.2 fun i j ↦ Subalgebra.mem_matrix.1 hu j i,
    Subalgebra.mem_matrix.2 fun i j ↦ Subalgebra.mem_matrix.1 hgu j i, Matrix.of fun i j ↦ y i j,
    Subalgebra.mem_matrix.2 fun i j ↦ hy i j, Matrix.of fun i j ↦ b i j,
    Subalgebra.mem_matrix.2 fun i j ↦ hb i j, ?_⟩
  ext i j
  have h := congrFun (hyb i) j
  simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, col_apply, w,
    coe_inverseTranspose] at h
  simp [← h, Matrix.mul_apply, mul_comm]

/-- *The row lattice of a saturating matrix.* A matrix {lean}`u` is saturating for {lean}`g` exactly
when the rows of $`u^{-1}` span $`S^n + S^n g` over {lean}`S`, that is, when the columns of
$`(u^{-1})^T` span $`S^n + g^T S^n`. -/
theorem isSaturating_iff_span_col_transpose_eq :
    IsSaturating S g u ↔
      Submodule.span S (Set.range ((u⁻¹ : GL n A) : Matrix n n A)ᵀ.col) =
        Submodule.span S (Set.range (1 : Matrix n n A).col) ⊔
          Submodule.span S (Set.range (g : Matrix n n A)ᵀ.col) := by
  refine ⟨fun ⟨hu, hgu, l, hl, m, hm, hlm⟩ ↦ ?_, isSaturating_of_span_col_transpose_eq⟩
  -- `w = (u⁻¹)ᵀ` is invertible, with inverse `uᵀ`.
  set w : GL n A := inverseTranspose u
  have hw : (w : Matrix n n A) = ((u⁻¹ : GL n A) : Matrix n n A)ᵀ := coe_inverseTranspose u
  have hw_inv := coe_inv_inverseTranspose u
  rw [← hw]
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_))
  · -- The `j`-th column of `(u⁻¹)ᵀ = lᵀ + gᵀ mᵀ` lies in `Sⁿ + gᵀ Sⁿ`.
    rintro _ ⟨j, rfl⟩
    have hcol : (w : Matrix n n A).col j = lᵀ.col j + (g : Matrix n n A)ᵀ *ᵥ mᵀ.col j := by
      ext i
      simp [hw, hlm, mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    rw [SetLike.mem_coe, hcol]
    exact Submodule.add_mem_sup (mem_span_col_one_iff.2 fun i ↦ Subalgebra.mem_matrix.1 hl j i)
      (mem_span_col_iff.2 ⟨_, fun i ↦ Subalgebra.mem_matrix.1 hm j i, rfl⟩)
  · -- `w⁻¹ x = uᵀ x`.
    rw [mem_span_col_iff_mulVec_inv_mem, hw_inv]
    exact Matrix.mulVec_apply_mem (fun i j ↦ Subalgebra.mem_matrix.1 hu j i)
      (mem_span_col_one_iff.1 hx)
  · -- `w⁻¹ gᵀ y = (g u)ᵀ y`.
    obtain ⟨y, hy, rfl⟩ := mem_span_col_iff.1 hx
    rw [mem_span_col_iff_mulVec_inv_mem, hw_inv, mulVec_mulVec, ← transpose_mul]
    exact Matrix.mulVec_apply_mem (fun i j ↦ Subalgebra.mem_matrix.1 hgu j i) hy

/-- A matrix with entries in {lean}`S` has $`1` as a saturating matrix. -/
theorem isSaturating_one_of_mem (hg : (g : Matrix n n A) ∈ S.matrix) : IsSaturating S g 1 where
  val_mem := one_mem _
  mul_val_mem := by rwa [Units.val_one, Matrix.mul_one]
  exists_inv_eq := ⟨1, one_mem _, 0, zero_mem _, by simp⟩

/-- Multiplying a saturating matrix on the right by an element of $`\operatorname{GL}_n(S)` gives a
saturating matrix. -/
theorem IsSaturating.mul_map (h : IsSaturating S g u) (k : GL n S) :
    IsSaturating S g (u * map S.val.toRingHom k) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  have hk := coe_map_val_mem_matrix k
  have hk' := coe_map_val_mem_matrix k⁻¹
  rw [map_inv] at hk'
  refine ⟨?_, ?_, ((map S.val.toRingHom k)⁻¹ : GL n A) * l, mul_mem hk' hl,
    ((map S.val.toRingHom k)⁻¹ : GL n A) * m, mul_mem hk' hm, ?_⟩
  · rw [Units.val_mul]
    exact mul_mem h.val_mem hk
  · rw [Units.val_mul, ← Matrix.mul_assoc]
    exact mul_mem h.mul_val_mem hk
  · rw [_root_.mul_inv_rev, Units.val_mul, hlm, Matrix.mul_add, Matrix.mul_assoc]

/-- If {lean}`u` is saturating for {lean}`g`, then $`k'^{-1} u` is saturating for $`k g k'`, for
{lean}`k`, $`k' \in \operatorname{GL}_n(S)`. -/
theorem IsSaturating.map_mul_mul_map (h : IsSaturating S g u) (k k' : GL n S) :
    IsSaturating S (map S.val.toRingHom k * g * map S.val.toRingHom k')
      ((map S.val.toRingHom k')⁻¹ * u) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  have hk' := coe_map_val_mem_matrix k'
  have hk_inv := coe_map_val_mem_matrix k⁻¹
  have hk'_inv := coe_map_val_mem_matrix k'⁻¹
  rw [map_inv] at hk_inv hk'_inv
  refine ⟨?_, ?_, l * map S.val.toRingHom k', mul_mem hl hk',
    m * ((map S.val.toRingHom k)⁻¹ : GL n A), mul_mem hm hk_inv, ?_⟩
  · rw [Units.val_mul]
    exact mul_mem hk'_inv h.val_mem
  · -- `(k g k') (k'⁻¹ u) = k (g u)`.
    have h_mul : ((map S.val.toRingHom k * g * map S.val.toRingHom k' : GL n A) :
        Matrix n n A) * ((map S.val.toRingHom k')⁻¹ * u : GL n A) =
          (map S.val.toRingHom k : Matrix n n A) * ((g : Matrix n n A) * (u : Matrix n n A)) := by
      simp only [← Units.val_mul, mul_assoc, mul_inv_cancel_left]
    rw [h_mul]
    exact mul_mem (coe_map_val_mem_matrix k) h.mul_val_mem
  · -- `(k'⁻¹ u)⁻¹ = u⁻¹ k' = l k' + m k⁻¹ (k g k')`.
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, hlm, Matrix.add_mul]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]

/-- *Saturating matrices of the inverse.* If {lean}`u` is saturating for {lean}`g`, then $`g u` is
saturating for $`g^{-1}`. -/
theorem IsSaturating.inv (h : IsSaturating S g u) : IsSaturating S g⁻¹ (g * u) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  refine ⟨?_, ?_, m, hm, l, hl, ?_⟩
  · rw [Units.val_mul]
    exact h.mul_val_mem
  · rw [Units.val_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact h.val_mem
  · -- `(g u)⁻¹ = u⁻¹ g⁻¹ = (l + m g) g⁻¹ = m + l g⁻¹`.
    rw [_root_.mul_inv_rev, Units.val_mul, hlm, Matrix.add_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, add_comm]

/-- Saturating matrices of two blocks assemble to a saturating matrix of the block-diagonal
matrix. -/
theorem IsSaturating.fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] {g₁ u₁ : GL n A}
    {g₂ u₂ : GL m A} (h₁ : IsSaturating S g₁ u₁) (h₂ : IsSaturating S g₂ u₂) :
    IsSaturating S (TauCeti.fromBlocksGL (g₁, g₂)) (TauCeti.fromBlocksGL (u₁, u₂)) := by
  obtain ⟨l₁, hl₁, m₁, hm₁, hlm₁⟩ := h₁.exists_inv_eq
  obtain ⟨l₂, hl₂, m₂, hm₂, hlm₂⟩ := h₂.exists_inv_eq
  have h_mem {P : Matrix n n A} {Q : Matrix m m A} (hP : P ∈ S.matrix) (hQ : Q ∈ S.matrix) :
      fromBlocks P 0 0 Q ∈ S.matrix := by
    refine Subalgebra.mem_matrix.2 ?_
    rintro (i | i) (j | j)
    exacts [Subalgebra.mem_matrix.1 hP i j, zero_mem S, zero_mem S, Subalgebra.mem_matrix.1 hQ i j]
  refine ⟨?_, ?_, fromBlocks l₁ 0 0 l₂, h_mem hl₁ hl₂, fromBlocks m₁ 0 0 m₂, h_mem hm₁ hm₂, ?_⟩
  · rw [TauCeti.coe_fromBlocksGL]
    exact h_mem h₁.val_mem h₂.val_mem
  · simp only [TauCeti.coe_fromBlocksGL, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    exact h_mem h₁.mul_val_mem h₂.mul_val_mem
  · rw [← map_inv, TauCeti.coe_fromBlocksGL, Prod.fst_inv, Prod.snd_inv, hlm₁, hlm₂,
      TauCeti.coe_fromBlocksGL, fromBlocks_multiply, fromBlocks_add]
    simp

/-- A saturating matrix of {lean}`g` reindexed along {lean}`e` is saturating for {lean}`g` reindexed
along {lean}`e`. -/
theorem IsSaturating.reindexGL {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (h : IsSaturating S g u) : IsSaturating S (e.reindexGL A g) (e.reindexGL A u) := by
  obtain ⟨l, hl, k, hk, hlk⟩ := h.exists_inv_eq
  have h_mem {P : Matrix n n A} (hP : P ∈ S.matrix) : P.submatrix e.symm e.symm ∈ S.matrix :=
    submatrix_mem_matrix (S := (S : Set A)) hP
  refine ⟨?_, ?_, l.submatrix e.symm e.symm, h_mem hl, k.submatrix e.symm e.symm, h_mem hk, ?_⟩
  · rw [Equiv.coe_reindexGL]
    exact h_mem h.val_mem
  · rw [Equiv.coe_reindexGL, Equiv.coe_reindexGL, submatrix_mul_equiv]
    exact h_mem h.mul_val_mem
  · rw [← map_inv, Equiv.coe_reindexGL, hlk, Equiv.coe_reindexGL, submatrix_mul_equiv]
    exact congrFun₂ (submatrix_add l _) _ _

/-- *Cutting along an idempotent.* Let $`e \in S` be an idempotent. If {lean}`u₁` is saturating for
{lean}`g₁` and {lean}`u₂` for {lean}`g₂`, then the matrix equal to {lean}`u₁` along {lean}`e` and to
{lean}`u₂` along $`1 - e` is saturating for the matrix equal to {lean}`g₁` along {lean}`e` and to
{lean}`g₂` along $`1 - e`. -/
theorem IsSaturating.cutGL_mul_cutGL_one_sub {e : A} (he : IsIdempotentElem e) (heS : e ∈ S)
    {g₁ g₂ u₁ u₂ : GL n A} (h₁ : IsSaturating S g₁ u₁) (h₂ : IsSaturating S g₂ u₂) :
    IsSaturating S (he.cutGL g₁ * he.one_sub.cutGL g₂) (he.cutGL u₁ * he.one_sub.cutGL u₂) := by
  obtain ⟨l₁, hl₁, m₁, hm₁, hlm₁⟩ := h₁.exists_inv_eq
  obtain ⟨l₂, hl₂, m₂, hm₂, hlm₂⟩ := h₂.exists_inv_eq
  have h_mem {P Q : Matrix n n A} (hP : P ∈ S.matrix) (hQ : Q ∈ S.matrix) :
      e • P + (1 - e) • Q ∈ S.matrix := Subalgebra.mem_matrix.2 fun i j ↦
    S.add_mem (S.mul_mem heS (Subalgebra.mem_matrix.1 hP i j))
      (S.mul_mem (S.sub_mem (S.one_mem) heS) (Subalgebra.mem_matrix.1 hQ i j))
  refine ⟨?_, ?_, e • l₁ + (1 - e) • l₂, h_mem hl₁ hl₂, e • m₁ + (1 - e) • m₂, h_mem hm₁ hm₂, ?_⟩
  · rw [he.val_cutGL_mul_cutGL_one_sub]
    exact h_mem h₁.val_mem h₂.val_mem
  · rw [he.val_cutGL_mul_cutGL_one_sub, he.val_cutGL_mul_cutGL_one_sub,
      he.smul_add_smul_mul_smul_add_smul]
    exact h_mem h₁.mul_val_mem h₂.mul_val_mem
  · rw [he.val_inv_cutGL_mul_cutGL_one_sub, he.val_cutGL_mul_cutGL_one_sub,
      he.smul_add_smul_mul_smul_add_smul, hlm₁, hlm₂, smul_add, smul_add]
    abel

/-! # Ring homomorphisms and transposes -/

/-- *Saturating matrices along a ring homomorphism.* If {lean}`σ : A →+* B` maps {lean}`S` into a
subalgebra {lean}`S'` of {lean}`B`, then the image under {lean}`σ` of a saturating matrix of
{lean}`g` is saturating for the image of {lean}`g`. -/
theorem IsSaturating.map {R' B : Type*} [CommRing R'] [CommRing B] [Algebra R' B]
    {S' : Subalgebra R' B} (σ : A →+* B) (hσ : ∀ x ∈ S, σ x ∈ S') (h : IsSaturating S g u) :
    IsSaturating S' (map σ g) (map σ u) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  have h_mem {P : Matrix n n A} (hP : P ∈ S.matrix) : P.map σ ∈ S'.matrix :=
    Subalgebra.mem_matrix.2 fun i j ↦ hσ _ (Subalgebra.mem_matrix.1 hP i j)
  refine ⟨h_mem h.val_mem, ?_, l.map σ, h_mem hl, m.map σ, h_mem hm, ?_⟩
  · simpa [Matrix.map_mul] using h_mem h.mul_val_mem
  · rw [← map_inv]
    simpa only [val_map_apply, RingHom.mapMatrix_apply, map_add, map_mul] using
      congrArg (σ.mapMatrix (m := n)) hlm

/-- *Saturating matrices of the transpose.* If {lean}`u` is saturating for {lean}`g` and {lean}`u'`
for the transpose $`g^T`, then $`\det u' = \det u \cdot t` for a unit $`t` of {lean}`S`. -/
theorem IsSaturating.exists_det_eq_mul_of_transpose {u' : GL n A} (h : IsSaturating S g u)
    (h' : IsSaturating S (transposeMulEquiv n g).unop u') :
    ∃ t : Sˣ, det u' = det u * Units.map (S.val : S →* A) t := by
  -- The columns of `gᵀ u'` span `Sⁿ ∩ gᵀ Sⁿ` and those of `(u⁻¹)ᵀ` span `Sⁿ + gᵀ Sⁿ`.
  have hc := h'.inv.span_col_eq
  rw [inv_inv] at hc
  have hd := isSaturating_iff_span_col_transpose_eq.1 h
  rw [← coe_unop_transposeMulEquiv (a := g), ← coe_inverseTranspose] at hd
  obtain ⟨t, ht⟩ := TauCeti.exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup (S := S)
    (w₁ := 1) (w₂ := (transposeMulEquiv n g).unop) (c := (transposeMulEquiv n g).unop * u')
    (d := inverseTranspose u)
    (by rwa [Units.val_one]) (by rwa [Units.val_one])
  have h_det : det (inverseTranspose u) = (det u)⁻¹ := by
    rw [← map_inv]
    ext
    simp [val_det_apply, coe_inverseTranspose, -coe_units_inv]
  refine ⟨t, ?_⟩
  rw [map_mul, map_one, one_mul, h_det, mul_assoc, mul_right_inj] at ht
  rw [← ht, mul_comm (det u'), mul_inv_cancel_left]

end Matrix.GeneralLinearGroup
