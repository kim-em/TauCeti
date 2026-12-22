/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Algebra.Lie.Symplectic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The quaternionic unitary Lie algebra $`\mathfrak{sp}(p, q)`

Let $`n = p + q` and let $`D` = {name}`LieAlgebra.Orthogonal.indefiniteDiagonal` applied to $`p`,
$`q` and $`\mathbb{C}` be the diagonal matrix of signature $`(p, q)`. On $`\mathbb{C}^{2n}`, indexed
by $`(p \oplus q) \oplus (p \oplus q)`, put $`K = \operatorname{fromBlocks}(D, 0, 0, D)`
({forward}`TauCeti.quaternionicUnitaryGram` of $`p` and $`q`), the Gram matrix of a Hermitian form
of signature $`(2p, 2q)`. The real Lie algebra $`\mathfrak{sp}(p, q)`
({forward}`TauCeti.quaternionicUnitaryLieAlgebra` of $`p` and $`q`) is the set of complex matrices
$`X` in the complex symplectic Lie algebra $`\mathfrak{sp}_{2n}(\mathbb{C})`, that is
{name}`LieAlgebra.Symplectic.sp` of $`p \oplus q` over $`\mathbb{C}` with
$`X^{\mathsf{H}} K = -(K X)`. It is a real, not a complex, Lie subalgebra of
$`\mathfrak{gl}_{2n}(\mathbb{C})`; for $`q` empty it is the compact symplectic Lie algebra
$`\mathfrak{sp}(n)`.

$`\mathfrak{sp}(p, q)` is closed under conjugate transpose
({forward}`TauCeti.conjTranspose_mem_quaternionicUnitaryLieAlgebra`), and its centre is trivial
({forward}`TauCeti.center_quaternionicUnitaryLieAlgebra_eq_bot`). For the latter, conjugation by
$`K` preserves $`\mathfrak{sp}_{2n}(\mathbb{C})` because $`K` commutes with the symplectic matrix
$`J` and is symmetric. So each $`Y \in \mathfrak{sp}_{2n}(\mathbb{C})` is $`2 Y = A - i B` with
$`A = Y - K Y^{\mathsf{H}} K` and $`B = i (Y + K Y^{\mathsf{H}} K)` in $`\mathfrak{sp}(p, q)`. A
central element of $`\mathfrak{sp}(p, q)` therefore commutes with all of
$`\mathfrak{sp}_{2n}(\mathbb{C})`, so it is scalar ({name}`Matrix.mem_range_scalar_of_commute_sp`),
and a scalar symplectic matrix is zero ({name}`Matrix.scalar_mem_sp_iff`).

## Main definitions

* {forward}`TauCeti.quaternionicUnitaryGram` of $`p` and $`q`: the Hermitian Gram matrix
  $`K = \operatorname{fromBlocks}(D, 0, 0, D)`.
* {forward}`TauCeti.quaternionicUnitaryLieAlgebra` of $`p` and $`q`: the real Lie algebra
  $`\mathfrak{sp}(p, q)`.
* {forward}`TauCeti.quaternionicUnitaryWeight`: the diagonal of $`K`.

## Main results

* {forward}`TauCeti.mem_quaternionicUnitaryLieAlgebra_iff_forall`: membership in
  $`\mathfrak{sp}(p, q)` entrywise: the blocks $`B` and $`C` of $`X = [[A, B], [C, D]]` are
  symmetric, $`D = -A^T`, and
  $`\operatorname{conj}(X_{\alpha, \beta}, k_{\alpha}) = -k_{\beta}(X_{\beta, \alpha})` for the
  diagonal $`k` of $`K`.
* {forward}`TauCeti.apply_eq_zero_of_mem_quaternionicUnitaryLieAlgebra_of_isHermitian`: the entries
  of a Hermitian element of $`\mathfrak{sp}(p, q)` between two indices of the same weight vanish.
* {forward}`TauCeti.conjTranspose_mem_quaternionicUnitaryLieAlgebra`: $`\mathfrak{sp}(p, q)` is
  closed under conjugate transpose.
* {forward}`TauCeti.center_quaternionicUnitaryLieAlgebra_eq_bot`: the centre of
  $`\mathfrak{sp}(p, q)` is trivial.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Birkhäuser, 2002, Chapter I (the real
  form $`\mathfrak{sp}(p, q)` among the examples of semisimple Lie algebras, realized inside
  $`\mathfrak{sp}(n, \mathbb{C})` through the Hermitian form of
  $`\operatorname{diag}(I_{p,q}, I_{p,q})`).
-/

public section

open LieAlgebra LieAlgebra.Orthogonal LieAlgebra.Symplectic Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The Gram matrix $`K = \operatorname{fromBlocks}(D, 0, 0, D)` of the Hermitian form of signature
$`(2p, 2q)` on $`\mathbb{C}^{2(p + q)}` preserved by $`\mathfrak{sp}(p, q)`, for
$`D = \operatorname{diag}(1, \ldots, 1, -1, \ldots, -1)` the indefinite diagonal matrix of signature
$`(p, q)`. -/
def quaternionicUnitaryGram : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ :=
  fromBlocks (indefiniteDiagonal p q ℂ) 0 0 (indefiniteDiagonal p q ℂ)

omit [Fintype p] [Fintype q] in
/-- $`K = \operatorname{fromBlocks}(D, 0, 0, D)` for $`D` the indefinite diagonal matrix of
signature $`(p, q)`. -/
theorem quaternionicUnitaryGram_def :
    quaternionicUnitaryGram p q =
      fromBlocks (indefiniteDiagonal p q ℂ) 0 0 (indefiniteDiagonal p q ℂ) :=
  (rfl)

variable {p q}

/-- $`K \cdot K = 1`. -/
@[simp]
theorem quaternionicUnitaryGram_mul_quaternionicUnitaryGram :
    quaternionicUnitaryGram p q * quaternionicUnitaryGram p q = 1 := by
  simp [quaternionicUnitaryGram, fromBlocks_multiply, indefiniteDiagonal_mul_indefiniteDiagonal,
    ← fromBlocks_one]

/-- $`K \cdot (K \cdot M) = M`. -/
@[simp]
theorem quaternionicUnitaryGram_mul_quaternionicUnitaryGram_mul
    (M : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) :
    quaternionicUnitaryGram p q * (quaternionicUnitaryGram p q * M) = M := by
  rw [← Matrix.mul_assoc, quaternionicUnitaryGram_mul_quaternionicUnitaryGram, Matrix.one_mul]

/-- $`M \cdot K \cdot K = M`. -/
@[simp]
theorem mul_quaternionicUnitaryGram_mul_quaternionicUnitaryGram
    (M : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) :
    M * quaternionicUnitaryGram p q * quaternionicUnitaryGram p q = M := by
  rw [Matrix.mul_assoc, quaternionicUnitaryGram_mul_quaternionicUnitaryGram, Matrix.mul_one]

omit [Fintype p] [Fintype q] in
/-- $`K` is Hermitian. -/
@[simp]
theorem conjTranspose_quaternionicUnitaryGram :
    (quaternionicUnitaryGram p q)ᴴ = quaternionicUnitaryGram p q := by
  simp [quaternionicUnitaryGram, fromBlocks_conjTranspose,
    (isHermitian_indefiniteDiagonal (p := p) (q := q) (R := ℂ)).eq]

omit [Fintype p] [Fintype q] in
/-- $`K` is symmetric. -/
@[simp]
theorem transpose_quaternionicUnitaryGram :
    (quaternionicUnitaryGram p q)ᵀ = quaternionicUnitaryGram p q := by
  simp [quaternionicUnitaryGram, indefiniteDiagonal]

/-- $`K` commutes with the standard symplectic matrix {name}`J`. -/
theorem commute_quaternionicUnitaryGram_J :
    Commute (quaternionicUnitaryGram p q) (J (p ⊕ q) ℂ) := by
  simp [Commute, SemiconjBy, quaternionicUnitaryGram, J, fromBlocks_multiply]

/-- Conjugation by $`K` preserves the complex symplectic Lie algebra. -/
theorem quaternionicUnitaryGram_mul_mul_mem_sp
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ} (hX : X ∈ sp (p ⊕ q) ℂ) :
    quaternionicUnitaryGram p q * X * quaternionicUnitaryGram p q ∈ sp (p ⊕ q) ℂ := by
  rw [mem_sp] at hX ⊢
  rw [transpose_mul, transpose_mul, transpose_quaternionicUnitaryGram, Matrix.mul_assoc,
    Matrix.mul_assoc, commute_quaternionicUnitaryGram_J.eq, ← Matrix.mul_assoc Xᵀ, hX]
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    commute_quaternionicUnitaryGram_J.eq]

variable (p q)

/-- The *quaternionic unitary Lie algebra* $`\mathfrak{sp}(p, q)`: the real Lie subalgebra of the
complex matrices $`X` in the complex symplectic Lie algebra $`\mathfrak{sp}_{2(p + q)}(\mathbb{C})`
with $`X^{\mathsf{H}} K = -(K X)`, for $`K` = {lean}`TauCeti.quaternionicUnitaryGram p q` the Gram
matrix of signature $`(2p, 2q)`. -/
def quaternionicUnitaryLieAlgebra :
    LieSubalgebra ℝ (Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) where
  carrier := {X | X ∈ sp (p ⊕ q) ℂ ∧
    Xᴴ * quaternionicUnitaryGram p q = -(quaternionicUnitaryGram p q * X)}
  add_mem' {X Y} hX hY := ⟨add_mem hX.1 hY.1, by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hX.2, hY.2, neg_add]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' r X hX := ⟨by simpa [Complex.coe_smul] using (sp (p ⊕ q) ℂ).smul_mem (r : ℂ) hX.1, by
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, hX.2, smul_neg]⟩
  lie_mem' {X Y} hX hY := by
    refine ⟨(sp (p ⊕ q) ℂ).lie_mem hX.1 hY.1, ?_⟩
    obtain ⟨-, hX⟩ := hX
    obtain ⟨-, hY⟩ := hY
    have hX' (A : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) :
        Xᴴ * (quaternionicUnitaryGram p q * A) = -(quaternionicUnitaryGram p q * (X * A)) := by
      rw [← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc]
    have hY' (A : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) :
        Yᴴ * (quaternionicUnitaryGram p q * A) = -(quaternionicUnitaryGram p q * (Y * A)) := by
      rw [← Matrix.mul_assoc, hY, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hX, hY, hX', hY', Matrix.mul_neg, neg_neg]
    abel

variable {p q}

/-- Membership in $`\mathfrak{sp}(p, q)`: $`X \in \mathfrak{sp}_{2(p + q)}(\mathbb{C})` and
$`X^{\mathsf{H}} K = -(K X)`. -/
@[simp]
theorem mem_quaternionicUnitaryLieAlgebra_iff
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ} :
    X ∈ quaternionicUnitaryLieAlgebra p q ↔ X ∈ sp (p ⊕ q) ℂ ∧
      Xᴴ * quaternionicUnitaryGram p q = -(quaternionicUnitaryGram p q * X) :=
  Iff.rfl

/-- $`\mathfrak{sp}(p, q)` is closed under conjugate transpose. -/
theorem conjTranspose_mem_quaternionicUnitaryLieAlgebra
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ}
    (hX : X ∈ quaternionicUnitaryLieAlgebra p q) : Xᴴ ∈ quaternionicUnitaryLieAlgebra p q := by
  obtain ⟨hsp, h⟩ := mem_quaternionicUnitaryLieAlgebra_iff.mp hX
  refine mem_quaternionicUnitaryLieAlgebra_iff.mpr ⟨conjTranspose_mem_sp hsp, ?_⟩
  rw [conjTranspose_conjTranspose]
  calc X * quaternionicUnitaryGram p q
      = -(quaternionicUnitaryGram p q * -(quaternionicUnitaryGram p q * X) *
          quaternionicUnitaryGram p q) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg,
          quaternionicUnitaryGram_mul_quaternionicUnitaryGram_mul]
    _ = -(quaternionicUnitaryGram p q * (Xᴴ * quaternionicUnitaryGram p q) *
          quaternionicUnitaryGram p q) := by rw [h]
    _ = -(quaternionicUnitaryGram p q * Xᴴ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, quaternionicUnitaryGram_mul_quaternionicUnitaryGram,
          Matrix.mul_one]

section Weight

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The diagonal of the Gram matrix $`K` of $`\mathfrak{sp}(p, q)`: $`1` on the indices from
{lean}`p` and $`-1` on those from {lean}`q`, in both copies of $`p \oplus q`. -/
def quaternionicUnitaryWeight : (p ⊕ q) ⊕ (p ⊕ q) → ℂ :=
  Sum.elim (Sum.elim (fun _ ↦ 1) fun _ ↦ -1) (Sum.elim (fun _ ↦ 1) fun _ ↦ -1)

@[simp]
theorem quaternionicUnitaryWeight_inl_inl (a : p) :
    quaternionicUnitaryWeight (p := p) (q := q) (.inl (.inl a)) = 1 :=
  (rfl)

@[simp]
theorem quaternionicUnitaryWeight_inl_inr (a : q) :
    quaternionicUnitaryWeight (p := p) (q := q) (.inl (.inr a)) = -1 :=
  (rfl)

@[simp]
theorem quaternionicUnitaryWeight_inr_inl (a : p) :
    quaternionicUnitaryWeight (p := p) (q := q) (.inr (.inl a)) = 1 :=
  (rfl)

@[simp]
theorem quaternionicUnitaryWeight_inr_inr (a : q) :
    quaternionicUnitaryWeight (p := p) (q := q) (.inr (.inr a)) = -1 :=
  (rfl)

end Weight

omit [Fintype p] [Fintype q] in
/-- The Gram matrix $`K` of $`\mathfrak{sp}(p, q)` is diagonal. -/
theorem quaternionicUnitaryGram_eq_diagonal :
    quaternionicUnitaryGram p q = diagonal quaternionicUnitaryWeight := by
  rw [quaternionicUnitaryGram_def, indefiniteDiagonal, fromBlocks_diagonal]
  refine congrArg diagonal (funext fun α ↦ ?_)
  rcases α with (_ | _) | (_ | _) <;> simp

/-- *Membership in $`\mathfrak{sp}(p, q)`, entrywise*: the blocks $`B` and $`C` of
$`X = [[A, B], [C, D]]` are symmetric, $`D = -A^T`, and
$`\operatorname{conj}(X_{\alpha, \beta}, k_{\alpha}) = -k_{\beta}(X_{\beta, \alpha})` for the
diagonal $`k` of the Gram matrix $`K`. -/
theorem mem_quaternionicUnitaryLieAlgebra_iff_forall
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ} :
    X ∈ quaternionicUnitaryLieAlgebra p q ↔
      (∀ a b, X (.inl a) (.inr b) = X (.inl b) (.inr a)) ∧
      (∀ a b, X (.inr a) (.inl b) = X (.inr b) (.inl a)) ∧
      (∀ a b, X (.inr a) (.inr b) = -X (.inl b) (.inl a)) ∧
      ∀ α β, star (X α β) * quaternionicUnitaryWeight α =
        -(quaternionicUnitaryWeight β * X β α) := by
  rw [mem_quaternionicUnitaryLieAlgebra_iff, mem_symplecticLieAlgebra_iff, and_assoc, and_assoc,
    quaternionicUnitaryGram_eq_diagonal]
  simp only [← Matrix.ext_iff, Matrix.neg_apply, conjTranspose_apply, mul_diagonal, diagonal_mul]
  exact Iff.rfl.and (Iff.rfl.and (Iff.rfl.and ⟨fun h α β ↦ h β α, fun h β α ↦ h α β⟩))

/-- A Hermitian element of $`\mathfrak{sp}(p, q)` anticommutes with the Gram matrix $`K`, so its
entries between two indices of the same weight vanish. -/
theorem apply_eq_zero_of_mem_quaternionicUnitaryLieAlgebra_of_isHermitian
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ}
    (hX : X ∈ quaternionicUnitaryLieAlgebra p q) (hXh : X.IsHermitian) (α β)
    (h : quaternionicUnitaryWeight α = quaternionicUnitaryWeight β) : X α β = 0 := by
  have h2 := (mem_quaternionicUnitaryLieAlgebra_iff_forall.mp hX).2.2.2 β α
  rw [hXh.apply α β, ← h] at h2
  have h3 : (quaternionicUnitaryWeight α + quaternionicUnitaryWeight α) * X α β = 0 := by
    linear_combination h2
  rcases α with (_ | _) | (_ | _) <;>
    simp only [quaternionicUnitaryWeight_inl_inl, quaternionicUnitaryWeight_inl_inr,
      quaternionicUnitaryWeight_inr_inl, quaternionicUnitaryWeight_inr_inr, mul_eq_zero,
      add_self_eq_zero, neg_eq_zero, one_ne_zero, false_or] at h3 <;> exact h3

/-- A matrix commuting with every element of $`\mathfrak{sp}(p, q)` commutes with every element of
the complex symplectic Lie algebra $`\mathfrak{sp}_{2(p+q)}(\mathbb{C})`. -/
theorem commute_of_forall_mem_quaternionicUnitaryLieAlgebra
    {Z Y : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ}
    (hZ : ∀ X ∈ quaternionicUnitaryLieAlgebra p q, Commute Z X) (hY : Y ∈ sp (p ⊕ q) ℂ) :
    Commute Z Y := by
  set K := quaternionicUnitaryGram p q
  have hσ : K * Yᴴ * K ∈ sp (p ⊕ q) ℂ :=
    quaternionicUnitaryGram_mul_mul_mem_sp (conjTranspose_mem_sp hY)
  have hA : Y - K * Yᴴ * K ∈ quaternionicUnitaryLieAlgebra p q := by
    refine mem_quaternionicUnitaryLieAlgebra_iff.mpr ⟨sub_mem hY hσ, ?_⟩
    simp only [K, conjTranspose_sub, conjTranspose_mul, conjTranspose_quaternionicUnitaryGram,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      quaternionicUnitaryGram_mul_quaternionicUnitaryGram, Matrix.mul_one,
      quaternionicUnitaryGram_mul_quaternionicUnitaryGram_mul]
    abel
  have hB : Complex.I • (Y + K * Yᴴ * K) ∈ quaternionicUnitaryLieAlgebra p q := by
    refine mem_quaternionicUnitaryLieAlgebra_iff.mpr ⟨(sp (p ⊕ q) ℂ).smul_mem _ (add_mem hY hσ), ?_⟩
    simp only [K, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_quaternionicUnitaryGram, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_I, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      quaternionicUnitaryGram_mul_quaternionicUnitaryGram_mul, neg_smul, smul_add]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc,
      quaternionicUnitaryGram_mul_quaternionicUnitaryGram, Matrix.mul_one]
    abel
  have h2 : (2 : ℂ) • Y = (Y - K * Yᴴ * K) - Complex.I • (Complex.I • (Y + K * Yᴴ * K)) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    abel
  have hc : Commute Z ((2 : ℂ) • Y) := by
    rw [h2]
    exact ((hZ _ hA).sub_right ((hZ _ hB).smul_right _))
  have h := hc.eq
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ two_ne_zero h

variable (p q)

/-- The *centre of $`\mathfrak{sp}(p, q)` is trivial*. -/
theorem center_quaternionicUnitaryLieAlgebra_eq_bot :
    center ℝ (quaternionicUnitaryLieAlgebra p q) = ⊥ := by
  refine (LieSubmodule.eq_bot_iff _).mpr fun ⟨Z, hZq⟩ hZ ↦ ?_
  rw [LieModule.mem_maxTrivSubmodule] at hZ
  have hcomm (X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ)
      (hX : X ∈ quaternionicUnitaryLieAlgebra p q) : Commute Z X := by
    have := congrArg Subtype.val (hZ ⟨X, hX⟩)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at this
    exact this.symm
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_sp Z
    fun Y hY ↦ commute_of_forall_mem_quaternionicUnitaryLieAlgebra hcomm hY
  exact Subtype.ext ((scalar_mem_sp_iff c).mp (mem_quaternionicUnitaryLieAlgebra_iff.mp hZq).1)

end TauCeti
