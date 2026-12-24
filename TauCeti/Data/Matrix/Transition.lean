/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Transition matrices and scaled lifts under ring homomorphisms

For a ring homomorphism $`\iota` from $`A` to $`B` and a subsemiring $`S` of $`A`, we establish
matrix-lifting and transition-matrix identities for semilinear equations $`R \cdot \sigma(M) = M`:
transition-matrix invariance ({forward}`RingHom.map_matrix_inv_mul_eq_self_of_mul_map_eq`),
invertible lifting of $`M^{-1} \cdot N` ({forward}`Matrix.exists_transition_matrix_of_mul_map_eq`),
commuting-twist invariance ({forward}`Matrix.mul_map_map_eq_of_commute`), scaled inverse products
({forward}`Matrix.mul_eq_pow_smul_one_of_map_eq_pow_smul`), compatible-action scaling
({forward}`Matrix.smul_mul_map_eq_of_map_eq_pow_smul`), and scaled endomorphism transition matrices
({forward}`Matrix.exists_map_eq_pow_smul_mul_of_map_eq_pow_smul`).

## Provenance

Adapted and generalized from the grh-lean project (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean][PeriodMatrixBasis] (frobTwist,
exists_transition_matrix, exists_map_mul_smul_eq, the height product in
exists_isPeriodMatrixOf, and exists_frob_of_hasInvariantColumns).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixBasis]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean
-/

public section

namespace RingHom

/-- If {lean}`M` is invertible with $`R \cdot \sigma(M) = M` and {lean}`R * N.map σ = N`, then
{lean}`σ` fixes $`M^{-1} \cdot N`. -/
theorem map_matrix_inv_mul_eq_self_of_mul_map_eq {κ μ B : Type*} [Fintype κ] [DecidableEq κ]
    [Semiring B] (σ : B →+* B) {R : Matrix κ κ B} {M : (Matrix κ κ B)ˣ} {N : Matrix κ μ B}
    (hM : R * M.val.map σ = M.val) (hN : R * N.map σ = N) :
    (M⁻¹.val * N).map σ = M⁻¹.val * N := by
  have h1 : M.val * (M⁻¹.val * N).map σ = N := by
    calc M.val * (M⁻¹.val * N).map σ
        = R * (M.val.map σ * (M⁻¹.val * N).map σ) := by rw [← Matrix.mul_assoc, hM]
      _ = R * (M.val * (M⁻¹.val * N)).map σ := by rw [← Matrix.map_mul]
      _ = N := by rw [← Matrix.mul_assoc, M.mul_inv, Matrix.one_mul, hN]
  calc (M⁻¹.val * N).map σ
      = M⁻¹.val * (M.val * (M⁻¹.val * N).map σ) := by
        rw [← Matrix.mul_assoc, M.inv_mul, Matrix.one_mul]
    _ = M⁻¹.val * N := by rw [h1]

end RingHom

namespace Matrix

section Semiring

variable {κ A B : Type*} [Semiring A] [Semiring B]

/-- If $`M, N` satisfy {lean}`∀ g, R g * (M : Matrix κ κ B).map (σ g) = M` and
{lean}`∀ g, R g * (N : Matrix κ κ B).map (σ g) = N`, and {lean}`σ`-fixed elements lift to
$`S \subseteq A` along injective {lean}`ι`, then $`M^{-1} \cdot N` and $`N^{-1} \cdot M` lift to
mutual inverses over {lean}`S`. -/
theorem exists_transition_matrix_of_mul_map_eq [Fintype κ] [DecidableEq κ] {G : Type*}
    {ι : A →+* B} (hι : Function.Injective ι) {S : Subsemiring A} {σ : G → B →+* B}
    {R : G → Matrix κ κ B} {M N : (Matrix κ κ B)ˣ} (hM : ∀ g, R g * M.val.map (σ g) = M.val)
    (hN : ∀ g, R g * N.val.map (σ g) = N.val)
    (hlift : ∀ b : B, (∀ g, σ g b = b) → ∃ s ∈ S, ι s = b) :
    ∃ X X' : Matrix κ κ A, (∀ i j, X i j ∈ S) ∧ (∀ i j, X' i j ∈ S) ∧
      X.map ι = M⁻¹.val * N.val ∧ X'.map ι = N⁻¹.val * M.val ∧ X' * X = 1 ∧ X * X' = 1 := by
  choose X hX_mem hX using fun i j ↦ hlift ((M⁻¹.val * N.val) i j) fun g ↦
    congrFun (congrFun ((σ g).map_matrix_inv_mul_eq_self_of_mul_map_eq (hM g) (hN g)) i) j
  choose X' hX'_mem hX' using fun i j ↦ hlift ((N⁻¹.val * M.val) i j) fun g ↦
    congrFun (congrFun ((σ g).map_matrix_inv_mul_eq_self_of_mul_map_eq (hN g) (hM g)) i) j
  have hXm : (Matrix.of X).map ι = M⁻¹.val * N.val := Matrix.ext hX
  have hX'm : (Matrix.of X').map ι = N⁻¹.val * M.val := Matrix.ext hX'
  refine ⟨Matrix.of X, Matrix.of X', hX_mem, hX'_mem, hXm, hX'm, Matrix.map_injective hι ?_,
    Matrix.map_injective hι ?_⟩ <;>
    simp [Matrix.map_mul, hXm, hX'm, mul_assoc]

/-- If {lean}`φ` commutes with {lean}`σ` and fixes {lean}`R`, then {lean}`R * M.map σ = M` passes to
{lean}`M.map φ`. -/
theorem mul_map_map_eq_of_commute [Fintype κ] {μ : Type*} {φ σ : B →+* B}
    {R : Matrix κ κ B} {M : Matrix κ μ B}
    (hcomm : ∀ b, φ (σ b) = σ (φ b)) (hR : R.map φ = R) (hM : R * M.map σ = M) :
    R * (M.map φ).map σ = M.map φ := by
  have h := congrArg (Matrix.map · φ) hM
  rw [Matrix.map_mul, hR] at h
  simpa only [Matrix.map_map, Function.comp_def, hcomm] using h

end Semiring

section CommSemiring

variable {κ A B : Type*} [Fintype κ] [CommSemiring A] [CommSemiring B]

/-- If {lean}`U` lifts $`c^a \cdot M` and {lean}`U'` lifts $`c^b \cdot M^{-1}` along injective
{lean}`ι`, then $`U \cdot U' = c^{a + b} \cdot 1`. -/
theorem mul_eq_pow_smul_one_of_map_eq_pow_smul [DecidableEq κ] {ι : A →+* B}
    (hι : Function.Injective ι) {c : A} {a b : ℕ} {M : (Matrix κ κ B)ˣ} {U U' : Matrix κ κ A}
    (hU : U.map ι = ι c ^ a • M.val) (hU' : U'.map ι = ι c ^ b • M⁻¹.val) :
    U * U' = c ^ (a + b) • (1 : Matrix κ κ A) := by
  apply Matrix.map_injective hι; dsimp only
  rw [Matrix.map_mul, hU, hU', smul_mul_smul, ← pow_add, M.mul_inv]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- If {lean}`U` lifts $`c^a \cdot M` along injective {lean}`ι`, {lean}`gA` and {lean}`g` are
compatible, {lean}`R_A.map ι * M.map g = M`, and {lean}`g (ι c) * ι r = ι c`, then
{lean}`(r ^ a • R_A) * U.map gA = U`. -/
theorem smul_mul_map_eq_of_map_eq_pow_smul {μ : Type*} {ι : A →+* B}
    (hι : Function.Injective ι) {gA : A →+* A} {g : B →+* B} (hcomp : ∀ x, ι (gA x) = g (ι x))
    {c r : A} (hcr : g (ι c) * ι r = ι c) {a : ℕ} {R_A : Matrix κ κ A} {U : Matrix κ μ A}
    {M : Matrix κ μ B} (hU : U.map ι = ι c ^ a • M) (hM : R_A.map ι * M.map g = M) :
    (r ^ a • R_A) * U.map gA = U := by
  have hUg : (U.map gA).map ι = g (ι c) ^ a • M.map g := by
    ext i j; simpa [hcomp] using congrArg g (congrFun (congrFun hU i) j)
  have hR : (r ^ a • R_A).map ι = ι r ^ a • R_A.map ι := by ext i j; simp
  apply Matrix.map_injective hι; dsimp only
  rw [Matrix.map_mul, hR, hUg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow,
    mul_comm (ι r), hcr, hM, hU]

/-- If {lean}`U` lifts $`(e \cdot \tau)^a \cdot M`,
$`\varphi(\iota(\tau)) = \iota(e \cdot \tau \cdot v)`, {lean}`φA e ∈ S` has inverse $`w \in S`, and
$`X, X'` over {lean}`S` satisfy $`X' \cdot X = 1` and $`\iota(X) = M^{-1} \cdot \varphi(M)`, then
the scaled transition matrices $`F = \varphi_A(e)^a \cdot X` and $`F' = w^a \cdot X'` lie over
{lean}`S`, satisfy $`F' \cdot F = F \cdot F' = 1`, and give $`\varphi_A(U) = v^a \cdot (U \cdot F)`.
-/
theorem exists_map_eq_pow_smul_mul_of_map_eq_pow_smul [DecidableEq κ] {ι : A →+* B}
    (hι : Function.Injective ι) {φA : A →+* A} {φ : B →+* B} (hcomp : ∀ x, ι (φA x) = φ (ι x))
    {S : Subsemiring A} {e τ v w : A} {a : ℕ} {M : (Matrix κ κ B)ˣ} {U : Matrix κ κ A}
    (hU : U.map ι = ι (e * τ) ^ a • M.val) (hφτ : φ (ι τ) = ι (e * τ * v)) (hφe : φA e ∈ S)
    (hw : w ∈ S) (hwe : w * φA e = 1) {X X' : Matrix κ κ A} (hX_mem : ∀ i j, X i j ∈ S)
    (hX'_mem : ∀ i j, X' i j ∈ S) (hX : X.map ι = M⁻¹.val * M.val.map φ) (hX'X : X' * X = 1) :
    ∃ F F' : Matrix κ κ A, (∀ i j, F i j ∈ S) ∧ (∀ i j, F' i j ∈ S) ∧
      F' * F = 1 ∧ F * F' = 1 ∧ U.map φA = v ^ a • (U * F) := by
  have hXX' : X * X' = 1 := mul_eq_one_comm.mp hX'X
  refine ⟨φA e ^ a • X, w ^ a • X', fun i j ↦ S.mul_mem (S.pow_mem hφe a) (hX_mem i j),
    fun i j ↦ S.mul_mem (S.pow_mem hw a) (hX'_mem i j),
    by rw [smul_mul_smul, ← mul_pow, hwe, one_pow, one_smul, hX'X],
    by rw [smul_mul_smul, ← mul_pow, mul_comm (φA e), hwe, one_pow, one_smul, hXX'],
    Matrix.map_injective hι ?_⟩
  have hUφ : (U.map φA).map ι = (φ (ι e) * ι (e * τ * v)) ^ a • M.val.map φ := by
    ext i j; simpa [hcomp, hφτ, map_mul, mul_pow] using congrArg φ (congrFun (congrFun hU i) j)
  have hF : (φA e ^ a • X).map ι = φ (ι e) ^ a • (M⁻¹.val * M.val.map φ) := by
    ext i j; simpa [hcomp] using congrArg (φ (ι e) ^ a * ·) (congrFun (congrFun hX i) j)
  have hmul : (U * (φA e ^ a • X)).map ι = (ι (e * τ) * φ (ι e)) ^ a • M.val.map φ := by
    rw [Matrix.map_mul, hU, hF, smul_mul_smul, ← mul_pow, ← mul_assoc, M.mul_inv, one_mul]
  dsimp only; rw [hUφ]; ext i j
  have he := congrFun (congrFun hmul i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow] at he ⊢
  rw [he]; simp only [mul_pow]; ac_rfl

end CommSemiring

end Matrix
