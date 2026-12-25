/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperbolic bases for the standard hermitian form

Let $`R` be a commutative ring with involution {name}`star` possessing elements $`c` with
{forward_lean}`star c * c = -1` and $`\tau` with {forward_lean}`τ + star τ = 1`. In rank $`2`, the
explicit matrix {forward_lean}`C = !![1, star τ; c, -(τ * c)]`
({forward_lean}`TauCeti.hyperbolicBasisFinTwo c τ`) transforms the standard hermitian form $`1` into
the hyperbolic plane {lean}`!![0, 1; 1, 0]`, i.e.
$`C^H C = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}`, and has unit determinant $`-c`.

In any finite rank $`\ge 2`, combining $`C` on two coordinates with the identity on the remaining
coordinates produces a change-of-basis matrix $`B` satisfying
$`B^H B = \operatorname{fromBlocks}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 0, 0, 1\right)`
({forward}`Equiv.conjTranspose_mul_hyperbolicBasis` and
{forward}`TauCeti.exists_conjTranspose_mul_eq_fromBlocks_hyperbolic`). At a finite place of a CM
field this splits off a hyperbolic plane from the standard hermitian form, enabling disintegration
of volume along its quadrics.

## Main definitions and results

* {forward}`TauCeti.hyperbolicBasisFinTwo`: the $`2 \times 2` change-of-basis matrix
  {forward_lean}`!![1, star τ; c, -(τ * c)]`.
* {forward}`TauCeti.conjTranspose_mul_hyperbolicBasisFinTwo`:
  $`C^H C = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}` whenever {forward_lean}`star c * c = -1`
  and {forward_lean}`τ + star τ = 1`.
* {forward}`TauCeti.det_hyperbolicBasisFinTwo` and
  {forward}`TauCeti.isUnit_det_hyperbolicBasisFinTwo`: $`\det C = -c`, which is a unit whenever
  {forward_lean}`star c * c = -1`.
* {forward}`TauCeti.hyperbolicBasisFinTwo_def`, {forward}`Equiv.hyperbolicBasis_def`, and the
  {attr}`@[simp]` entry lemmas {forward}`TauCeti.hyperbolicBasisFinTwo_apply_zero_zero`,
  {forward}`TauCeti.hyperbolicBasisFinTwo_apply_zero_one`,
  {forward}`TauCeti.hyperbolicBasisFinTwo_apply_one_zero`,
  {forward}`TauCeti.hyperbolicBasisFinTwo_apply_one_one`,
  {forward}`Equiv.hyperbolicBasis_symm_inl_inl`, {forward}`Equiv.hyperbolicBasis_symm_inl_inr`,
  {forward}`Equiv.hyperbolicBasis_symm_inr_inl` and {forward}`Equiv.hyperbolicBasis_symm_inr_inr`.
* {forward}`Equiv.hyperbolicBasis`: block-diagonal extension
  $`\operatorname{submatrix}(\operatorname{fromBlocks}(C, 0, 0, 1), e, \operatorname{id})` along any
  equivalence {forward_lean}`e : κ ≃ Fin 2 ⊕ α`.
* {forward}`Equiv.conjTranspose_mul_hyperbolicBasis`:
  $`B^H B = \operatorname{fromBlocks}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 0, 0, 1\right)`.
* {forward}`TauCeti.exists_conjTranspose_mul_eq_fromBlocks_hyperbolic`: existence of a hyperbolic
  basis
  $`B \in \operatorname{Matrix}(\kappa, \operatorname{Fin}(2) \oplus \operatorname{Fin}(\operatorname{card}(\kappa) - 2), R)`
  whenever $`2 \le \operatorname{card}(\kappa)`.
* {forward}`TauCeti.conjTranspose_mul_mul_hyperbolicBasis`: precomposing an orthonormal family
  $`k^H H k = 1` with the basis {forward}`Equiv.hyperbolicBasis` built from $`e`, $`c` and
  $`\tau` transforms $`H` to
  $`\operatorname{fromBlocks}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 0, 0, 1\right)`.

## Provenance

Adapted and generalized (from the source's semilocal fields / integral places to arbitrary
{forward_lean}`[CommRing R]` {name}`StarRing` $`R`, adding the explicit
{forward (full := TauCeti.hyperbolicBasisFinTwo)}`hyperbolicBasisFinTwo`, determinant/unit
properties, and equivalence-indexed {forward (full := Equiv.hyperbolicBasis)}`hyperbolicBasis`) from
the source's lemma New.Floors.IntegralPlace.exists_hyperbolic_basis in
[grh/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean][StandardQuadrics] of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[StandardQuadrics]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix

namespace TauCeti

/-- The $`2 \times 2` matrix {lean}`!![1, star τ; c, -(τ * c)]` sending the standard hermitian form
$`1` to the hyperbolic plane {lean}`!![0, 1; 1, 0]` whenever {lean}`star c * c = -1` and
{forward_lean}`τ + star τ = 1`. -/
def hyperbolicBasisFinTwo {R : Type*} [Mul R] [One R] [Neg R] [Star R] (c τ : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![1, star τ; c, -(τ * c)]

section Entries

variable {R : Type*} [One R] [Mul R] [Neg R] [Star R]

/-- The defining entries of {lean}`hyperbolicBasisFinTwo c τ`. -/
theorem hyperbolicBasisFinTwo_def (c τ : R) :
    hyperbolicBasisFinTwo c τ = !![1, star τ; c, -(τ * c)] := by
  rw [hyperbolicBasisFinTwo]

/-- The $`(0, 0)` entry of {lean}`hyperbolicBasisFinTwo c τ` is $`1`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_zero_zero (c τ : R) : hyperbolicBasisFinTwo c τ 0 0 = 1 := by
  simp [hyperbolicBasisFinTwo]

/-- The $`(0, 1)` entry of {lean}`hyperbolicBasisFinTwo c τ` is {lean}`star τ`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_zero_one (c τ : R) :
    hyperbolicBasisFinTwo c τ 0 1 = star τ := by
  simp [hyperbolicBasisFinTwo]

/-- The $`(1, 0)` entry of {lean}`hyperbolicBasisFinTwo c τ` is {lean}`c`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_one_zero (c τ : R) : hyperbolicBasisFinTwo c τ 1 0 = c := by
  simp [hyperbolicBasisFinTwo]

/-- The $`(1, 1)` entry of {lean}`hyperbolicBasisFinTwo c τ` is $`-(\tau \cdot c)`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_one_one (c τ : R) :
    hyperbolicBasisFinTwo c τ 1 1 = -(τ * c) := by
  simp [hyperbolicBasisFinTwo]

end Entries

section Determinant

variable {R : Type*} [CommRing R] [Star R]

/-- The determinant of {lean}`hyperbolicBasisFinTwo c τ` is $`-c` whenever {lean}`τ + star τ = 1`.
-/
theorem det_hyperbolicBasisFinTwo {c τ : R} (hτ : τ + star τ = 1) :
    (hyperbolicBasisFinTwo c τ).det = -c := by
  rw [hyperbolicBasisFinTwo, det_fin_two_of]
  linear_combination -c * hτ

/-- The matrix {lean}`hyperbolicBasisFinTwo c τ` has unit determinant whenever
{lean}`star c * c = -1` and {lean}`τ + star τ = 1`. -/
theorem isUnit_det_hyperbolicBasisFinTwo {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    IsUnit (hyperbolicBasisFinTwo c τ).det := by
  rw [det_hyperbolicBasisFinTwo hτ]
  exact isUnit_iff_exists_inv.mpr ⟨star c, by linear_combination -hc⟩

end Determinant

section Congruence

variable {R : Type*} [CommRing R] [StarRing R]

/-- When {lean}`star c * c = -1` and {lean}`τ + star τ = 1`,
{forward_lean}`C = hyperbolicBasisFinTwo c τ` satisfies {forward_lean}`Cᴴ * C = !![0, 1; 1, 0]`. -/
theorem conjTranspose_mul_hyperbolicBasisFinTwo {c τ : R} (hc : star c * c = -1)
    (hτ : τ + star τ = 1) :
    (hyperbolicBasisFinTwo c τ)ᴴ * hyperbolicBasisFinTwo c τ = !![0, 1; 1, 0] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [hyperbolicBasisFinTwo, conjTranspose_apply, of_apply, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, cons_val_fin_one, star_one, star_star, star_neg, star_mul]
  · linear_combination hc
  · linear_combination hτ - τ * hc
  · linear_combination hτ - star τ * hc
  · linear_combination (τ * star τ) * hc

end Congruence

end TauCeti

namespace Equiv

open TauCeti

/-- The block change-of-basis matrix placing {lean}`hyperbolicBasisFinTwo c τ` on the {lean}`Fin 2`
block and the identity on {lean}`α`, reindexed along {lean}`e : κ ≃ Fin 2 ⊕ α`. -/
def hyperbolicBasis {R κ α : Type*} [Zero R] [One R] [Mul R] [Neg R] [Star R] [DecidableEq α]
    (e : κ ≃ Fin 2 ⊕ α) (c τ : R) : Matrix κ (Fin 2 ⊕ α) R :=
  (fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1).submatrix e id

section BlockEntries

variable {R κ α : Type*} [Zero R] [One R] [Mul R] [Neg R] [Star R] [DecidableEq α]

/-- The defining block structure of {lean}`hyperbolicBasis e c τ`. -/
theorem hyperbolicBasis_def (e : κ ≃ Fin 2 ⊕ α) (c τ : R) :
    hyperbolicBasis e c τ = (fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1).submatrix e id := by
  rw [hyperbolicBasis]

/-- The entries of {lean}`hyperbolicBasis e c τ` are those of the block matrix at {lean}`e k`. -/
theorem hyperbolicBasis_apply (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (k : κ) (j : Fin 2 ⊕ α) :
    hyperbolicBasis e c τ k j = fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1 (e k) j := by
  rw [hyperbolicBasis_def, submatrix_apply, id]

/-- On the {lean}`Fin 2` block, {lean}`hyperbolicBasis e c τ` has the entries of
{lean}`hyperbolicBasisFinTwo c τ`. -/
@[simp]
theorem hyperbolicBasis_symm_inl_inl (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (i j : Fin 2) :
    hyperbolicBasis e c τ (e.symm (Sum.inl i)) (Sum.inl j) = hyperbolicBasisFinTwo c τ i j := by
  simp [hyperbolicBasis_apply]

/-- The upper-right block of {lean}`hyperbolicBasis e c τ` vanishes. -/
@[simp]
theorem hyperbolicBasis_symm_inl_inr (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (i : Fin 2) (b : α) :
    hyperbolicBasis e c τ (e.symm (Sum.inl i)) (Sum.inr b) = 0 := by
  simp [hyperbolicBasis_apply]

/-- The lower-left block of {lean}`hyperbolicBasis e c τ` vanishes. -/
@[simp]
theorem hyperbolicBasis_symm_inr_inl (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (a : α) (j : Fin 2) :
    hyperbolicBasis e c τ (e.symm (Sum.inr a)) (Sum.inl j) = 0 := by
  simp [hyperbolicBasis_apply]

/-- On the {lean}`α` block, {lean}`hyperbolicBasis e c τ` is the identity. -/
@[simp]
theorem hyperbolicBasis_symm_inr_inr (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (a b : α) :
    hyperbolicBasis e c τ (e.symm (Sum.inr a)) (Sum.inr b) = (1 : Matrix α α R) a b := by
  simp [hyperbolicBasis_apply]

end BlockEntries

section Congruence

variable {R : Type*} [CommRing R] [StarRing R]

/-- Along any equivalence {lean}`e : κ ≃ Fin 2 ⊕ α`, the matrix
$`B = \operatorname{hyperbolicBasis}(e, c, \tau)` satisfies
$`B^H B = \operatorname{fromBlocks}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 0, 0, 1\right)`
whenever {lean}`star c * c = -1` and {lean}`τ + star τ = 1`. -/
theorem conjTranspose_mul_hyperbolicBasis {κ α : Type*} [Fintype κ] [DecidableEq α]
    (e : κ ≃ Fin 2 ⊕ α) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    (hyperbolicBasis e c τ)ᴴ * hyperbolicBasis e c τ = fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  have : Fintype α :=
    Fintype.ofInjective (e.symm ∘ Sum.inr) (e.symm.injective.comp Sum.inr_injective)
  rw [hyperbolicBasis, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, conjTranspose_one]
  simp [conjTranspose_mul_hyperbolicBasisFinTwo hc hτ]

end Congruence

end Equiv

namespace TauCeti

section Congruence

variable {R : Type*} [CommRing R] [StarRing R]

/-- Any finite type {lean}`κ` with {lean}`2 ≤ Fintype.card κ` admits a change-of-basis matrix
$`B \in \operatorname{Matrix}(\kappa, \operatorname{Fin}(2) \oplus \operatorname{Fin}(\operatorname{card}(\kappa) - 2), R)`
with
$`B^H B = \operatorname{fromBlocks}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 0, 0, 1\right)`
whenever {lean}`star c * c = -1` and {lean}`τ + star τ = 1`. -/
theorem exists_conjTranspose_mul_eq_fromBlocks_hyperbolic {κ : Type*} [Fintype κ]
    (hκ : 2 ≤ Fintype.card κ) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R,
      Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  have hcard : Fintype.card κ = Fintype.card (Fin 2 ⊕ Fin (Fintype.card κ - 2)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hκ]
  exact ⟨Equiv.hyperbolicBasis (Fintype.equivOfCardEq hcard) c τ,
    Equiv.conjTranspose_mul_hyperbolicBasis _ hc hτ⟩

/-- If {lean}`kᴴ * H * k = 1` (an orthonormal family for a hermitian form {lean}`H`), then
precomposing with {lean}`Equiv.hyperbolicBasis e c τ` transforms {lean}`H` to
$`\operatorname{fromBlocks}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, 0, 0, 1\right)`.
-/
theorem conjTranspose_mul_mul_hyperbolicBasis {m κ α : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] [DecidableEq α] {H : Matrix m m R} {k : Matrix m κ R} (hk : kᴴ * H * k = 1)
    (e : κ ≃ Fin 2 ⊕ α) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    (k * e.hyperbolicBasis c τ)ᴴ * H * (k * e.hyperbolicBasis c τ) =
      fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  calc (k * e.hyperbolicBasis c τ)ᴴ * H * (k * e.hyperbolicBasis c τ)
      = (e.hyperbolicBasis c τ)ᴴ * (kᴴ * H * k) * e.hyperbolicBasis c τ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (e.hyperbolicBasis c τ)ᴴ * e.hyperbolicBasis c τ := by rw [hk, Matrix.mul_one]
    _ = fromBlocks !![0, 1; 1, 0] 0 0 1 := e.conjTranspose_mul_hyperbolicBasis hc hτ

end Congruence

end TauCeti
