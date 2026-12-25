/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Tight-frame matrices in real coordinates

Let $`E` be a CM field with CM type $`\Phi` and Weil data $`W`. Given a family $`w : I \to E` and a
complex scale $`b`, this file defines the Kronecker-product matrix
{forward}`TauCeti.WeilData.frameMatrix` on the real coordinates $`\mathbb{C}^{\Phi \times n}` whose
$`(j, k)`-row is the linear functional
$`z \mapsto b \sum_{\tau} \operatorname{realScale}_W(\tau) \, \overline{\Phi_\tau(w(j))} \, z(\tau, k)`.

On the real image $`\operatorname{realImage}_W(\gamma)` of a rational vector $`\gamma : n \to E`,
the real scales cancel and each row evaluates to the Hermitian trace pairing
$`b \sum_{\tau} \Phi_\tau(\gamma(k)) \, \overline{\Phi_\tau(w(j))}`
({forward}`TauCeti.WeilData.frameMatrix_mulVec_realImage`). When $`w` is a tight frame of real frame
bound $`M` with multiplicities $`m : I \to \mathbb{N}` for $`\Phi` and $`A > 0` satisfies
$`A = \|b\|^2 M / (2\,\tau(W_j))` at every infinite place $`\tau`, the matrix $`A_w` satisfies the
isometry identity
$`\frac{\pi}{A} \left(A_w^{\mathsf{H}} \operatorname{diagonal}(m) \, A_w\right) = 1`
({forward}`TauCeti.WeilData.smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one`).

## Provenance

Adapted from the source's definition of the resolution linear form, its evaluation lemma on the real
image, and its lemma summing the pull form against the resolution linear form in
[grh/src/New/Derivatives/Vacuum/TightFrames.lean][TightFrames] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache
2.0, Copyright 2026 Anthropic, PBC), generalized from the source's fixed parameter structure to
arbitrary {name}`TauCeti.WeilData` and real frame bounds $`M : \mathbb{R}`.

## References

* J. H. Conway, N. J. A. Sloane, _Low-dimensional lattices V_, Proc. Roy. Soc. London Ser. A 426
  (1989), 211–232.
* T. Finis, *Divisibility of anticyclotomic L-functions and theta functions with complex
  multiplication*, Ann. of Math. 163 (2006), 767–807.

[TightFrames]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/TightFrames.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open Complex Matrix NumberField
open scoped Real ComplexConjugate Kronecker

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
variable (n : Type*) [DecidableEq n] {I : Type*}

/-- The matrix of linear forms in real coordinates $`\mathbb{C}^{\Phi \times n}` attached to a frame
$`w : I \to E` at complex scale {lean}`b`, formed as the Kronecker product of the single-coordinate
frame matrix
{lean}`fun (j : I) (τ : InfinitePlace E) ↦ b * W.realScale τ * conj (Φ.embedding τ (w j))` with the
identity matrix on {lean}`n`. -/
def frameMatrix (b : ℂ) (w : I → E) : Matrix (I × n) (InfinitePlace E × n) ℂ :=
  (Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))) ⊗ₖ (1 : Matrix n n ℂ)

/-- Kronecker-product definition of {name}`TauCeti.WeilData.frameMatrix`. -/
theorem frameMatrix_def (b : ℂ) (w : I → E) :
    W.frameMatrix n b w =
      (Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))) ⊗ₖ
        (1 : Matrix n n ℂ) := (rfl)

variable {n}

/-- Entrywise formula for {name}`TauCeti.WeilData.frameMatrix`. -/
@[simp]
theorem frameMatrix_apply (b : ℂ) (w : I → E) (i : I × n) (p : InfinitePlace E × n) :
    W.frameMatrix n b w i p =
      if i.2 = p.2 then b * (W.realScale p.1 : ℂ) * conj (Φ.embedding p.1 (w i.1)) else 0 := by
  simp [frameMatrix_def, Matrix.one_apply]

/-- Action of {name}`TauCeti.WeilData.frameMatrix` on a vector $`z \in \mathbb{C}^{\Phi \times n}`.
-/
theorem frameMatrix_mulVec_apply [Fintype n] (b : ℂ) (w : I → E)
    (z : InfinitePlace E × n → ℂ) (j : I) (k : n) :
    (W.frameMatrix n b w *ᵥ z) (j, k) =
      b * ∑ τ : InfinitePlace E,
        (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j)) * z (τ, k) := by
  simp only [mulVec, dotProduct, frameMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]

/-- On the real image {lean}`W.realImage γ` of a rational vector $`\gamma : n \to E`, the real
scales cancel and row $`(j, k)` evaluates to
$`b \sum_{\tau} \Phi_\tau(\gamma(k)) \, \overline{\Phi_\tau(w(j))}`. -/
theorem frameMatrix_mulVec_realImage [Fintype n] (b : ℂ) (w : I → E) (γ : n → E) (j : I) (k : n) :
    (W.frameMatrix n b w *ᵥ W.realImage γ) (j, k) =
      b * ∑ τ : InfinitePlace E, Φ.embedding τ (γ k) * conj (Φ.embedding τ (w j)) := by
  rw [frameMatrix_mulVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [W.realImage_apply]
  have hκ : (W.realScale τ : ℂ) ≠ 0 := W.ofReal_realScale_ne_zero τ
  field_simp [hκ]

/-- *Tight-frame isometry in real coordinates.* If $`w : I \to E` is a tight frame of real frame
bound {lean}`M` with multiplicities {lean}`m` for the CM type {lean}`Φ` and $`A > 0` satisfies
$`A = \|b\|^2 M / (2\,\tau(W_j))` at every infinite place $`\tau`, then
$`\frac{\pi}{A} \left(A_w^{\mathsf{H}} \operatorname{diagonal}(m) \, A_w\right) = 1`. -/
theorem smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I] [DecidableEq I]
    {b : ℂ} {w : I → E} {m : I → ℕ} {M A : ℝ} (hA : 0 < A)
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E, A = ‖b‖ ^ 2 * M / (2 * τ W.j)) :
    ((π / A : ℝ) : ℂ) •
        ((W.frameMatrix n b w)ᴴ * Matrix.diagonal (fun i : I × n ↦ (m i.1 : ℂ)) *
          W.frameMatrix n b w) = 1 := by
  let B : Matrix I (InfinitePlace E) ℂ :=
    Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))
  have hdiag : Matrix.diagonal (fun i : I × n ↦ (m i.1 : ℂ)) =
      Matrix.diagonal (fun j : I ↦ (m j : ℂ)) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1; ext ⟨j, k⟩; simp
  have hB : ((π / A : ℝ) : ℂ) • (Bᴴ * Matrix.diagonal (fun j : I ↦ (m j : ℂ)) * B) = 1 := by
    ext τ₁ τ₂
    simp only [Matrix.smul_apply, Matrix.conjTranspose_mul_diagonal_mul_apply, Matrix.one_apply,
      smul_eq_mul, B, Matrix.of_apply]
    have hsum :
        ∑ j : I, star (b * (W.realScale τ₁ : ℂ) * conj (Φ.embedding τ₁ (w j))) * (m j : ℂ) *
            (b * (W.realScale τ₂ : ℂ) * conj (Φ.embedding τ₂ (w j))) =
          ((‖b‖ ^ 2 : ℝ) : ℂ) * (W.realScale τ₁ : ℂ) * (W.realScale τ₂ : ℂ) *
            ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.star_def, map_mul, conj_ofReal, conj_conj]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [hsum, hw]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      simp only [↓reduceIte]
      have hscale : (W.realScale τ₁ : ℂ) * (W.realScale τ₁ : ℂ) =
          ((2 * π * τ₁ W.j : ℝ) : ℂ)⁻¹ := by
        rw [← sq, ← Complex.ofReal_pow, W.realScale_sq, Complex.ofReal_inv]
      have hpos : (0 : ℝ) < τ₁ W.j := W.apply_j_pos τ₁
      rw [mul_assoc ((‖b‖ ^ 2 : ℝ) : ℂ) (W.realScale τ₁ : ℂ), hscale, harea τ₁]
      have hden : (‖b‖ ^ 2 * M : ℝ) ≠ 0 := by
        intro h0; have := harea τ₁; rw [h0, zero_div] at this; linarith
      have hdenC : ((‖b‖ : ℂ) ^ 2 * (M : ℂ)) ≠ 0 := by exact_mod_cast hden
      have hb : (‖b‖ : ℂ) ≠ 0 := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul hdenC)
      have hM : (M : ℂ) ≠ 0 := right_ne_zero_of_mul hdenC
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hj : (τ₁ W.j : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hb, hM, hπ, hj]
    · simp [hτ]
  rw [frameMatrix_def, hdiag, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
    ← Matrix.smul_kronecker, hB, Matrix.one_kronecker_one]

end TauCeti.WeilData
