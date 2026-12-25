/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.LinearAlgebra.Matrix.GraphDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# Precision matrices of finite-element approximations

Let $`C` be a mass matrix and $`K` a stiffness-type matrix; in the finite-element approximation of
the stochastic partial differential equation $`(\kappa^2 - \Delta)^{\alpha/2} x = \mathcal{W}` with
hat functions $`\psi_i`, $`C_{ij} = \langle\psi_i, \psi_j\rangle`,
$`G_{ij} = \langle\nabla\psi_i, \nabla\psi_j\rangle` and $`K = \kappa^2 C + G`. The precision
matrices of the approximating Gaussian Markov random fields are

$`Q_0 = C`, $`Q_1 = K`, $`Q_{\alpha+2} = K C^{-1} Q_{\alpha} C^{-1} K`,

defined here for any square matrices over a commutative ring, with Mathlib's junk inverse of a
singular $`C` (Lindgren, Rue and Lindström 2011, Result 2, (10), p. 431).

## Main definitions

* {forward}`TauCeti.femPrecision` of $`K`, $`C` and $`\alpha`: the precision matrix $`Q_{\alpha}`.

## Main results

* {forward}`TauCeti.femPrecision_two`: $`Q_2 = K C^{-1} K`.
* {forward}`TauCeti.femPrecision_posDef_of_posDef`: for positive definite $`K` and $`C`, every
  $`Q_{\alpha}` is positive definite.
* {forward}`TauCeti.femPrecision_posDef`: for positive definite $`C`, positive semidefinite $`G` and
  $`\kappa \ne 0`, every $`Q_{\alpha}` built from $`K = \kappa^2 C + G` is positive definite.
* {forward}`TauCeti.femPrecision_eq_zero_of_lt_edist`: for diagonal (lumped) $`C` and $`K` supported
  on the edges of a graph, $`Q_{\alpha}` vanishes between vertices at graph distance greater than
  $`\alpha` (Lindgren, Rue and Lindström 2011, Appendix C.5, p. 453).

## References

* F. Lindgren, H. Rue and J. Lindström, An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach, *J. R. Stat.
  Soc. Ser. B* 73 (2011), 423–498.

The definition and proofs follow
[MSSS/Lattice/SPDE.lean](https://github.com/bjbraams/lean-MSSS/blob/main/MSSS/Lattice/SPDE.lean) of
https://github.com/bjbraams/lean-MSSS ({forward (full := TauCeti.femPrecision)}`femPrecision`,
{forward (full := TauCeti.femPrecision_posDef)}`femPrecision_posDef`,
{forward (full := TauCeti.femPrecision_eq_zero_of_lt_edist)}`femPrecision_eq_zero_of_lt_edist`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The *finite-element precision matrices* $`Q_0 = C`, $`Q_1 = K`,
$`Q_{\alpha+2} = K C^{-1} Q_{\alpha} C^{-1} K`, so that $`Q_2 = K C^{-1} K`. -/
def femPrecision (K C : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => C
  | 1 => K
  | α + 2 => K * C⁻¹ * femPrecision K C α * C⁻¹ * K

@[simp]
theorem femPrecision_zero (K C : Matrix ι ι R) : femPrecision K C 0 = C :=
  (rfl)

@[simp]
theorem femPrecision_one (K C : Matrix ι ι R) : femPrecision K C 1 = K :=
  (rfl)

theorem femPrecision_add_two (K C : Matrix ι ι R) (α : ℕ) :
    femPrecision K C (α + 2) = K * C⁻¹ * femPrecision K C α * C⁻¹ * K :=
  (rfl)

/-- $`Q_2 = K C^{-1} K`; for singular {lean}`C` both sides are $`0`, by Mathlib's junk inverse. -/
theorem femPrecision_two (K C : Matrix ι ι R) : femPrecision K C 2 = K * C⁻¹ * K := by
  rw [femPrecision_add_two, femPrecision_zero]
  by_cases hC : IsUnit C.det
  · rw [nonsing_inv_mul_cancel_right (A := C) K hC]
  · simp [nonsing_inv_apply_not_isUnit C hC]

/-- *The precisions are positive definite* for positive definite {lean}`K` and {lean}`C`. -/
theorem femPrecision_posDef_of_posDef {𝕜 : Type*} [RCLike 𝕜] {K C : Matrix ι ι 𝕜} (hK : K.PosDef)
    (hC : C.PosDef) (α : ℕ) : (femPrecision K C α).PosDef := by
  have hinj : Function.Injective (C⁻¹ * K).mulVec :=
    mulVec_injective_of_isUnit (hC.inv.isUnit.mul hK.isUnit)
  induction α using Nat.twoStepInduction with
  | zero => simpa using hC
  | one => simpa using hK
  | more a ih _ =>
    simpa only [femPrecision_add_two, conjTranspose_mul, hK.isHermitian.eq,
      hC.inv.isHermitian.eq, Matrix.mul_assoc] using ih.conjTranspose_mul_mul_same hinj

/-- *The finite-element precisions are positive definite*: for positive definite {lean}`C`, positive
semidefinite {lean}`G` and $`\kappa \ne 0`, every $`Q_{\alpha}` built from $`K = \kappa^2 C + G` is
positive definite. -/
theorem femPrecision_posDef {C G : Matrix ι ι ℝ} (hC : C.PosDef) (hG : G.PosSemidef) {κ : ℝ}
    (hκ : κ ≠ 0) (α : ℕ) : (femPrecision (κ ^ 2 • C + G) C α).PosDef :=
  femPrecision_posDef_of_posDef ((hC.smul (sq_pos_of_ne_zero hκ)).add_posSemidef hG) hC α

/-- *Sparsity of the lumped approximation*: if {lean}`C.IsDiag` and {lean}`K` vanishes between
distinct non-adjacent vertices of a graph, then $`Q_{\alpha}` vanishes between vertices at graph
distance greater than {lean}`α`. No invertibility of {lean}`C` is needed: the inverse of a diagonal
matrix is diagonal, Mathlib's junk inverse included. -/
theorem femPrecision_eq_zero_of_lt_edist (Gr : SimpleGraph ι) {K C : Matrix ι ι R}
    (hC : C.IsDiag)
    (hK : ∀ i j, i ≠ j → ¬ Gr.Adj i j → K i j = 0) (α : ℕ) {i j : ι}
    (hij : (α : ℕ∞) < Gr.edist i j) : femPrecision K C α i j = 0 := by
  have hCdiag : C = diagonal (diag C) := hC.diagonal_diag.symm
  have hzero (u v : ι) (huv : (0 : ℕ∞) < Gr.edist u v) : u ≠ v := by
    rintro rfl
    simp at huv
  have hInv (u v : ι) (huv : (0 : ℕ∞) < Gr.edist u v) : C⁻¹ u v = 0 := by
    rw [hCdiag, inv_diagonal, diagonal_apply_ne _ (hzero u v huv)]
  have hOne (u v : ι) (huv : (1 : ℕ∞) < Gr.edist u v) : K u v = 0 := by
    have hn := mt Gr.edist_le_one_iff_adj_or_eq.mpr (not_le_of_gt huv)
    exact hK u v (fun h ↦ hn (Or.inr h)) (fun h ↦ hn (Or.inl h))
  induction α using Nat.twoStepInduction generalizing i j with
  | zero => exact hC (hzero i j hij)
  | one => exact hOne i j hij
  | more n ih _ =>
    -- The five summands are the support radii of K, C⁻¹, Q_n, C⁻¹, K, respectively.
    have hn : ((n + 2 : ℕ) : ℕ∞) = 1 + 0 + n + 0 + 1 := by
      push_cast
      ring
    rw [femPrecision_add_two]
    refine mul_apply_eq_zero_of_lt_edist Gr (fun u v ↦ ?_) hOne (hn ▸ hij)
    refine mul_apply_eq_zero_of_lt_edist Gr (fun u v ↦ ?_) hInv
    refine mul_apply_eq_zero_of_lt_edist Gr (fun u v ↦ ?_) (fun u v h ↦ ih h)
    exact mul_apply_eq_zero_of_lt_edist Gr hOne hInv

end TauCeti
