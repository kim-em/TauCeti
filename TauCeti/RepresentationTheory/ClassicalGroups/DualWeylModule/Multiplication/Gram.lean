/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gram isometry and norm submultiplicativity for the multiplication matrix

When $`\nu` is the row-wise sum of Young diagrams $`\mu` and $`\mu'`
($`\forall i,\ \nu_i = \mu_i + \mu'_i` (row lengths)), write
$`P_{\kappa}(w) := \sum_{U} (\operatorname{gramMatrix}(\mathbb{C}, N, \kappa)\, w)_U \cdot \operatorname{bideterminant}(\mathbb{C}, \kappa, h_{\kappa}, \operatorname{ssytFilling}(U))`
for the bideterminant combination with coefficients $`G_{\kappa} w`, and
$`\|w\|^2_G := \operatorname{Re}(w^* \cdot \operatorname{gramMatrix}(\mathbb{C}, N, \kappa)\, w)`
for the squared Gram norm. This file proves:

* {forward}`TauCeti.DualWeylModule.transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix`:
  over every commutative ring $`R`, the multiplication matrix
  $`C = \operatorname{mulMatrix}(R, N, h)` is an isometry for the Gram matrices:
  $`C^{\top} ((G_{\mu} \otimes_K G_{\mu'}) C) = G_{\nu}`.
* {forward}`TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_vecMul_eq` and
  {forward}`TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq`:
  over $`\mathbb{C}`, if vectors $`\xi, \eta, \zeta` satisfy
  $`(G_{\mu} \xi \otimes G_{\mu'} \eta) \cdot C = G_{\nu} \zeta` (equivalently
  $`P_{\nu}(\zeta) = P_{\mu}(\xi) \cdot P_{\mu'}(\eta)`), then
  $`\|\zeta\|^2_G \le \|\xi\|^2_G \cdot \|\eta\|^2_G`.
* {forward}`TauCeti.DualWeylModule.gramPoly_eq_mul_of_mulMatrix_mulVec_eq`: over every commutative
  ring, if $`C \zeta` is the pure tensor of $`\xi` and $`\eta`, then the Gram polynomial of $`\zeta`
  is the product of those of $`\xi` and $`\eta`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file [src/Lib/GLn/SchurModule/GramMatrix.lean][GramMatrix] (the source's Gram isometry lemma
for the comultiplication matrix and the source's lemma bounding the Weyl norm of a product
polynomial), formulated in the single-group semistandard-tableau model the TauCeti dual Weyl module
namespace and extended to arbitrary commutative rings for the Gram isometry.
{forward}`TauCeti.DualWeylModule.gramPoly_eq_mul_of_mulMatrix_mulVec_eq` is ported from the source's
lemma that the polynomial is multiplicative when the comultiplication matrix maps a vector to a pure
tensor in [src/Lib/GLn/Branching/NormBound.lean][NormBound] of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0) at commit [bc0e48a9c6][riemannhypothesis-bc0e48a], here without the hypothesis that the
ring is an infinite domain.

[GramMatrix]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/GLn/SchurModule/GramMatrix.lean
[NormBound]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/GLn/Branching/NormBound.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open MvPolynomial Matrix Finset
open scoped Kronecker ComplexOrder

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ μ' ν : YoungDiagram}

/-- *The multiplication matrix is a Gram isometry.* Over every commutative ring {lean}`R`,
$`C^{\top} ((G_{\mu} \otimes_K G_{\mu'}) C) = G_{\nu}` for $`C = \operatorname{mulMatrix}(R, N, h)`.
-/
theorem transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) :
    (mulMatrix R N h)ᵀ * ((gramMatrix R N μ ⊗ₖ gramMatrix R N μ') * mulMatrix R N h) =
      gramMatrix R N ν := by
  have hInt : (mulMatrix ℤ N h)ᵀ * ((gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ') * mulMatrix ℤ N h) =
      gramMatrix ℤ N ν := by
    refine ((gramMatrix_eq_iff (R := ℤ) (N := N) (μ := ν) le_rfl).mpr fun x y ↦ ?_).symm
    have hμ := YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0
    have hμ' := YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0
    rw [weylKernel_eq_mul_of_rowLen_eq_add h le_rfl x y,
      weylKernel_eq_dotProduct_gramMatrix_mulVec hμ x y,
      weylKernel_eq_dotProduct_gramMatrix_mulVec hμ' x y]
    simp only [← mulVec_mulVec, dotProduct_mulVec (evalVector ν le_rfl x), vecMul_transpose,
      mulMatrix_mulVec_evalVector h le_rfl, Matrix.kronecker_mulVec_mul, Matrix.mul_dotProduct_mul]
  have hmap := congrArg (Matrix.map · (Int.castRingHom R)) hInt
  simpa only [Matrix.map_mul, transpose_map, Matrix.map_kronecker, mulMatrix_map,
    gramMatrix_map] using hmap

/-- *Submultiplicativity of the Weyl Gram norm (coordinate form).* Over $`\mathbb{C}`, if the
coordinate vectors $`\xi, \eta, \zeta` satisfy
$`(G_{\mu} \xi \otimes G_{\mu'} \eta) \cdot C = G_{\nu} \zeta`, then
$`\operatorname{Re}(\zeta^* G_{\nu} \zeta) \le \operatorname{Re}(\xi^* G_{\mu} \xi) \cdot \operatorname{Re}(\eta^* G_{\mu'} \eta)`.
-/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_vecMul_eq
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (ξ : BoundedSSYT N μ → ℂ) (η : BoundedSSYT N μ' → ℂ) (ζ : BoundedSSYT N ν → ℂ)
    (hcoord : (fun p : BoundedSSYT N μ × BoundedSSYT N μ' ↦
        (gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd) ᵥ* mulMatrix ℂ N h =
      gramMatrix ℂ N ν *ᵥ ζ) :
    (star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ).re ≤
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
  let C := mulMatrix ℂ N h
  let E := tensorEmbedding ℂ N μ ⊗ₖ tensorEmbedding ℂ N μ'
  let v : BoundedSSYT N μ × BoundedSSYT N μ' → ℂ := fun p ↦ ξ p.fst * η p.snd
  have hBE : gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ' = Eᴴ * E := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_tensorEmbedding,
      conjTranspose_tensorEmbedding, ← gramMatrix_def, ← gramMatrix_def]
  have hE (x y : BoundedSSYT N μ × BoundedSSYT N μ' → ℂ) :
      star (E *ᵥ x) ⬝ᵥ (E *ᵥ y) = star x ⬝ᵥ (gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ') *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE]
  have hBv : (gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ') *ᵥ v =
      fun p ↦ (gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd :=
    Matrix.kronecker_mulVec_mul (gramMatrix ℂ N μ) (gramMatrix ℂ N μ') ξ η
  let u := E *ᵥ (C *ᵥ ζ)
  let v' := E *ᵥ v
  have huu : star u ⬝ᵥ u = star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, star_mulVec, ← dotProduct_mulVec, conjTranspose_mulMatrix, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc Cᵀ,
      transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix h]
  have huv : star u ⬝ᵥ v' = star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, hBv, star_mulVec, ← dotProduct_mulVec, conjTranspose_mulMatrix, ← vecMul_transpose,
      transpose_transpose, hcoord]
  have hvv : (star v' ⬝ᵥ v').re =
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
    have hstar : star v = fun p ↦ star ξ p.fst * star η p.snd := funext fun _ ↦ star_mul' _ _
    have h1 : star v' ⬝ᵥ v' =
        (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ) * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η) := by
      rw [hE, hBv, hstar, Matrix.mul_dotProduct_mul]
    rw [h1, star_dotProduct_gramMatrix_mulVec_eq_sum_normSq ξ,
      star_dotProduct_gramMatrix_mulVec_eq_sum_normSq η]
    simp [Complex.mul_re]
  have hnonneg : 0 ≤ (star (v' - u) ⬝ᵥ (v' - u)).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v' - u))).left
  have hvu : (star v' ⬝ᵥ u).re = (star u ⬝ᵥ v').re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_dotProduct, star_star, dotProduct_comm]
  rw [← hvv, ← huu]
  exact sub_nonneg.mp <| hnonneg.trans_eq <| by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hvu, huv, huu]; ring

/-- *Submultiplicativity of the Weyl Gram norm (polynomial form).* Over $`\mathbb{C}`, if the
bideterminant combination with coefficients $`G_{\nu} \zeta` equals the product of the combinations
with coefficients $`G_{\mu} \xi` (shape {lean}`μ`) and $`G_{\mu'} \eta` (shape {lean}`μ'`), then
$`\operatorname{Re}(\zeta^* G_{\nu} \zeta) \le \operatorname{Re}(\xi^* G_{\mu} \xi) \cdot \operatorname{Re}(\eta^* G_{\mu'} \eta)`.
-/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) (hν : ν.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → ℂ) (η : BoundedSSYT N μ' → ℂ) (ζ : BoundedSSYT N ν → ℂ)
    (hpoly : ∑ U, (gramMatrix ℂ N ν *ᵥ ζ) U • bideterminant ℂ ν hν (ssytFilling U) =
      (∑ p, (gramMatrix ℂ N μ *ᵥ ξ) p •
          bideterminant ℂ μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν)
            (ssytFilling p)) *
        (∑ q, (gramMatrix ℂ N μ' *ᵥ η) q •
          bideterminant ℂ μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν)
            (ssytFilling q))) :
    (star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ).re ≤
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
  refine re_star_dotProduct_gramMatrix_mulVec_le_mul_of_vecMul_eq h ξ η ζ ?_
  have hsum := (sum_vecMul_mulMatrix_smul_bideterminant h hν
    (gramMatrix ℂ N μ *ᵥ ξ) (gramMatrix ℂ N μ' *ᵥ η)).trans hpoly.symm
  exact funext fun U ↦ (linearIndependent_bideterminant_ssytFilling ℂ N ν hν).eq_coords_of_eq hsum U

/-- If the multiplication matrix sends {lean}`ζ` to the pure tensor of {lean}`ξ` and {lean}`η`, the
Gram polynomial of {lean}`ζ` is the product of those of {lean}`ξ` and {lean}`η`. -/
theorem gramPoly_eq_mul_of_mulMatrix_mulVec_eq (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (hν : ν.colLen 0 ≤ n) {ζ : BoundedSSYT N ν → R} {ξ : BoundedSSYT N μ → R}
    {η : BoundedSSYT N μ' → R} (hζ : mulMatrix R N h *ᵥ ζ = fun p ↦ ξ p.1 * η p.2) :
    gramPoly R N ν hν ζ =
      gramPoly R N μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) ξ *
        gramPoly R N μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) η := by
  have hG : gramMatrix R N ν *ᵥ ζ =
      (fun p ↦ (gramMatrix R N μ *ᵥ ξ) p.1 * (gramMatrix R N μ' *ᵥ η) p.2) ᵥ* mulMatrix R N h := by
    rw [← transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix h,
      ← mulVec_mulVec, ← mulVec_mulVec, hζ, kronecker_mulVec_mul, mulVec_transpose]
  rw [gramPoly_apply, gramPoly_apply, gramPoly_apply, hG, sum_vecMul_mulMatrix_smul_bideterminant]

end TauCeti.DualWeylModule
