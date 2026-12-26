/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Vector
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Coefficient
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Gram operator norm bound for equivariant branching matrices

For branching from $`\operatorname{GL}_{N+1}` to $`\operatorname{GL}_N \times \operatorname{GL}_1`,
an equivariant complex matrix
{forward_lean (ns := TauCeti.DualWeylModule)}`(T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ)`
intertwining $`\operatorname{schurMatrix}(\nu, \operatorname{blockSucc}(u))` with
$`(\det u)^d \cdot \operatorname{schurMatrix}(\mu_0, u)` on $`U(N)` (for any $`d : \mathbb{Z}`) has
a Hermitian Gram-adjoint $`C` satisfying $`G_\nu \cdot C = T^{\mathsf{H}} \cdot G_{\mu_0}` and
$`T \cdot C = m \cdot 1` (by Schur's lemma). Consequently,
{name}`Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one` bounds the operator
norm squared of $`T` by $`\max(0, \operatorname{Re}(m))`, which equals
$`\lVert C v \rVert^2_{G_\nu}` for any $`G_{\mu_0}`-unit vector $`v`. Applied to a complex matrix
$`T` whose action on the highest-weight covector gives
$`c \cdot \operatorname{branchVector}(\mathbb{C}, h_\gamma, h_\kappa)`, conjugating the polynomial
identity and applying norm submultiplicativity for the multiplication matrix yields
$`\lVert T \xi \rVert^2_{G_{\mu_0}} \le \lVert c \rVert^2 \cdot \lVert \xi \rVert^2_{G_\nu}`.

## Main results

* {forward}`TauCeti.DualWeylModule.exists_gramMatrix_mul_eq_conjTranspose_mul_and_mul_eq_smul_one`:
  existence of the Hermitian Gram-adjoint $`C` and scalar $`m` with
  $`G_\nu \cdot C = T^{\mathsf{H}} \cdot G_{\mu_0}` and $`T \cdot C = m \cdot 1`.
* {forward}`TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector`: for
  a $`U(N)`-equivariant complex matrix $`T` whose top row on $`G_{\mu_0} \operatorname{ev}_1`
  expands to $`c \cdot \operatorname{branchVector}(\mathbb{C}, h_\gamma, h_\kappa)`,
  $`\operatorname{Re}\big((T \xi)^{\ast} \cdot G_{\mu_0} (T \xi)\big) \le \lVert c \rVert^2 \cdot \operatorname{Re}\big(\xi^{\ast} \cdot G_\nu \xi\big)`.

## References

* R. Goodman and N. R. Wallach, _Symmetry, representations, and invariants_, Grad. Texts in Math.
  *255*, Springer (2009), ch. 5 and Theorem 8.1.1.

## Provenance

Adapted from the source's adjoint-existence lemma (New.GL.exists\_adjoint\_mul\_eq\_smul\_one) and
the source's equivariant Weyl norm-bound lemma (New.GL.weylNormSq\_mulVec\_le\_of\_equivariant) in
[src/Lib/GLn/Branching/NormBound.lean][NormBound] of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC) at revision [72fead1][grhlean-72fead1], formulated in the
single-place semistandard-tableau model TauCeti.DualWeylModule, requiring equivariance only on
$`\operatorname{unitaryGroup}(\operatorname{Fin}(N), \mathbb{C})`, and generalized to arbitrary
complex intertwiners and signed determinant twists $`d : \mathbb{Z}`.

[NormBound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/Branching/NormBound.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {N n : ℕ}

/-- *Hermitian Gram-adjoint and Schur scalar for a $`U(N)`-equivariant branching matrix.* If
{lean}`T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` satisfies
$`T \cdot \operatorname{schurMatrix}(\nu, \operatorname{blockSucc}(u)) = (\det u)^d \cdot (\operatorname{schurMatrix}(\mu_0, u) \cdot T)`
for all $`u \in U(N)` and some $`d : \mathbb{Z}`, then there exist $`C` and $`m : \mathbb{C}` with
$`G_\nu \cdot C = T^{\mathsf{H}} \cdot G_{\mu_0}` and $`T \cdot C = m \cdot 1`. -/
theorem exists_gramMatrix_mul_eq_conjTranspose_mul_and_mul_eq_smul_one {μ₀ ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ₀)] {d : ℤ}
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    (hT : ∀ u : unitaryGroup (Fin N) ℂ,
      T * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        (u : Matrix (Fin N) (Fin N) ℂ).det ^ d •
          (schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * T)) :
    ∃ (C : Matrix (BoundedSSYT (N + 1) ν) (BoundedSSYT N μ₀) ℂ) (m : ℂ),
      gramMatrix ℂ (N + 1) ν * C = Tᴴ * gramMatrix ℂ N μ₀ ∧ T * C = m • 1 := by
  classical
  have hG_det : IsUnit (gramMatrix ℂ (N + 1) ν).det :=
    isUnit_iff_ne_zero.mpr (det_gramMatrix_ne_zero (R := ℂ) (N + 1) ν)
  have hG_inj : Function.Injective (gramMatrix ℂ (N + 1) ν).mulVec :=
    Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (det_gramMatrix_mem_nonZeroDivisors (N + 1) ν)
  let C := (gramMatrix ℂ (N + 1) ν)⁻¹ * (Tᴴ * gramMatrix ℂ N μ₀)
  have hGC : gramMatrix ℂ (N + 1) ν * C = Tᴴ * gramMatrix ℂ N μ₀ :=
    mul_nonsing_inv_cancel_left _ _ hG_det
  have hcomm (u : unitaryGroup (Fin N) ℂ) :
      T * C * schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) =
        schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * (T * C) := by
    let U : Matrix (Fin N) (Fin N) ℂ := u
    have hTuI : T * schurMatrix ν (blockSucc U)ᴴ =
        Uᴴ.det ^ d • (schurMatrix μ₀ Uᴴ * T) := by
      simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_blockSucc] using hT u⁻¹
    have hadj : schurMatrix ν (blockSucc U) * C = U.det ^ d • (C * schurMatrix μ₀ U) := by
      simpa [det_conjTranspose, ← starRingEnd_apply, map_zpow₀] using
        schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul hG_inj hGC hTuI
    have hdet_ne : U.det ^ d ≠ 0 :=
      zpow_ne_zero d (isUnit_iff_ne_zero.mp (Matrix.UnitaryGroup.det_isUnit u))
    exact smul_right_injective _ hdet_ne <| calc
      U.det ^ d • (T * C * schurMatrix μ₀ U)
        = T * (U.det ^ d • (C * schurMatrix μ₀ U)) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = T * schurMatrix ν (blockSucc U) * C := by rw [← hadj, Matrix.mul_assoc]
      _ = U.det ^ d • (schurMatrix μ₀ U * (T * C)) := by
          rw [hT u, Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨m, hm⟩ := exists_eq_smul_one_of_commute_schurMatrix hcomm
  exact ⟨C, m, hGC, hm⟩

/-- *Gram norm bound for a complex equivariant branching matrix.* Let $`\nu = \gamma + \kappa` (as
sums of row lengths) with {lean}`γ.colLen 0 ≤ N + 1`, {lean}`κ.colLen 0 ≤ N`,
{lean}`μ₀.colLen 0 ≤ N`, and {lean}`ν.colLen 0 ≤ n`. If a complex matrix
{lean}`T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` is $`U(N)`-equivariant with
determinant exponent $`d : \mathbb{Z}` and sends $`G_{\mu_0} \operatorname{ev}_1` on the left to the
coordinates of $`c \cdot \operatorname{branchVector}(\mathbb{C}, h_\gamma, h_\kappa)`, then
$`\lVert T \xi \rVert^2_{G_{\mu_0}} \le \lVert c \rVert^2 \cdot \lVert \xi \rVert^2_{G_\nu}` for
every complex vector {lean}`ξ`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector {γ κ ν μ₀ : YoungDiagram}
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i) (hγ : γ.colLen 0 ≤ N + 1)
    (hκ : κ.colLen 0 ≤ N) (hμ₀ : μ₀.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {d : ℤ} {c : ℂ}
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    (hT_top : ∑ U, ((gramMatrix ℂ N μ₀ *ᵥ evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)) ᵥ*
        T) U • bideterminant ℂ ν hνn (ssytFilling U) =
      c • branchVector ℂ hγ hκ
        ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn)
        ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn))
    (hT_eq : ∀ u : unitaryGroup (Fin N) ℂ,
      T * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        (u : Matrix (Fin N) (Fin N) ℂ).det ^ d •
          (schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * T))
    (ξ : BoundedSSYT (N + 1) ν → ℂ) :
    (star (T *ᵥ ξ) ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ (T *ᵥ ξ)).re ≤
      ‖c‖ ^ 2 * (star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ).re := by
  classical
  obtain ⟨C, m, hGC, hTC⟩ := exists_gramMatrix_mul_eq_conjTranspose_mul_and_mul_eq_smul_one hT_eq
  have h_one {M : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ M) :
      star (evalVector μ hμ (1 : Matrix (Fin M) (Fin M) ℂ)) ⬝ᵥ
        gramMatrix ℂ M μ *ᵥ evalVector μ hμ 1 = 1 := by
    simpa only [Matrix.permMatrix_one] using
      star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) hμ 1
  let v : BoundedSSYT N μ₀ → ℂ := evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)
  let σ : Equiv.Perm (Fin (N + 1)) := finRotate (N + 1)
  have hγn := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn
  have hκn := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn
  have hCv_conj : gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v) = star ((gramMatrix ℂ N μ₀ *ᵥ v) ᵥ* T) := by
    have hGv : star (gramMatrix ℂ N μ₀ *ᵥ v) = gramMatrix ℂ N μ₀ *ᵥ v := by
      ext U; simp [v, evalVector_one_eq_single_highestWeight, col_gramMatrix_highestWeight,
        Pi.single_apply]
    rw [mulVec_mulVec, hGC, ← mulVec_mulVec]; conv_lhs => rw [← hGv]; rw [← star_vecMul]
  have hmap : ∑ U, star (((gramMatrix ℂ N μ₀ *ᵥ v) ᵥ* T) U) •
        bideterminant ℂ ν hνn (ssytFilling U) = star c • branchVector ℂ hγ hκ hγn hκn := by
    simpa only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      map_bideterminant, map_branchVector, starRingEnd_apply] using
      congrArg (MvPolynomial.map (starRingEnd ℂ)) hT_top
  have hpoly : gramPoly ℂ (N + 1) ν hνn (C *ᵥ v) =
      gramPoly ℂ (N + 1) γ hγn (star c • evalVector γ hγ (σ.permMatrix ℂ)) *
        gramPoly ℂ (N + 1) κ hκn (evalVector κ (hκ.trans (Nat.le_succ N)) 1) := calc
    gramPoly ℂ (N + 1) ν hνn (C *ᵥ v)
      = ∑ U, star (((gramMatrix ℂ N μ₀ *ᵥ v) ᵥ* T) U) • bideterminant ℂ ν hνn (ssytFilling U) := by
        rw [gramPoly_apply, hCv_conj]; simp only [Pi.star_apply]
    _ = star c • branchVector ℂ hγ hκ hγn hκn := hmap
    _ = _ := by rw [branchVector_eq_gramPoly_mul_gramPoly, map_smul, smul_mul_assoc]
  have hCv_le : (star (C *ᵥ v) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v)).re ≤ ‖c‖ ^ 2 := by
    refine (re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq hγκ hνn
      (star c • evalVector γ hγ (σ.permMatrix ℂ)) (evalVector κ (hκ.trans (Nat.le_succ N)) 1)
      (C *ᵥ v) (by simpa only [gramPoly_apply] using hpoly)).trans_eq ?_
    have h1 := star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) (hμ := hγ) σ
    have h2 := h_one (hκ.trans (Nat.le_succ N))
    rw [mulVec_smul, Matrix.star_smul_dotProduct_smul, h1, h2]
    simp only [mul_one, Complex.one_re, Complex.star_def, Complex.conj_conj, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hm_eq : star (C *ᵥ v) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v) = m := by
    simpa only [v, posSemidef_gramMatrix.isHermitian.eq, h_one hμ₀, mul_one] using
      IsHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one
        posSemidef_gramMatrix.isHermitian hGC hTC v
  exact posSemidef_gramMatrix.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one
    hGC hTC (max_le (sq_nonneg _) (hm_eq ▸ hCv_le)) ξ

end TauCeti.DualWeylModule
