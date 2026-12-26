/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gram polynomial map from the Weyl module to the dual Weyl module

Let $`R` be a commutative ring, $`\mu` a Young diagram, and
{forward_lean (ns := TauCeti.DualWeylModule)}`n ≥ (μ : YoungDiagram).colLen 0`. The Gram matrix
$`G = \operatorname{gramMatrix}(R, N, \mu)` defines an $`R`-linear map
$`\operatorname{gramPoly}(R, N, \mu, h_\mu)` sending each vector $`\xi` of the Weyl module
{forward_lean (ns := TauCeti.DualWeylModule)}`BoundedSSYT N μ → R` to the semi-invariant polynomial
$`P(\xi) = \sum_T (G \xi)_T \, b_T \in \operatorname{dualWeylModule}(R, N, (s \in \operatorname{Fin}(n)) \mapsto \operatorname{rowLen}(\mu, s))`.

This map realizes the Weyl lattice inside the dual Weyl lattice:

* {forward}`TauCeti.DualWeylModule.gramPoly_eq_sum_tensorEmbedding_mulVec`: expansion of $`P(\xi)`
  over all column-strict fillings via
  {forward_lean (ns := TauCeti.DualWeylModule)}`tensorEmbedding`.
* {forward}`TauCeti.DualWeylModule.gramPoly_mem_dualWeylModule`: $`P(\xi)` lies in
  $`\operatorname{dualWeylModule}(R, N, (s \in \operatorname{Fin}(n)) \mapsto \operatorname{rowLen}(\mu, s))`.
* {forward}`TauCeti.DualWeylModule.map_gramPoly`:
  {forward (full := TauCeti.DualWeylModule.gramPoly)}`gramPoly` commutes with base change along any
  ring homomorphism.
* {forward}`TauCeti.DualWeylModule.eval_gramPoly_evalVector`: $`P(ev_y)` evaluates at $`x` to the
  Weyl kernel $`\operatorname{weylKernel}(\mu, h_\mu, x, y)`.
* {forward}`TauCeti.DualWeylModule.gramPoly_schurMatrix_mulVec` and
  {forward}`TauCeti.DualWeylModule.gramPoly_submatrix_schurMatrix_mulVec`: $`P` intertwines the
  Schur action $`S(z)` with left multiplication by $`z^T` on the polynomial variables (including
  with full columns split off).
* {forward}`TauCeti.DualWeylModule.gramPoly_injective` and
  {forward}`TauCeti.DualWeylModule.range_gramPoly`: $`P` is injective over every torsion-free
  commutative ring ({name}`IsAddTorsionFree` $`R`) and maps onto
  $`\operatorname{dualWeylModule}(R, N, (s \in \operatorname{Fin}(n)) \mapsto \operatorname{rowLen}(\mu, s))`
  over every field of characteristic zero.
* {forward}`TauCeti.DualWeylModule.gramPoly_single_highestWeight`: $`P` sends the highest-weight
  basis vector to the highest-weight bideterminant.

## Provenance

Adapted and generalized from the source's polynomial map, its Weyl-kernel evaluation lemma, its
Schur-equivariance lemma, its injectivity lemma, and its range lemma in
[src/Lib/GLn/SchurModule/Basic.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/Basic.lean)
and
[src/Lib/GLn/SchurModule/WeylKernel.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/WeylKernel.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
where surjectivity was stated over $`\mathbb{C}`; here equivariance holds over any commutative ring
and surjectivity over any field of characteristic zero.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram}

variable (R N μ) in
/-- The {lean}`R`-linear map from {lean}`BoundedSSYT N μ → R` to
{lean}`MvPolynomial (Fin N × Fin n) R` sending $`\xi` to
$`\sum_T (\operatorname{gramMatrix}(R, N, \mu)\, \xi)_T \cdot \operatorname{bideterminant}(R, \mu, h_\mu, \operatorname{ssytFilling}(T))`.
-/
noncomputable def gramPoly (hμ : μ.colLen 0 ≤ n) :
    (BoundedSSYT N μ → R) →ₗ[R] MvPolynomial (Fin N × Fin n) R :=
  (Fintype.linearCombination R fun T : BoundedSSYT N μ ↦
    bideterminant R μ hμ (ssytFilling T)).comp (gramMatrix R N μ).mulVecLin

/-- Expansion of {name}`gramPoly` in the standard bideterminant basis. -/
theorem gramPoly_apply (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ =
      ∑ T : BoundedSSYT N μ, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T) := by
  simp only [gramPoly, LinearMap.comp_apply, mulVecLin_apply, Fintype.linearCombination_apply]

/-- Expansion of {name}`gramPoly` over all column-strict fillings via {name}`tensorEmbedding`. -/
theorem gramPoly_eq_sum_tensorEmbedding_mulVec (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ =
      ∑ S : ColumnStrictFilling N μ, (tensorEmbedding R N μ *ᵥ ξ) S •
        bideterminant R μ hμ S.filling := by
  rw [gramPoly_apply]
  simp_rw [bideterminant_filling_eq_sum hμ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_smul, gramMatrix_def, ← mulVec_mulVec]
  congr 1
  simp [mulVec, dotProduct, mul_comm]

/-- Every polynomial in the image of {name}`gramPoly` belongs to the dual Weyl module. -/
theorem gramPoly_mem_dualWeylModule (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N μ hμ ξ ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s) := by
  rw [← span_bideterminant_ssytFilling_eq R N hμ, gramPoly_apply]
  exact Submodule.sum_mem _ fun T _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- {name}`gramPoly` commutes with base change along any ring homomorphism {lean}`φ : R →+* S`. -/
theorem map_gramPoly {S : Type*} [CommRing S] (φ : R →+* S) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → R) :
    MvPolynomial.map φ (gramPoly R N μ hμ ξ) = gramPoly S N μ hμ (φ ∘ ξ) := by
  simp only [gramPoly_apply, map_sum, smul_eq_C_mul, map_mul, map_C, map_bideterminant]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← gramMatrix_map φ, ← RingHom.map_mulVec]

/-- Evaluating {lean}`gramPoly R N μ hμ v` at a matrix {lean}`x` equals the dot product of
{lean}`evalVector μ hμ x` with {lean}`gramMatrix R N μ *ᵥ v`. -/
theorem eval_gramPoly (hμ : μ.colLen 0 ≤ n) (x : Matrix (Fin N) (Fin n) R)
    (v : BoundedSSYT N μ → R) :
    eval (fun p ↦ x p.fst p.snd) (gramPoly R N μ hμ v) =
      evalVector μ hμ x ⬝ᵥ (gramMatrix R N μ *ᵥ v) := by
  simp only [gramPoly_apply, map_sum, smul_eval, dotProduct, evalVector_apply]
  exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _

/-- Evaluating {name}`gramPoly` at an evaluation vector {lean}`evalVector μ hμ y` produces the Weyl
kernel {lean}`weylKernel μ hμ x y` at every matrix {lean}`x`. -/
theorem eval_gramPoly_evalVector (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ x p.fst p.snd) (gramPoly R N μ hμ (evalVector μ hμ y)) = weylKernel μ hμ x y := by
  rw [eval_gramPoly, weylKernel_eq_dotProduct_gramMatrix_mulVec]

/-- *Equivariance of {name}`gramPoly`.* For every rectangular matrix
{lean}`z : Matrix (Fin N') (Fin N) R`, {name}`gramPoly` intertwines the Schur action
{lean}`schurMatrix μ z` with left multiplication by $`z^T` on the polynomial variables. -/
theorem gramPoly_schurMatrix_mulVec (hμ : μ.colLen 0 ≤ n) (z : Matrix (Fin N') (Fin N) R)
    (ξ : BoundedSSYT N μ → R) :
    gramPoly R N' μ hμ (schurMatrix μ z *ᵥ ξ) = mvPolynomialMulLeft zᵀ (gramPoly R N μ hμ ξ) := by
  rw [gramPoly_apply, gramPoly_apply, mulVec_mulVec, gramMatrix_mul_schurMatrix, ← mulVec_mulVec,
    map_sum]
  simp only [map_smul, mvPolynomialMulLeft_bideterminant μ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun U _ ↦ mul_comm _ _

/-- *Equivariance of {name}`gramPoly` with full columns split off.* Let {lean}`ν` be {lean}`μ` with
{lean}`d` columns of full height {lean}`N` prepended, $`N \le n`, and
{lean}`z : Matrix (Fin N') (Fin N) R`. For
$`S(z) = \operatorname{submatrix}(\operatorname{schurMatrix}(\nu, z), \operatorname{id}, e^{-1})`,
{name}`gramPoly` sends $`S(z)\, \xi` to the substitution along $`z^T` of
$`\Delta^d \cdot \operatorname{gramPoly}(\mu, \xi)`, where $`\Delta` is the leading $`N \times N`
minor. -/
theorem gramPoly_submatrix_schurMatrix_mulVec {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
    (hN : N ≤ n) (z : Matrix (Fin N') (Fin N) R) (ξ : BoundedSSYT N μ → R) :
    gramPoly R N' ν (hν.trans hN)
        ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ) =
      mvPolynomialMulLeft zᵀ (mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        gramPoly R N μ (hμ.trans hN) ξ) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  have hsub : (schurMatrix ν z).submatrix id e.symm *ᵥ ξ = schurMatrix ν z *ᵥ (ξ ∘ e) := by
    simpa using submatrix_mulVec_equiv (schurMatrix ν z) ξ id e.symm
  have hG : gramMatrix R N ν *ᵥ (ξ ∘ e) = (gramMatrix R N μ *ᵥ ξ) ∘ e := by
    rw [gramMatrix_eq_submatrix hμ hν h, submatrix_mulVec_equiv]
    simp [e, Function.comp_def]
  rw [hsub, gramPoly_schurMatrix_mulVec]
  congr 1
  rw [gramPoly_apply, gramPoly_apply, Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hG, Function.comp_apply, bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, mul_smul_comm]

/-- Over any torsion-free commutative ring, {name}`gramPoly` is injective. -/
theorem gramPoly_injective [IsAddTorsionFree R] (hμ : μ.colLen 0 ≤ n) :
    Function.Injective (gramPoly R N μ hμ) := by
  classical
  have hli := linearIndependent_bideterminant_ssytFilling R N μ hμ
  exact hli.fintypeLinearCombination_injective.comp
    (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (det_gramMatrix_mem_nonZeroDivisors N μ))

/-- Over any field of characteristic zero, the range of {name}`gramPoly` is the entire dual Weyl
module {lean}`dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)`. -/
theorem range_gramPoly {K : Type*} [Field K] [CharZero K] (hμ : μ.colLen 0 ≤ n) :
    LinearMap.range (gramPoly K N μ hμ) = dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact gramPoly_mem_dualWeylModule hμ ξ
  · rw [← span_bideterminant_ssytFilling_eq K N hμ, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    have hsurj : Function.Surjective (gramMatrix K N μ).mulVecLin :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_gramMatrix_ne_zero N μ)))
    obtain ⟨ξ, hξ⟩ := hsurj (Pi.single T 1)
    refine ⟨ξ, ?_⟩
    rw [gramPoly_apply, ← mulVecLin_apply, hξ]
    simp

/-- The Gram polynomial of the highest-weight basis vector is the highest-weight
bideterminant. -/
@[simp]
theorem gramPoly_single_highestWeight [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N)
    (hμ : μ.colLen 0 ≤ n) :
    gramPoly R N μ hμ (Pi.single (BoundedSSYT.highestWeight μ hN) 1) =
      bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)) := by
  have hcol : gramMatrix R N μ *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) 1 =
      Pi.single (BoundedSSYT.highestWeight μ hN) 1 := by
    rw [mulVec_single_one, col_gramMatrix_highestWeight]
  rw [gramPoly_apply, hcol]
  simp [Pi.single_apply]

/-- Extracting a monomial coefficient {lean}`m` from
{lean}`eval (C ∘ x) (gramPoly (MvPolynomial σ R) N μ hμ θ)` equals evaluating
{lean}`gramPoly R N μ hμ (fun i ↦ (θ i).coeff m)` at {lean}`x`. -/
theorem coeff_eval_gramPoly_C {σ : Type*} (hμ : μ.colLen 0 ≤ n)
    (θ : BoundedSSYT N μ → MvPolynomial σ R) (x : Fin N × Fin n → R) (m : σ →₀ ℕ) :
    (eval (C ∘ x) (gramPoly (MvPolynomial σ R) N μ hμ θ)).coeff m =
      eval x (gramPoly R N μ hμ fun i ↦ (θ i).coeff m) := by
  let xm : Matrix (Fin N) (Fin n) R := Matrix.of (Function.curry x)
  have hxm : x = fun p ↦ xm p.fst p.snd := funext fun ⟨i, j⟩ ↦ by simp [xm]
  have hCxm : C ∘ x = fun p ↦ (xm.map (C : R →+* MvPolynomial σ R)) p.fst p.snd :=
    funext fun ⟨i, j⟩ ↦ by simp [xm]
  rw [hCxm, eval_gramPoly, hxm, eval_gramPoly, evalVector_map μ hμ C xm,
    ← gramMatrix_map (C : R →+* MvPolynomial σ R), Matrix.dotProduct_mulVec]
  have hvec : (C ∘ evalVector μ hμ xm) ᵥ* (gramMatrix R N μ).map C =
      C ∘ (evalVector μ hμ xm ᵥ* gramMatrix R N μ) :=
    funext fun i ↦ (RingHom.map_vecMul (C : R →+* MvPolynomial σ R) (gramMatrix R N μ)
      (evalVector μ hμ xm) i).symm
  rw [hvec, dotProduct, coeff_sum]
  simp only [Function.comp_apply, coeff_C_mul]
  rw [← dotProduct, ← Matrix.dotProduct_mulVec]

/-- The Gram polynomial of an evaluation vector {lean}`evalVector μ hN A` is
{lean}`mvPolynomialMulLeft Aᵀ` applied to the highest-weight bideterminant. -/
theorem gramPoly_evalVector (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (A : Matrix (Fin N') (Fin N) R) :
    gramPoly R N' μ hμ (evalVector μ hN A) =
      mvPolynomialMulLeft Aᵀ
        (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))) := by
  classical
  have h := gramPoly_schurMatrix_mulVec hμ A (Pi.single (BoundedSSYT.highestWeight μ hN) 1)
  rwa [schurMatrix_mulVec_single_highestWeight, gramPoly_single_highestWeight] at h

end DualWeylModule

end TauCeti
