/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity
import TauCeti.LinearAlgebra.Eigenspace.Idempotents
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Idempotents.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues of combinations of complete orthogonal idempotents

Let $`E` be a finite complete orthogonal family of idempotent matrices: $`E(i) \cdot E(j) = 0` for
$`i \ne j` and $`\sum_i E(i) = 1`. The matrix $`\sum_i c(i) \bullet E(i)` acts on the range of each
$`E(i)` as the scalar $`c(i)`, so its eigenspace at $`\mu` has dimension
$`\sum_{i : c(i) = \mu} \operatorname{rank}(E(i))`
({forward}`Matrix.finrank_eigenspace_mulVecLin_sum_smul`). For a Hermitian matrix
$`M = \sum_i \theta(i) \bullet E(i)` with real $`\theta i`, this computes the sorted eigenvalue list
{name}`Matrix.IsHermitian.eigenvalues₀` of hM as a multiset: each $`\theta i` occurs
$`\operatorname{rank}(E(i))` times, and these counts add up when several $`\theta i` coincide
({forward}`Matrix.IsHermitian.map_eigenvalues₀_eq_sum_replicate_rank`). Neither symmetry of the
$`E(i)` nor distinctness of the $`\theta i` is needed. When the $`\theta i` are distinct, the
multiplicity of $`\theta i` is exactly $`\operatorname{rank}(E(i))`
({forward}`Matrix.IsHermitian.card_filter_eigenvalues₀_eq_rank`). The rank of an idempotent matrix
is its trace
({name (scope := "TauCeti.LinearAlgebra.Trace.Idempotent")}`Matrix.IsIdempotentElem.trace_eq_rank`),
which is often the easier quantity to compute.

This is how a spectrum is read off from a spectral decomposition built from explicit eigenvectors,
or from the primitive idempotents of an association scheme.

## Main results

* {forward}`Matrix.finrank_eigenspace_mulVecLin_sum_smul`: over a field, the eigenspace of
  $`\sum_i c(i) \bullet E(i)` at $`\mu` has dimension
  $`\sum_{i : c(i) = \mu} \operatorname{rank}(E(i))`.
* {forward}`Matrix.IsHermitian.card_filter_eigenvalues₀_eq_sum_rank`: for
  $`M = \sum_i \theta(i) \bullet E(i)` Hermitian, the multiplicity of $`\mu` in
  {name}`Matrix.IsHermitian.eigenvalues₀` of hM is
  $`\sum_{i : \theta(i) = \mu} \operatorname{rank}(E(i))`.
* {forward}`Matrix.IsHermitian.map_eigenvalues₀_eq_sum_replicate_rank`: the multiset of the
  eigenvalues of $`M` is $`\sum_i \operatorname{replicate}(\operatorname{rank}(E(i)), \theta(i))`.
* {forward}`Matrix.IsHermitian.card_filter_eigenvalues₀_eq_rank`: for distinct $`\theta i`, the
  multiplicity of $`\theta i` is $`\operatorname{rank}(E(i))`.
* {forward}`Matrix.IsHermitian.mem_span_setOf_isIdempotentElem`: conversely, every Hermitian matrix
  is a linear combination of idempotents of the subalgebra it generates.

## References

* N. Biggs, _Algebraic Graph Theory_, 2nd ed., Cambridge University Press (1993), Additional
  result 2j, p. 13.
-/

public section

open Module

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

section Field

variable {K : Type*} [Field K] [DecidableEq K] {E : ι → Matrix n n K}

/-- *Eigenspaces of an idempotent decomposition.* For a complete orthogonal family of
idempotent matrices {lean}`E`, the eigenspace of {lean}`∑ i, c i • E i` at {lean}`μ` has dimension
{lean}`∑ i with c i = μ, rank (E i)`. -/
theorem finrank_eigenspace_mulVecLin_sum_smul (hE : CompleteOrthogonalIdempotents E)
    (c : ι → K) (μ : K) :
    finrank K (End.eigenspace (∑ i, c i • E i).mulVecLin μ) = ∑ i with c i = μ, (E i).rank := by
  -- Transport the family to endomorphisms along the algebra isomorphism `toLinAlgEquiv'`.
  let φ := (toLinAlgEquiv' : Matrix n n K ≃ₐ[K] End K (n → K))
  have hφ (A : Matrix n n K) : φ A = A.mulVecLin :=
    LinearMap.ext fun v ↦ (toLinAlgEquiv'_apply A v).trans (mulVecLin_apply A v).symm
  have hE' : CompleteOrthogonalIdempotents fun i ↦ (E i).mulVecLin := by
    simpa [Function.comp_def, hφ] using hE.map (φ : Matrix n n K →+* End K (n → K))
  have h := hE'.eigenspace_sum_smul c μ
  simp only [← hφ, ← map_smul, ← map_sum] at h
  rw [← hφ, h, hφ, finrank_range_mulVecLin,
    OrthogonalIdempotents.rank_sum hE.toOrthogonalIdempotents]

end Field

variable {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜} {E : ι → Matrix n n 𝕜} {θ : ι → ℝ}

/-- For a Hermitian matrix {lean}`M = ∑ i, θ i • E i` with real $`\theta i` and a complete
orthogonal family of idempotent matrices {lean}`E`, the multiplicity of {lean}`μ` in the sorted
eigenvalue list of {lean}`M` is {lean}`∑ i with θ i = μ, rank (E i)`. -/
theorem IsHermitian.card_filter_eigenvalues₀_eq_sum_rank (hM : M.IsHermitian)
    (hE : CompleteOrthogonalIdempotents E) (hME : M = ∑ i, (θ i : 𝕜) • E i) (μ : ℝ) :
    Finset.card {k | hM.eigenvalues₀ k = μ} = ∑ i with θ i = μ, (E i).rank := by
  classical
  rw [hM.card_filter_eigenvalues₀_eq, hME, finrank_eigenspace_mulVecLin_sum_smul hE]
  simp_rw [RCLike.ofReal_inj]

/-- *The spectrum of an idempotent decomposition.* For a Hermitian matrix {lean}`M = ∑ i, θ i • E i`
with real $`\theta i` and a complete orthogonal family of idempotent matrices {lean}`E`, the
multiset of the eigenvalues of {lean}`M` is
$`\sum_i \operatorname{replicate}(\operatorname{rank}(E(i)), \theta(i))`. -/
theorem IsHermitian.map_eigenvalues₀_eq_sum_replicate_rank (hM : M.IsHermitian)
    (hE : CompleteOrthogonalIdempotents E) (hME : M = ∑ i, (θ i : 𝕜) • E i) :
    Multiset.map hM.eigenvalues₀ Finset.univ.val =
      ∑ i, Multiset.replicate (E i).rank (θ i) := by
  classical
  ext μ
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Multiset.count_sum']
  simp_rw [Multiset.count_replicate, eq_comm (a := μ)]
  rw [hM.card_filter_eigenvalues₀_eq_sum_rank hE hME, Finset.sum_filter]

/-- For a Hermitian matrix {lean}`M = ∑ i, θ i • E i` with distinct real {lean}`θ i` and a complete
orthogonal family of idempotent matrices {lean}`E`, the multiplicity of {lean}`θ i` in the sorted
eigenvalue list of {lean}`M` is {lean}`rank (E i)`. -/
theorem IsHermitian.card_filter_eigenvalues₀_eq_rank (hM : M.IsHermitian)
    (hE : CompleteOrthogonalIdempotents E) (hME : M = ∑ i, (θ i : 𝕜) • E i)
    (hθ : Function.Injective θ) (i : ι) :
    Finset.card {k | hM.eigenvalues₀ k = θ i} = (E i).rank := by
  classical
  rw [hM.card_filter_eigenvalues₀_eq_sum_rank hE hME, Finset.sum_eq_single_of_mem i (by simp)]
  exact fun j hj hji ↦ absurd (hθ (Finset.mem_filter.1 hj).2) hji

/-- *A Hermitian matrix is a combination of idempotents of the algebra it generates.* The spectral
theorem writes {lean}`M` as $`\sum_i \lambda(i) \bullet P(i)` with the rank-one eigenprojections
$`P(i)`, which form a complete orthogonal family; grouping them by eigenvalue gives the spectral
projections of {lean}`M`, which are polynomials in {lean}`M`. -/
theorem IsHermitian.mem_span_setOf_isIdempotentElem (hM : M.IsHermitian) :
    M ∈ Submodule.span 𝕜 {Q | Q ∈ Algebra.adjoin 𝕜 {M} ∧ IsIdempotentElem Q} := by
  let φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hM.eigenvectorUnitary
  have hP : CompleteOrthogonalIdempotents fun i ↦ φ (single i i 1) :=
    completeOrthogonalIdempotents_single_one.map (φ : Matrix n n 𝕜 →+* Matrix n n 𝕜)
  have hM' : M = ∑ i, (hM.eigenvalues i : 𝕜) • φ (single i i 1) := by
    conv_lhs => rw [hM.spectral_theorem, ← sum_single_eq_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one, Function.comp_apply]
  have h := hP.sum_smul_mem_span_setOf_isIdempotentElem fun i ↦ (hM.eigenvalues i : 𝕜)
  rwa [← hM'] at h

end Matrix
