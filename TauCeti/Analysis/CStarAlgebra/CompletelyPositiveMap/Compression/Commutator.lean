/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.AsymptoticDomain
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Matrix
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.Projection.Commutator
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicativity defects of compressions and commutators with projections

Let $`K` be a finite-dimensional subspace of a Hilbert space $`H`, with orthogonal projection $`P`,
$`Q = 1 - P` the projection onto $`K^\perp`, and an orthonormal basis $`e_1, \ldots, e_n` of $`K`.
The compression $`\varphi_P(T) = (\langle e_i, T e_j \rangle)_{ij}` of $`B(H)` to $`M_n`
({name}`CompletelyPositiveMap.compression`) is the map $`T \mapsto PTP` written in this basis. Its
multiplicativity defect at $`T` is the Gram matrix of the vectors $`Q T e_i`, the part of $`T e_i`
that $`T` moves out of $`K`:
$`\varphi_P(T^\star T) - \varphi_P(T)^\star \varphi_P(T) = (\langle Q T e_i, Q T e_j \rangle)_{ij}`
({forward}`CompletelyPositiveMap.compression_star_mul_sub_star_mul_apply`). Hence the 2-norm defect
{name}`CompletelyPositiveMap.twoNormDefect` and the norm defect
{name}`CompletelyPositiveMap.normDefect` are

* $`d_2(\varphi_P, T) = n^{-1} \sum_i \|Q T e_i\|^2 = \|Q T P\|_{HS}^2 / \operatorname{Tr}(P)`
  ({forward}`CompletelyPositiveMap.twoNormDefect_compression` and
  {forward}`CompletelyPositiveMap.twoNormDefect_compression_eq_sq_hilbertSchmidtNorm`);
* $`d_\infty(\varphi_P, T) = \|Q T P\|^2` ({forward}`CompletelyPositiveMap.normDefect_compression`).

Since the commutator $`PT - TP` splits into the off-diagonal blocks $`P T Q` and $`Q T P`, whose
Hilbert–Schmidt norms add in squares and whose operator norms combine by a maximum, this gives
the identities of N. P. Brown's Lemma 2.1:

* $`\|PT - TP\|_{HS}^2 / \operatorname{Tr}(P) = d_2(\varphi_P, T) + d_2(\varphi_P, T^\star)`
  ({forward}`CompletelyPositiveMap.sq_hilbertSchmidtNorm_commutator_div_finrank`);
* $`\|PT - TP\|^2 = \max(d_\infty(\varphi_P, T), d_\infty(\varphi_P, T^\star))`
  ({forward}`CompletelyPositiveMap.sq_norm_commutator_eq_max`).

Consequently, along a net of finite-dimensional subspaces $`K_i` whose projections $`P_i` almost
commute with $`T` in the normalized Hilbert–Schmidt norm,
$`\|P_i T - T P_i\|_{HS} / \|P_i\|_{HS} \to 0` (note $`\|P_i\|_{HS}^2 = \operatorname{Tr}(P_i)`),
the operator $`T` lies in the asymptotic 2-norm multiplicative domain
{name}`TauCeti.asymptoticTwoNormDomain` of the compressions $`\varphi_{P_i}`
({forward}`TauCeti.mem_asymptoticTwoNormDomain_compression`), so they are asymptotically
multiplicative in 2-norm against $`T` on either side. As that domain is a C⋆-subalgebra, it suffices
to check the condition on a generating set
({forward}`TauCeti.topologicalClosure_adjoin_le_asymptoticTwoNormDomain_compression`). In operator
norm, projections with $`\|P_i T - T P_i\| \to 0` give the same conclusions for the asymptotic norm
multiplicative domain ({forward}`TauCeti.mem_asymptoticNormDomain_compression`,
{forward}`TauCeti.topologicalClosure_adjoin_le_asymptoticNormDomain_compression`). These are the
compressions to Følner-type nets of projections.

## References

* N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_, Mem. Amer.
  Math. Soc. 184 (2006), no. 865; [arXiv:math/0304009v2](https://arxiv.org/abs/math/0304009v2),
  Lemma 2.1 and the proof of Theorem 3.1.6.
-/

public section

noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace CompletelyPositiveMap

variable {n : Type*} [Fintype n] {K : Submodule ℂ H} [K.HasOrthogonalProjection]
  (b : OrthonormalBasis n ℂ K) (T : H →L[ℂ] H)

/-- *The defect of a compression is a Gram matrix.* For an orthonormal basis $`(e_i)` of {lean}`K`,
the entries of $`\varphi(T^\star T) - \varphi(T)^\star \varphi(T)` for the compression $`\varphi` by
$`(e_i)` are the inner products $`\langle Q T e_i, Q T e_j \rangle`, where $`Q` is the projection
onto {lean}`Kᗮ`. -/
theorem compression_star_mul_sub_star_mul_apply (i j : n) :
    (compression (fun k ↦ (b k : H)) (star T * T) -
        star (compression (fun k ↦ (b k : H)) T) * compression (fun k ↦ (b k : H)) T) i j =
      ⟪Kᗮ.starProjection (T (b i)), Kᗮ.starProjection (T (b j))⟫_ℂ := by
  -- `(φ(T)⋆φ(T))ᵢⱼ = Σₖ ⟪T eᵢ, eₖ⟫ ⟪eₖ, T eⱼ⟫ = ⟪T eᵢ, P T eⱼ⟫`.
  have hsum : ∑ k, star ⟪(b k : H), T (b i)⟫_ℂ * ⟪(b k : H), T (b j)⟫_ℂ =
      ⟪T (b i), K.starProjection (T (b j))⟫_ℂ := by
    simp [b.starProjection_eq_sum_rankOne, inner_sum, inner_smul_right, mul_comm]
  -- `⟪Q x, Q y⟫ = ⟪x, Q y⟫ = ⟪x, y⟫ - ⟪x, P y⟫`.
  have hQ (x y : H) : ⟪Kᗮ.starProjection x, Kᗮ.starProjection y⟫_ℂ =
      ⟪x, y⟫_ℂ - ⟪x, K.starProjection y⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_orthogonal']
    simp [inner_sub_right]
  simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    compression_apply, hsum, hQ, mul_apply_eq_comp, star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- *The 2-norm defect of a compression.* For an orthonormal basis $`(e_i)` of {lean}`K` and the
projection $`Q` onto {lean}`Kᗮ`, $`d_2(\varphi, T) = (\dim K)^{-1} \sum_i \|Q T e_i\|^2` for the
compression $`\varphi` by $`(e_i)`. -/
theorem twoNormDefect_compression :
    (compression (fun i ↦ (b i : H))).twoNormDefect T =
      (Module.finrank ℂ K : ℝ)⁻¹ * ∑ i, ‖Kᗮ.starProjection (T (b i))‖ ^ 2 := by
  rw [twoNormDefect_def, CStarMatrix.normalizedTrace_eq_sum,
    Module.finrank_eq_card_basis b.toBasis]
  simp only [compression_star_mul_sub_star_mul_apply, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- *The 2-norm defect of a compression in Hilbert–Schmidt form.* For the compression $`\varphi` by
an orthonormal basis of {lean}`K`, with $`P` the projection onto {lean}`K` and $`Q` the projection
onto {lean}`Kᗮ`, $`d_2(\varphi, T) = \|Q T P\|_{HS}^2 / \dim K`. -/
theorem twoNormDefect_compression_eq_sq_hilbertSchmidtNorm :
    (compression (fun i ↦ (b i : H))).twoNormDefect T =
      (Kᗮ.starProjection * T * K.starProjection).hilbertSchmidtNorm ^ 2 /
        Module.finrank ℂ K := by
  have := b.toBasis.finiteDimensional_of_finite
  rw [twoNormDefect_compression, mul_def, hilbertSchmidtNorm_comp_starProjection,
    sq_hilbertSchmidtNorm_eq_sum _ b, div_eq_inv_mul]
  simp

/-- *The norm defect of a compression.* For the compression $`\varphi` by an orthonormal basis of
{lean}`K`, with $`P` the projection onto {lean}`K` and $`Q` the projection onto {lean}`Kᗮ`,
$`d_\infty(\varphi, T) = \|Q T P\|^2`. -/
theorem normDefect_compression :
    (compression (fun i ↦ (b i : H))).normDefect T =
      ‖Kᗮ.starProjection * T * K.starProjection‖ ^ 2 := by
  classical
  -- The isometry `V : ℂⁿ → H`, `x ↦ Σ xᵢ eᵢ`, and `W = Q T V`, whose columns are the `Q T eᵢ`.
  obtain ⟨V, hV⟩ : ∃ V : EuclideanSpace ℂ n →L[ℂ] H,
      V = K.subtypeL ∘L (b.repr.symm : EuclideanSpace ℂ n →L[ℂ] K) :=
    ⟨_, rfl⟩
  have hVsingle (j : n) : V (EuclideanSpace.single j 1) = b j := by
    simp [hV, b.repr_symm_single]
  obtain ⟨W, hW⟩ : ∃ W : EuclideanSpace ℂ n →L[ℂ] H, W = (Kᗮ.starProjection * T) ∘L V :=
    ⟨_, rfl⟩
  -- The defect matrix is the matrix of `W⋆W`.
  have hdefect : compression (fun k ↦ (b k : H)) (star T * T) -
      star (compression (fun k ↦ (b k : H)) T) * compression (fun k ↦ (b k : H)) T =
      CStarMatrix.toEuclideanCLM.symm (adjoint W ∘L W) := by
    ext i j
    have h := CStarMatrix.inner_single_toEuclideanCLM_single
      (CStarMatrix.toEuclideanCLM.symm (adjoint W ∘L W)) i j
    rw [StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right] at h
    rw [← h, compression_star_mul_sub_star_mul_apply]
    simp only [hW, ContinuousLinearMap.comp_apply, hVsingle, mul_apply_eq_comp]
  -- `‖W‖ = ‖Q T P‖`, as `V` is an isometry onto `K`.
  have hWnorm : ‖W‖ = ‖Kᗮ.starProjection * T * K.starProjection‖ := by
    rw [hW, hV, ← comp_assoc, opNorm_comp_linearIsometryEquiv,
      ← K.norm_comp_starProjection_eq_norm_comp_subtypeL, ← mul_def]
  rw [normDefect_def, hdefect, ← CStarMatrix.norm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply,
    norm_adjoint_comp_self, hWnorm, sq]

/-- *Brown's commutator identity in 2-norm.* For the orthogonal projection $`P` onto {lean}`K` and
the compression $`\varphi` by an orthonormal basis of {lean}`K`,
$`\|PT - TP\|_{HS}^2 / \dim K = d_2(\varphi, T) + d_2(\varphi, T^\star)`. -/
theorem sq_hilbertSchmidtNorm_commutator_div_finrank :
    (K.starProjection * T - T * K.starProjection).hilbertSchmidtNorm ^ 2 /
        Module.finrank ℂ K =
      (compression (fun i ↦ (b i : H))).twoNormDefect T +
        (compression (fun i ↦ (b i : H))).twoNormDefect (star T) := by
  have := b.toBasis.finiteDimensional_of_finite
  rw [sq_hilbertSchmidtNorm_commutator_starProjection, add_div,
    twoNormDefect_compression_eq_sq_hilbertSchmidtNorm,
    twoNormDefect_compression_eq_sq_hilbertSchmidtNorm, star_eq_adjoint]

/-- *Brown's commutator identity in norm.* For the orthogonal projection $`P` onto {lean}`K` and the
compression $`\varphi` by an orthonormal basis of {lean}`K`,
$`\|PT - TP\|^2 = \max(d_\infty(\varphi, T), d_\infty(\varphi, T^\star))`. -/
theorem sq_norm_commutator_eq_max :
    ‖K.starProjection * T - T * K.starProjection‖ ^ 2 =
      max ((compression (fun i ↦ (b i : H))).normDefect T)
        ((compression (fun i ↦ (b i : H))).normDefect (star T)) := by
  have h := (isStarProjection_starProjection (U := K)).norm_commutator_eq_max T
  rw [← Submodule.starProjection_orthogonal'] at h
  rw [h, normDefect_compression, normDefect_compression,
    max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]

end CompletelyPositiveMap

namespace TauCeti

open CompletelyPositiveMap CStarMatrix

variable {ι : Type*} {l : Filter ι} {n : ι → Type*} [∀ i, Fintype (n i)]
  {K : ι → Submodule ℂ H} [∀ i, (K i).HasOrthogonalProjection]
  (b : ∀ i, OrthonormalBasis (n i) ℂ (K i))

/-- *Compressions to a Følner net in 2-norm.* If the projections $`P_i` onto $`K_i` satisfy
$`\|P_i T - T P_i\|_{HS}^2 / \dim K_i \to 0`, that is
$`\|P_i T - T P_i\|_{HS} / \|P_i\|_{HS} \to 0`, then {lean}`T` lies in the asymptotic 2-norm
multiplicative domain of the compressions by orthonormal bases of the $`K_i`. -/
theorem mem_asymptoticTwoNormDomain_compression {T : H →L[ℂ] H}
    (hT : Tendsto (fun i ↦ ((K i).starProjection * T - T * (K i).starProjection).hilbertSchmidtNorm
      ^ 2 / Module.finrank ℂ (K i)) l (𝓝 0)) :
    T ∈ asymptoticTwoNormDomain l (fun i ↦ compression (fun j ↦ (b i j : H)))
      (fun i ↦ norm_compression_apply_le
        ((b i).orthonormal.comp_linearIsometry (K i).subtypeₗᵢ)) := by
  classical
  have h0 (i : ι) (S : H →L[ℂ] H) :
      0 ≤ (compression (fun j ↦ (b i j : H))).twoNormDefect S :=
    twoNormDefect_nonneg
      (norm_compression_apply_le ((b i).orthonormal.comp_linearIsometry (K i).subtypeₗᵢ)) S
  have hsum := hT.congr fun i ↦ sq_hilbertSchmidtNorm_commutator_div_finrank (b i) T
  rw [mem_asymptoticTwoNormDomain_iff]
  exact ⟨squeeze_zero (fun i ↦ h0 i T) (fun i ↦ le_add_of_nonneg_right (h0 i _)) hsum,
    squeeze_zero (fun i ↦ h0 i _) (fun i ↦ le_add_of_nonneg_left (h0 i T)) hsum⟩

/-- *Compressions to a Følner net in norm.* If the projections $`P_i` onto $`K_i` satisfy
$`\|P_i T - T P_i\| \to 0`, then {lean}`T` lies in the asymptotic norm multiplicative domain of the
compressions by orthonormal bases of the $`K_i`. -/
theorem mem_asymptoticNormDomain_compression {T : H →L[ℂ] H}
    (hT : Tendsto (fun i ↦ ‖(K i).starProjection * T - T * (K i).starProjection‖) l (𝓝 0)) :
    T ∈ asymptoticNormDomain l (fun i ↦ compression (fun j ↦ (b i j : H)))
      (fun i ↦ norm_compression_apply_le
        ((b i).orthonormal.comp_linearIsometry (K i).subtypeₗᵢ)) := by
  have hmax := (by simpa using hT.pow 2 : Tendsto (fun i ↦
    ‖(K i).starProjection * T - T * (K i).starProjection‖ ^ 2) l (𝓝 0)).congr
      fun i ↦ sq_norm_commutator_eq_max (b i) T
  rw [mem_asymptoticNormDomain_iff]
  exact ⟨squeeze_zero (fun i ↦ normDefect_nonneg _ _) (fun i ↦ le_max_left _ _) hmax,
    squeeze_zero (fun i ↦ normDefect_nonneg _ _) (fun i ↦ le_max_right _ _) hmax⟩

/-- *Compressions to a Følner net are asymptotically multiplicative in 2-norm.* If
$`\|P_i T - T P_i\|_{HS}^2 / \dim K_i \to 0` for every $`T` in a set {lean}`S`, then the C⋆-algebra
generated by {lean}`S` lies in the asymptotic 2-norm multiplicative domain of the compressions by
orthonormal bases of the $`K_i`: they are asymptotically multiplicative in 2-norm against each of
its elements.
-/
theorem topologicalClosure_adjoin_le_asymptoticTwoNormDomain_compression
    {S : Set (H →L[ℂ] H)}
    (hS : ∀ T ∈ S, Tendsto (fun i ↦
      ((K i).starProjection * T - T * (K i).starProjection).hilbertSchmidtNorm ^ 2 /
        Module.finrank ℂ (K i)) l (𝓝 0)) :
    (NonUnitalStarAlgebra.adjoin ℂ S).topologicalClosure ≤
      asymptoticTwoNormDomain l (fun i ↦ compression (fun j ↦ (b i j : H)))
        (fun i ↦ norm_compression_apply_le
          ((b i).orthonormal.comp_linearIsometry (K i).subtypeₗᵢ)) :=
  NonUnitalStarSubalgebra.topologicalClosure_minimal _
    (NonUnitalStarAlgebra.adjoin_le fun T hT ↦ mem_asymptoticTwoNormDomain_compression b (hS T hT))
    (isClosed_asymptoticTwoNormDomain _)

/-- *Compressions to a Følner net are asymptotically multiplicative in norm.* If
$`\|P_i T - T P_i\| \to 0` for every $`T` in a set {lean}`S`, then the C⋆-algebra generated by
{lean}`S` lies in the asymptotic norm multiplicative domain of the compressions by orthonormal bases
of the $`K_i`. -/
theorem topologicalClosure_adjoin_le_asymptoticNormDomain_compression {S : Set (H →L[ℂ] H)}
    (hS : ∀ T ∈ S,
      Tendsto (fun i ↦ ‖(K i).starProjection * T - T * (K i).starProjection‖) l (𝓝 0)) :
    (NonUnitalStarAlgebra.adjoin ℂ S).topologicalClosure ≤
      asymptoticNormDomain l (fun i ↦ compression (fun j ↦ (b i j : H)))
        (fun i ↦ norm_compression_apply_le
          ((b i).orthonormal.comp_linearIsometry (K i).subtypeₗᵢ)) :=
  NonUnitalStarSubalgebra.topologicalClosure_minimal _
    (NonUnitalStarAlgebra.adjoin_le fun T hT ↦ mem_asymptoticNormDomain_compression b (hS T hT))
    (isClosed_asymptoticNormDomain _)

end TauCeti
