/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Data.Finset.Sort
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of an exterior power of a linear map

For an $`\mathbb{R}`-linear map $`A \colon E \to F`
between finite-dimensional real inner product spaces, the operator
norm of $`\bigwedge^k A`, that is {name}`exteriorPower.map` applied to $`k` and $`A`, on Mathlib's
inner product spaces $`\bigwedge_{\mathbb{R}}^k E` and $`\bigwedge_{\mathbb{R}}^k F` is the product
$`\prod_{i < k} \sigma_i(A)` of the $`k` largest singular values of $`A`. Both sides are $`1` at
$`k = 0`, and both vanish once $`k` exceeds the rank of $`A`.

The right singular basis $`(v_i)` of $`A` induces the orthonormal basis
$`v_{i_1} \land \cdots \land v_{i_k}` of $`\bigwedge_{\mathbb{R}}^k E`, indexed by the $`k`-subsets
$`i_1 < \cdots < i_k`. Since $`\langle A v_i, A v_j \rangle = \sigma_i^2 \langle v_i, v_j \rangle`,
the images $`\bigwedge^k A (v_{i_1} \land \cdots \land v_{i_k})` are pairwise orthogonal with norm
$`\sigma_{i_1} \cdots \sigma_{i_k}`, so $`\bigwedge^k A` stretches each basis vector by such a
product and the largest stretch is the product of the first $`k` singular values.

Together with the submultiplicativity
$`\|\bigwedge^k (A B)\| \le \|\bigwedge^k A\| \, \|\bigwedge^k B\|`
({name (scope := "TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic")}`LinearMap.norm_exteriorPower_map_comp_le`,
in {module -checked}`TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic`), this turns products
of singular values into operator norms: it is the form in which multiplicative singular value
inequalities and the products of matrices in the Oseledets theorem use exterior powers.

## Main results

* {forward}`LinearMap.norm_exteriorPower_map_eq_prod_singularValues`:
  $`\|\bigwedge^k A\| = \prod_{i < k} \sigma_i(A)`.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer, 1997, proof of
  Theorem IV.2.5.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, proof of 9.H.1.
-/

public section

noncomputable section

open Module Finset exteriorPower
open scoped RealInnerProductSpace

namespace LinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The images under $`\bigwedge^k A` of the basis of {lean}`⋀[ℝ]^k E` induced by the right singular
basis of {lean}`A` are orthogonal, the image of $`v_{i_1} \land \cdots \land v_{i_k}` having squared
norm $`\sigma_{i_1}^2 \cdots \sigma_{i_k}^2`. -/
private theorem inner_map_rightSingularBasis_exteriorPower (A : E →ₗ[ℝ] F) {k : ℕ}
    (s t : Set.powersetCard (Fin (finrank ℝ E)) k) :
    ⟪map k A (A.rightSingularBasis.exteriorPower k s),
        map k A (A.rightSingularBasis.exteriorPower k t)⟫ =
      (∏ j, A.singularValues (Set.powersetCard.ofFinEmbEquiv.symm s j) ^ 2) *
        if s = t then 1 else 0 := by
  rw [← (A.rightSingularBasis.exteriorPower k).inner_eq_ite s t]
  simp only [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    basis_apply, ιMulti_family, map_apply_ιMulti, inner_ιMulti_ιMulti, Function.comp_apply]
  rw [OrthonormalBasis.coe_toBasis, ← Matrix.det_mul_row]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply, A.inner_apply_rightSingularBasis, RCLike.ofReal_real_eq_id, id_eq]

/-- In the basis of {lean}`⋀[ℝ]^k E` induced by the right singular basis of {lean}`A`,
$`\|\bigwedge^k A \, x\|^2` is the sum of the squared coordinates of {lean}`x` weighted by the
squared singular value products. -/
private theorem norm_map_sq_eq_sum (A : E →ₗ[ℝ] F) {k : ℕ} (x : ⋀[ℝ]^k E) :
    ‖map k A x‖ ^ 2 = ∑ s : Set.powersetCard (Fin (finrank ℝ E)) k,
      (∏ j, A.singularValues (Set.powersetCard.ofFinEmbEquiv.symm s j) ^ 2) *
        ⟪A.rightSingularBasis.exteriorPower k s, x⟫ ^ 2 := by
  conv_lhs => rw [← (A.rightSingularBasis.exteriorPower k).sum_repr' x]
  simp_rw [← real_inner_self_eq_norm_sq, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, inner_map_rightSingularBasis_exteriorPower,
    mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  refine sum_congr rfl fun s _ ↦ ?_
  ring

/-- *The norm of an exterior power.* For a linear map {lean}`A` between finite-dimensional real
inner product spaces, the operator norm of $`\bigwedge^k A` on {lean}`⋀[ℝ]^k` is the product of the
{lean}`k` largest singular values of {lean}`A`. Both sides are $`1` for $`k = 0` and $`0` for
{lean}`k` beyond the rank of {lean}`A`. -/
theorem norm_exteriorPower_map_eq_prod_singularValues (A : E →ₗ[ℝ] F) (k : ℕ) :
    ‖toContinuousLinearMap (map k A)‖ = ∏ i ∈ Finset.range k, A.singularValues i := by
  set b := A.rightSingularBasis.exteriorPower k
  have hM : 0 ≤ ∏ i ∈ Finset.range k, A.singularValues i :=
    prod_nonneg fun i _ ↦ A.singularValues_nonneg i
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_) ?_
  · rw [coe_toContinuousLinearMap']
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg x)) ?_
    rw [mul_pow, norm_map_sq_eq_sum, ← b.sum_sq_inner_right x, mul_sum]
    refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    -- Each weight `σ_{i₁}² ⋯ σ_{iₖ}²` is at most `σ₀² ⋯ σ_{k-1}²`, since `iⱼ ≥ j`.
    rw [prod_pow]
    refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ A.singularValues_nonneg _)
      (A.prod_singularValues_le_prod_range fun j ↦ ?_) 2
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact s.val.val_le_val_orderEmbOfFin s.prop j
  · rcases lt_or_ge (finrank ℝ E) k with hk | hk
    · -- Beyond the dimension of `E` the product has the factor `σ_{dim E} = 0`.
      rw [prod_eq_zero (Finset.mem_range.2 hk) (A.singularValues_of_finrank_le le_rfl)]
      exact ContinuousLinearMap.opNorm_nonneg _
    -- The wedge `v₀ ∧ ⋯ ∧ v_{k-1}` of the first `k` right singular vectors attains the bound.
    set s₀ := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)
    have h := inner_map_rightSingularBasis_exteriorPower A s₀ s₀
    simp only [↓reduceIte, mul_one, real_inner_self_eq_norm_sq, s₀, Equiv.symm_apply_apply,
      Fin.coe_castLEOrderEmb, Fin.val_castLE] at h
    rw [prod_pow, Fin.prod_univ_eq_prod_range (fun i ↦ A.singularValues i)] at h
    have hle := (toContinuousLinearMap (map k A)).le_opNorm (b s₀)
    rw [b.norm_eq_one, mul_one, coe_toContinuousLinearMap'] at hle
    refine le_trans (le_of_eq ?_) hle
    exact ((pow_left_inj₀ (norm_nonneg _) hM two_ne_zero).1 h).symm

end LinearMap
