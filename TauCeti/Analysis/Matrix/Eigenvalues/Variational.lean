/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import scripts.DocRoles

set_option doc.verso true

/-!
# Ky Fan's principles for Hermitian matrices

For a Hermitian matrix $`A` indexed by a finite type $`\iota`, with decreasingly sorted eigenvalues
$`\lambda_0 \ge \cdots \ge \lambda_{n-1}` ({name}`Matrix.IsHermitian.eigenvalues₀`,
$`n = \operatorname{card} \iota`), and $`k \le n`:

* the largest value of $`\sum_a \operatorname{re}(u_a^* A u_a)` over orthonormal families
  $`u_0, \ldots, u_{k-1}` of coordinate vectors is the sum $`\lambda_0 + \cdots + \lambda_{k-1}` of
  the $`k` largest eigenvalues;
* the least value is the sum $`\lambda_{n-1} + \cdots + \lambda_{n-k}` of the $`k` smallest
  eigenvalues.

Orthonormality is stated on coordinates, $`u_a^* u_b = {\delta_a}_b`. For $`k = 1` these are the
Rayleigh characterizations of the extreme eigenvalues; for real symmetric matrices the objective is
the trace $`tr(U^T(A, U))` of the compression of $`A` to the columns of $`U = (u_0 \cdots u_{k-1})`,
which is how spectral embeddings such as Laplacian eigenmaps are set up.

These are the operator statements {name}`LinearMap.IsSymmetric.isGreatest_sum_re_inner_apply_self`
and {name}`LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self` for the Euclidean operator
{name}`Matrix.toEuclideanLin` of $`A`, whose sorted eigenvalues are by definition those of $`A`.

## Main results

* {forward}`Matrix.IsHermitian.isGreatest_sum_re_star_dotProduct_mulVec`: Ky Fan's maximum
  principle.
* {forward}`Matrix.IsHermitian.isLeast_sum_re_star_dotProduct_mulVec`: Ky Fan's minimum principle.

## References

* K. Fan, _On a theorem of Weyl concerning eigenvalues of linear transformations I_, Proc. Natl.
  Acad. Sci. USA *35* (1949), 652–655.
* R. A. Horn, C. R. Johnson, _Matrix Analysis_, 2nd ed., Cambridge University Press (2013),
  Corollary 4.3.39.
-/

public section

open Finset
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- Orthonormal families of the Euclidean space, read on coordinates, are the families of coordinate
vectors with $`u_a^* u_b = {\delta_a}_b`
({name}`EuclideanSpace.orthonormal_toLp_iff_star_dotProduct`); on them the Euclidean quadratic form
of {lean}`A` is $`\operatorname{re}(u_a^* A u_a)`. So the values of
$`\sum_a \operatorname{re}(u_a^* A u_a)` over coordinate families with $`u_a^* u_b = {\delta_a}_b`
are those of $`\sum_a \operatorname{re} \langle A w_a, w_a \rangle` over orthonormal families
$`(w_a)`. -/
private theorem setOf_sum_re_star_dotProduct_mulVec_eq (A : Matrix ι ι 𝕜) (k : ℕ) :
    {t | ∃ u : Fin k → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))} =
      {s | ∃ w : Fin k → EuclideanSpace 𝕜 ι, Orthonormal 𝕜 w ∧
        ∑ a, RCLike.re ⟪toEuclideanLin A (w a), w a⟫_𝕜 = s} := by
  ext t
  simp_rw [Set.mem_ofPred_eq, re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun a ↦ WithLp.toLp 2 (u a),
      EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.2 hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun a ↦ (w a).ofLp, EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.1
      (by simpa only [WithLp.toLp_ofLp] using hw), rfl⟩

/-- *Ky Fan's maximum principle for Hermitian matrices.* For $`k \le \operatorname{card} \iota`, the
sum $`\lambda_0 + \cdots + \lambda_{k-1}` of the {lean}`k` largest eigenvalues of {lean}`A` is the
largest value of $`\sum_a \operatorname{re}(u_a^* A u_a)` over families $`u_0, \ldots, u_{k-1}` with
$`u_a^* u_b = {\delta_a}_b`. -/
theorem IsHermitian.isGreatest_sum_re_star_dotProduct_mulVec (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    IsGreatest {t | ∃ u : Fin k → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))}
      (∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hk j)) := by
  rw [setOf_sum_re_star_dotProduct_mulVec_eq, ← TauCeti.prefixSum_eq_sum_castLE hk,
    TauCeti.prefixSum_def, hA.eigenvalues₀_eq_eigenvalues]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).isGreatest_sum_re_inner_apply_self
    finrank_euclideanSpace hk

/-- *Ky Fan's minimum principle for Hermitian matrices.* For $`k \le \operatorname{card} \iota`, the
sum $`\lambda_{n-1} + \cdots + \lambda_{n-k}` of the {lean}`k` smallest eigenvalues of {lean}`A` is
the least value of $`\sum_a \operatorname{re}(u_a^* A u_a)` over families $`u_0, \ldots, u_{k-1}`
with $`u_a^* u_b = {\delta_a}_b`. -/
theorem IsHermitian.isLeast_sum_re_star_dotProduct_mulVec (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    IsLeast {t | ∃ u : Fin k → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))}
      (∑ j : Fin k, hA.eigenvalues₀ (Fin.rev (Fin.castLE hk j))) := by
  rw [setOf_sum_re_star_dotProduct_mulVec_eq,
    ← TauCeti.prefixSum_eq_sum_castLE hk (fun j ↦ hA.eigenvalues₀ j.rev),
    TauCeti.prefixSum_def, hA.eigenvalues₀_eq_eigenvalues]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).isLeast_sum_re_inner_apply_self
    finrank_euclideanSpace hk

end Matrix
