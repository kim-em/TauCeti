/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.EuclideanLin
import scripts.DocRoles

set_option doc.verso true

/-!
# The Courant–Fischer theorem for Hermitian matrices

For a Hermitian matrix $`A` indexed by a finite type $`\iota`, with decreasingly sorted eigenvalues
$`\lambda_0 \ge \cdots \ge \lambda_{n-1}` ({name}`Matrix.IsHermitian.eigenvalues₀`,
$`n = \operatorname{card} \iota`), and the quadratic form $`x \mapsto \operatorname{re}(x^* A x)` on
the Euclidean space {forward_lean}`EuclideanSpace 𝕜 ι`:

* $`\lambda_k = \max_{\dim V = k + 1} \min_{x \in V, \|x\| = 1} \operatorname{re}(x^* A x)` (max-min
  form);
* $`\lambda_k = \min_{\dim V = n - k} \max_{x \in V, \|x\| = 1} \operatorname{re}(x^* A x)` (min-max
  form).

Loewner monotonicity is in {module -checked}`TauCeti.Analysis.Matrix.Eigenvalues.Order`.

These are the operator statements {name}`LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner`
and {name}`LinearMap.IsSymmetric.eigenvalues_eq_iInf_iSup_re_inner` for the Euclidean operator
{name}`Matrix.toEuclideanLin` applied to $`A`, whose sorted eigenvalues are by definition those of
$`A`.

## Main results

* {forward}`Matrix.IsHermitian.eigenvalues₀_eq_iSup_iInf`: the max-min form.
* {forward}`Matrix.IsHermitian.eigenvalues₀_eq_iInf_iSup`: the min-max form.

## References

* R. A. Horn, C. R. Johnson, _Matrix Analysis_, 2nd ed., Cambridge University Press (2013),
  Theorem 4.2.6 and Corollary 7.7.4.
* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), Theorem A.7.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- *Courant–Fischer, max-min form, for Hermitian matrices.* The {lean}`k`-th sorted eigenvalue is
the supremum, over the subspaces $`V` of dimension $`k + 1` of the Euclidean space, of the infimum
of $`\operatorname{re}(x^* A x)` over the unit vectors $`x` of $`V`. -/
theorem IsHermitian.eigenvalues₀_eq_iSup_iInf (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k =
      ⨆ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 ι) // finrank 𝕜 V = (k : ℕ) + 1},
        ⨅ x : {x : EuclideanSpace 𝕜 ι // x ∈ (V : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
          RCLike.re (star (x : EuclideanSpace 𝕜 ι).ofLp ⬝ᵥ A *ᵥ (x : EuclideanSpace 𝕜 ι).ofLp) := by
  rw [hA.eigenvalues₀_eq_eigenvalues,
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_iSup_iInf_re_inner]
  simp_rw [re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]

/-- *Courant–Fischer, min-max form, for Hermitian matrices.* The {lean}`k`-th sorted eigenvalue is
the infimum, over the subspaces $`V` of dimension $`\operatorname{card} \iota - k` of the Euclidean
space, of the supremum of $`\operatorname{re}(x^* A x)` over the unit vectors $`x` of $`V`. -/
theorem IsHermitian.eigenvalues₀_eq_iInf_iSup (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k =
      ⨅ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 ι) // finrank 𝕜 V = Fintype.card ι - k},
        ⨆ x : {x : EuclideanSpace 𝕜 ι // x ∈ (V : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
          RCLike.re (star (x : EuclideanSpace 𝕜 ι).ofLp ⬝ᵥ A *ᵥ (x : EuclideanSpace 𝕜 ι).ofLp) := by
  rw [hA.eigenvalues₀_eq_eigenvalues,
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_iInf_iSup_re_inner]
  simp_rw [re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]

end Matrix
