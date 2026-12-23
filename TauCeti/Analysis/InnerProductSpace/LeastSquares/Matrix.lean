/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Least-squares solutions of matrix equations

For a matrix $`A`, an element of {name}`Matrix` $`m`, $`n`, $`\Bbbk` over $`\mathbb{R}` or
$`\mathbb{C}` and a right-hand side $`b`, a least-squares solution of $`A x \approx b` is a
least-squares solution for the linear map {name}`Matrix.toEuclideanLin` applied to $`A` in the sense
of {name}`LinearMap.IsLeastSquares`: $`x` minimizes the Euclidean residual $`\|b - A x\|`. This file
translates the characterizations of {name}`LinearMap.IsLeastSquares` into matrix terms.

## Main results

* {forward}`Matrix.isLeastSquares_toEuclideanLin_tfae`: $`x` is a least-squares solution if and only
  if it solves the normal equations $`A^H A x = A^H b`, if and only if the residual $`b - A x` is
  orthogonal to the range of $`A`, if and only if $`A x` is the orthogonal projection of $`b` onto
  the range of $`A`.
* {forward}`Matrix.exists_isLeastSquares_toEuclideanLin`: a least-squares solution exists, all of
  them have the same fitted value $`A x`, and the solution is unique exactly when $`A` has full
  column rank.

## References

* Å. Björck, _Numerical Methods for Least Squares Problems_, 2nd ed., SIAM, 2024,
  Theorem 1.1.8, p. 7.
* J. Stoer and R. Bulirsch, _Introduction to Numerical Analysis_, 3rd ed., Springer, 2002,
  Theorem (4.8.1.3), p. 233.
* L. N. Trefethen and D. Bau, _Numerical Linear Algebra_, SIAM, 1997, Theorem 11.1, p. 80.
-/

public section

namespace Matrix

open LinearMap

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- *Characterizations of least-squares solutions.* For a matrix {lean}`A` over $`\mathbb{R}` or
$`\mathbb{C}`, the following are equivalent: {lean}`x` minimizes $`\|b - A x\|`; {lean}`x` solves
the normal equations $`A^H A x = A^H b`; the residual $`b - A x` is orthogonal to every vector
$`A y`; and $`A x` is the orthogonal projection of {lean}`b` onto the range of {lean}`A`. -/
theorem isLeastSquares_toEuclideanLin_tfae [DecidableEq m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    List.TFAE
      [(toEuclideanLin A).IsLeastSquares b x,
        toEuclideanLin (Aᴴ * A) x = toEuclideanLin Aᴴ b,
        ∀ y, inner 𝕜 (toEuclideanLin A y) (b - toEuclideanLin A x) = 0,
        toEuclideanLin A x = (range (toEuclideanLin A)).starProjection b] := by
  tfae_have 1 ↔ 2 := by
    rw [isLeastSquares_iff_adjoint_apply, toEuclideanLin_conjTranspose_mul,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply]
  tfae_have 1 ↔ 3 := by
    rw [isLeastSquares_iff_sub_mem_orthogonal_range, Submodule.mem_orthogonal]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  tfae_have 1 ↔ 4 := isLeastSquares_iff_apply_eq_starProjection
  tfae_finish

/-- *Existence and uniqueness of least-squares solutions.* For a matrix {lean}`A` over $`\mathbb{R}`
or $`\mathbb{C}` and every right-hand side {lean}`b`, a least-squares solution exists, all
least-squares solutions have the same fitted value $`A x`, and the least-squares solution is unique
if and only if {lean}`A` has full column rank. -/
theorem exists_isLeastSquares_toEuclideanLin (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    (∃ x, (toEuclideanLin A).IsLeastSquares b x) ∧
      (∀ x y, (toEuclideanLin A).IsLeastSquares b x → (toEuclideanLin A).IsLeastSquares b y →
        toEuclideanLin A x = toEuclideanLin A y) ∧
      ((∀ x y, (toEuclideanLin A).IsLeastSquares b x →
          (toEuclideanLin A).IsLeastSquares b y → x = y) ↔
        A.rank = Fintype.card n) := by
  obtain ⟨x₀, hx₀⟩ := (toEuclideanLin A).exists_isLeastSquares b
  refine ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ hx.apply_eq hy, ?_⟩
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff,
    ← existsUnique_isLeastSquares_iff_injective (toEuclideanLin A) b]
  exact ⟨fun h ↦ ⟨x₀, hx₀, fun y hy ↦ h y x₀ hy hx₀⟩,
    fun ⟨_, _, h⟩ x y hx hy ↦ (h x hx).trans (h y hy).symm⟩

end Matrix
