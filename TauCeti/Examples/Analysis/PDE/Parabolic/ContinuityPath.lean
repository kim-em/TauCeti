/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.SeparatedSolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave
import scripts.DocRoles

set_option doc.verso true

/-!
# Separated solutions along the method-of-continuity path from $`\Delta` to $`2 \Delta`

The Cauchy problem $`\partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u = f`, $`u(\cdot, 0) = g` on
$`\mathbb{R}^n \times [0, T]` is solved in $`C_b^{2+\alpha,1+\alpha/2}` by the method of continuity,
starting from the heat operator $`\partial_t - \Delta`
({name}`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE`). This file follows the simplest
such path, the scalar coefficients $`a = \theta I`, $`1 \le \theta \le 2`, from the heat operator to
$`\partial_t - 2 \Delta`, on explicit solutions.

The solutions are separated maps $`(x, t) \mapsto \exp(-\mu t) g(x)`: when $`\theta \Delta g = -\mu g`, the solution of
$`\partial_t u - \theta \Delta u = 0`, $`u(\cdot, 0) = g` is the separated map
({name}`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE_symm_zero_eq_separatedMap`), whose
norm is bounded through $`\max (1, \mu)` alone
({name}`TauCeti.ParabolicC2HolderSpace.norm_separatedMap_le`).

For the plane wave $`g = \cos \langle \xi, \cdot \rangle`, with $`\Delta g = -\|\xi\|^2 g`, this gives the solutions
$`u_\theta(x, t) = \exp(-\theta \|\xi\|^2 t) \cos \langle \xi, x \rangle` of $`\partial_t u - \theta \Delta u = 0`, $`u(\cdot, 0) = \cos \langle \xi, \cdot \rangle`, along the
whole path $`1 \le \theta \le 2`, and their norms are bounded uniformly in $`\theta` (in the
namespace {name}`TauCeti.Examples.ParabolicContinuityPath`,
{forward (full := TauCeti.Examples.ParabolicContinuityPath.exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le)}`exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le`).
On the line with $`\xi = 1` these are $`e^{-\theta t} \cos x`, and at $`\theta = 2` the solution of
$`\partial_t u - 2 \partial_x^2 u = 0`, $`u(\cdot, 0) = \cos`, is $`e^{-2t} \cos x`. A uniform bound along the path is
what the a priori estimate of the method of continuity provides
({name}`TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanInitialDataCLE_symm_le`); here it is
computed directly on the solutions.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004,
  Corollary 4.2.10 (the Cauchy problem in parabolic Hölder spaces by the method of continuity).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.2 (the method of continuity).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicContinuityPath

open Set Real ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal RealInnerProductSpace Laplacian

variable {α T : ℝ≥0} {hT : (0 : ℝ) < T}

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The plane waves along the method-of-continuity path.* Let $`\xi \in \mathbb{R}^n` and let
$`g \in C_b^{2,\alpha}(\mathbb{R}^n)` be the plane wave $`\cos \langle \xi, \cdot \rangle`. Along the path of coefficients
$`a = \theta I`, $`1 \le \theta \le 2`, from the heat operator $`\partial_t - \Delta` to $`\partial_t - 2 \Delta`, the solution
of $`\partial_t u - \theta \Delta u = 0`, $`u(\cdot, 0) = g` is $`\exp(-\theta \|\xi\|^2 t) \cos \langle \xi, x \rangle`, and the norms of these
solutions in $`C_b^{2+\alpha,1+\alpha/2}(\mathbb{R}^n \times [0, T])` are bounded by one constant.
-/
theorem exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le (hα₀ : 0 < α)
    (hα₁ : α < 1) (ξ : EuclideanSpace ℝ ι) {g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ}
    (hg : ⇑g = fun x ↦ cos ⟪ξ, x⟫) :
    ∃ C : ℝ, ∀ (θ : ℝ) (hθ : θ ∈ Icc (1 : ℝ) 2),
      (∀ p : slab (E := EuclideanSpace ℝ ι) 0 T,
        (euclideanInitialDataCLE hα₀ hα₁ hT
            (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
            (exists_pos_forall_mul_norm_sq_le_smul_one (one_pos.trans_le hθ.1))).symm (0, g) p =
          exp (-(θ * ‖ξ‖ ^ 2) * (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) *
            cos ⟪ξ, (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space⟫) ∧
      ‖(euclideanInitialDataCLE hα₀ hα₁ hT
          (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
          (exists_pos_forall_mul_norm_sq_le_smul_one (one_pos.trans_le hθ.1))).symm (0, g)‖ ≤
        C := by
  refine ⟨122472 * max 1 (2 * ‖ξ‖ ^ 2) ^ 2 * ‖g‖, fun θ hθ ↦ ?_⟩
  -- The plane wave is an eigenfunction: `θ Δg = -(θ ‖ξ‖²) g`.
  have hΔ : ∀ x, θ * Δ (⇑g) x = -(θ * ‖ξ‖ ^ 2) * g x := fun x ↦ by
    rw [hg, laplacian_cos_inner]
    ring
  rw [euclideanInitialDataCLE_symm_zero_eq_separatedMap hα₀ hα₁ (one_pos.trans_le hθ.1) hΔ]
  refine ⟨fun p ↦ by rw [separatedMap_apply, hg], ?_⟩
  have hμ : 0 ≤ θ * ‖ξ‖ ^ 2 := mul_nonneg (zero_le_one.trans hθ.1) (sq_nonneg _)
  refine (norm_separatedMap_le hα₁.le hμ g).trans ?_
  gcongr
  exact hθ.2

end Euclidean

end TauCeti.Examples.ParabolicContinuityPath
