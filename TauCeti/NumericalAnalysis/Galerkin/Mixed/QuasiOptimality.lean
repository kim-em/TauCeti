/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.HausdorffDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-optimality of mixed Galerkin methods

Over real or complex scalars, the error of a mixed Galerkin approximation on a reflexive
velocity subspace is bounded by best approximation from the velocity and pressure subspaces.
Uniform inf-sup constants give an error constant independent of these subspaces.

## Main results

* {forward}`TauCeti.norm_sub_add_norm_sub_le_infDist`: with inf-sup constants
  $`\alpha_h, \beta_h > 0` and reflexive $`V_h`, the error $`\|u - u_h\| + \|p - p_h\|` is bounded
  by explicit multiples of $`\operatorname{infDist}(u, V_h)` and $`\operatorname{infDist}(p, Q_h)`.
* {forward}`ContinuousLinearMap.exists_mixed_quasi_optimal_constant`: *uniform quasi-optimality*.
  For constants $`\alpha_0, \beta_0 > 0` there is $`C` with
  $`\|u - u_h\| + \|p - p_h\| \le C \left(\operatorname{infDist}(u, V_h) + \operatorname{infDist}(p, Q_h)\right)`
  for all reflexive (for instance finite-dimensional) $`V_h` and all $`Q_h` with inf-sup constants
  $`\alpha_0` and $`\beta_0`.

## References

* The proof strategy follows
  {forward (full := ContinuousLinearMap.exists_mixed_quasi_optimal_constant)}`exists_mixed_quasi_optimal_constant`
  in B. Braams, [bjbraams/lean-NASC](https://github.com/bjbraams/lean-NASC), the file
  NASC/Galerkin/VariationalAndMixed.lean, {url}`https://github.com/bjbraams/lean-NASC`, here built
  on Tau Ceti's error bounds and constraint correction.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemmas 50.2 and 50.3 and Corollary 50.5.
* D. Boffi, F. Brezzi and M. Fortin, _Mixed Finite Element Methods and Applications_,
  Springer, 2013, §5.2.
-/

public section

open Function Metric NormedSpace TauCeti

section QuasiOptimality

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V}
  {Qh : Submodule 𝕜 Q} {f : StrongDual 𝕜 V} {g : StrongDual 𝕜 Q} {u uh : V} {p ph : Q}

namespace TauCeti

/-- *Quasi-optimality of mixed Galerkin approximation.* Let $`V_h` be reflexive (for instance
finite-dimensional), let $`a` satisfy the inf-sup condition with constant $`\alpha_h > 0` on the
discrete kernel $`K_h` and $`b` the discrete inf-sup condition with constant $`\beta_h > 0` on
$`V_h \times Q_h`. If $`(u, p)` solves the saddle-point problem and {lean}`(uh, ph)` the discrete
problem with the same data, then
$`\|u - u_h\| + \|p - p_h\| \le \left(1 + \frac{\|A\|}{\alpha_h}\right) \left(1 + \frac{\|A\|}{\beta_h}\right) \left(1 + \frac{\|B\|}{\beta_h}\right) \operatorname{infDist}(u, V_h) + \left(1 + \frac{\|B\|}{\alpha_h} + \frac{\|B\|}{\beta_h} + \frac{\|B\|}{\alpha_h} \cdot \frac{\|A\|}{\beta_h}\right) \operatorname{infDist}(p, Q_h)`.
Ern–Guermond II, Lemmas 50.2 and 50.3. -/
theorem norm_sub_add_norm_sub_le_infDist (hVh : Surjective (inclusionInDoubleDual 𝕜 Vh))
    {αh βh : ℝ} (hαh : 0 < αh) (hβh : 0 < βh)
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph) :
    ‖u - uh‖ + ‖p - ph‖ ≤
      (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * (1 + ‖B‖ / βh) * infDist u (Vh : Set V) +
        (1 + ‖B‖ / αh + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh) * infDist p (Qh : Set Q) := by
  set cp := 1 + ‖B‖ / αh + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh
  -- The error bounds against a corrected `vh` of each `wh ∈ V_h`, and against each `qh ∈ Q_h`.
  have key (wh : V) (hwh : wh ∈ Vh) (qh : Q) (hqh : qh ∈ Qh) : ‖u - uh‖ + ‖p - ph‖ ≤
      (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * (1 + ‖B‖ / βh) * ‖u - wh‖ + cp * ‖p - qh‖ := by
    obtain ⟨vh, hvh, hZ, hvn⟩ := exists_mem_discreteConstraint_norm_sub_le B hVh hβh hB u hwh
    obtain ⟨h₁, h₂⟩ := norm_sub_le_of_isDiscreteMixedSolution hαh hβh hA hB hu huh hvh hZ hqh
    calc ‖u - uh‖ + ‖p - ph‖
        ≤ (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * ‖u - vh‖ + cp * ‖p - qh‖ := by
          linear_combination h₁ + h₂
      _ ≤ (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * ((1 + ‖B‖ / βh) * ‖u - wh‖) + cp * ‖p - qh‖ := by
          gcongr
      _ = _ := by ring
  have hstep (qh : Q) (hqh : qh ∈ Qh) : ‖u - uh‖ + ‖p - ph‖ ≤
      (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * (1 + ‖B‖ / βh) * infDist u (Vh : Set V) +
        cp * ‖p - qh‖ := by
    rw [← sub_le_iff_le_add]
    refine le_mul_infDist ⟨0, Vh.zero_mem⟩ fun wh hwh ↦ ?_
    rw [sub_le_iff_le_add, dist_eq_norm]
    exact key wh hwh qh hqh
  rw [← sub_le_iff_le_add']
  refine le_mul_infDist ⟨0, Qh.zero_mem⟩ fun qh hqh ↦ ?_
  rw [sub_le_iff_le_add', dist_eq_norm]
  exact hstep qh hqh

end TauCeti

namespace ContinuousLinearMap

variable (A B) in
/-- *Quasi-optimality under uniform inf-sup constants.* For constants $`\alpha_0, \beta_0 > 0` there
is $`C \ge 0` such that for every reflexive (for instance finite-dimensional) $`V_h` and every
$`Q_h` on which $`a` satisfies the inf-sup condition with constant {lean}`α₀` on the discrete kernel
and $`b` the discrete inf-sup condition with constant {lean}`β₀`, the Galerkin approximation
$`(u_h, p_h)` of a solution $`(u, p)` satisfies
$`\|u - u_h\| + \|p - p_h\| \le C \left(\operatorname{infDist}(u, V_h) + \operatorname{infDist}(p, Q_h)\right)`.
Ern–Guermond II, Corollary 50.5. -/
theorem exists_mixed_quasi_optimal_constant {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ C ≥ (0 : ℝ), ∀ (Vh : Submodule 𝕜 V) (Qh : Submodule 𝕜 Q),
      Surjective (inclusionInDoubleDual 𝕜 Vh) →
      (∀ v : discreteKernel B Vh Qh,
        α₀ * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖) →
      (∀ q : Qh, β₀ * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) →
      ∀ {f g u uh p ph}, IsMixedSolution A B f g u p →
        IsDiscreteMixedSolution A B Vh Qh f g uh ph →
        ‖u - uh‖ + ‖p - ph‖ ≤ C * (infDist u (Vh : Set V) + infDist p (Qh : Set Q)) := by
  set cu := (1 + ‖A‖ / α₀) * (1 + ‖A‖ / β₀) * (1 + ‖B‖ / β₀)
  set cp := 1 + ‖B‖ / α₀ + ‖B‖ / β₀ + ‖B‖ / α₀ * ‖A‖ / β₀
  refine ⟨cu + cp, by positivity, fun Vh Qh hVh hA hB f g u uh p ph hu huh ↦ ?_⟩
  have hdU : 0 ≤ infDist u (Vh : Set V) := infDist_nonneg
  have hdP : 0 ≤ infDist p (Qh : Set Q) := infDist_nonneg
  calc ‖u - uh‖ + ‖p - ph‖ ≤ cu * infDist u (Vh : Set V) + cp * infDist p (Qh : Set Q) :=
        norm_sub_add_norm_sub_le_infDist hVh hα₀ hβ₀ hA hB hu huh
    _ ≤ (cu + cp) * (infDist u (Vh : Set V) + infDist p (Qh : Set Q)) := by
        rw [mul_add (cu + cp)]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hdU)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hdP)

end ContinuousLinearMap

end QuasiOptimality
