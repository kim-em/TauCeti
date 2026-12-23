/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Pairwise
import scripts.DocRoles

set_option doc.verso true

/-!
# The pairwise $`\pi / 2` Davis–Kahan $`\sin \Theta` theorem

Let $`A` and $`B` be symmetric operators on a finite-dimensional inner product space $`E`, let $`U`
be invariant under $`A` and $`V` invariant under $`B`. If every eigenvalue of $`A` on $`U` is at
distance at least $`\delta` from every eigenvalue of $`B` on $`V^\perp`, with no ordering or
interval structure assumed, then the directed sine map $`P_{V^\perp} P_U` from $`U` towards $`V`
satisfies

  $`\delta N(P_{V^\perp} P_U) \le (\pi / 2) N(B - A)`

for every unitarily invariant seminorm $`N`. Compared with the interval/exterior form in
{module}`TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Basic`, which has
constant $`1`, the hypothesis is weaker and the constant is the sharp one of Bhatia, Davis and
McIntosh.

The map $`Y = P_{V^\perp} P_U` takes values in the $`B`-invariant subspace $`V^\perp`, vanishes on
$`U^\perp`, and solves $`B Y - Y A = P_{V^\perp} (B - A) P_U`. The pairwise Sylvester bound on
invariant subspaces gives
$`\delta N(Y) \le (\pi / 2) N(P_{V^\perp} (B - A) P_U) \le (\pi / 2) N(B - A)`.

## Main results

In the namespace {name}`TauCeti.UnitarilyInvariantSeminorm`:

* {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub)}`mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub`:
  the pairwise perturbation $`\sin \Theta` theorem
  $`\delta N(P_{V^\perp} P_U) \le (\pi / 2) N(B - A)`.

In the namespace {name}`Submodule`:

* {forward (full := Submodule.mul_norm_sinThetaMap_le_pi_div_two_mul_norm_sub)}`mul_norm_sinThetaMap_le_pi_div_two_mul_norm_sub`:
  its operator-norm form for the directed sine map,
  $`\delta \|\sin \Theta(U, V)\| \le (\pi / 2) \|B - A\|`.

## References

* R. Bhatia, C. Davis, A. McIntosh, *Perturbation of spectral subspaces and solution of linear
  operator equations*, Linear Algebra Appl. *52/53* (1983), 45–67.
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997), §VII.3.
-/

public section

open Module
open scoped Real

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {δ : ℝ}

/-- *The pairwise $`\pi / 2` Davis–Kahan $`\sin \Theta` theorem.* Let {lean}`A` and {lean}`B` be
symmetric operators on a finite-dimensional inner product space, let {lean}`U` be invariant under
{lean}`A` and {lean}`V` invariant under {lean}`B`. If every eigenvalue of {lean}`A` on {lean}`U` is
at distance at least {lean}`δ` from every eigenvalue of {lean}`B` on {lean}`Vᗮ`, then the directed
sine map $`P_{V^\perp} P_U` from {lean}`U` towards {lean}`V` satisfies
$`\delta N(P_{V^\perp} P_U) \le (\pi / 2) N(B - A)` for every unitarily invariant seminorm
{lean}`N`. -/
theorem mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub
    (N : UnitarilyInvariantSeminorm 𝕜 E E) {A B : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : E →ₗ[𝕜] E).IsSymmetric) {U V : Submodule 𝕜 E} (hU : ∀ x ∈ U, A x ∈ U)
    (hV : ∀ x ∈ V, B x ∈ V)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) U (B : E →ₗ[𝕜] E) Vᗮ δ) :
    δ * N (Vᗮ.starProjection ∘L U.starProjection) ≤ π / 2 * N (B - A) :=
  calc δ * N (Vᗮ.starProjection ∘L U.starProjection)
      ≤ π / 2 * N (B.sylvester A (Vᗮ.starProjection ∘L U.starProjection)) :=
        N.mul_map_le_pi_div_two_mul_map_sylvester_apply_of_mem (S := Vᗮ) hB hA
          (fun _ hx ↦ hB.orthogonalComplement_mem_invtSubmodule (p := V) (fun y hy ↦ hV y hy) hx)
          hU h.symm (fun x ↦ Vᗮ.starProjection_apply_mem _)
          fun x hx ↦ by simp [U.starProjection_apply_eq_zero_iff.mpr hx]
    _ ≤ π / 2 * N (B - A) := by
        gcongr
        exact N.map_sylvester_starProjection_comp_starProjection_le hA hB hU hV

end TauCeti.UnitarilyInvariantSeminorm

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- *The pairwise $`\pi / 2` Davis–Kahan $`\sin \Theta` theorem in operator norm.* If every
eigenvalue of the symmetric operator {lean}`A` on its invariant subspace {lean}`U` is at distance at
least {lean}`δ` from every eigenvalue of the symmetric operator {lean}`B` on {lean}`Vᗮ`, where
{lean}`V` is invariant under {lean}`B`, then the directed sine map from {lean}`U` towards {lean}`V`
satisfies $`\delta \|\sin \Theta(U, V)\| \le (\pi / 2) \|B - A\|`. -/
theorem mul_norm_sinThetaMap_le_pi_div_two_mul_norm_sub (U V : Submodule 𝕜 E) {A B : E →L[𝕜] E}
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : E →ₗ[𝕜] E).IsSymmetric)
    (hU : ∀ x ∈ U, A x ∈ U) (hV : ∀ x ∈ V, B x ∈ V) {δ : ℝ}
    (h : Module.End.PointSpectraSeparated (A : E →ₗ[𝕜] E) U (B : E →ₗ[𝕜] E) Vᗮ δ) :
    δ * ‖U.sinThetaMap V‖ ≤ π / 2 * ‖B - A‖ := by
  have := (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E E)
    |>.mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub hA hB hU hV h
  simpa only [sinThetaMap_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, map_sub,
    LinearMap.toContinuousLinearMap_coe] using this

end Submodule
