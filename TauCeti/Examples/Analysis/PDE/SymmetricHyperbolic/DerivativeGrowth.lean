/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option doc.verso true

/-!
# Growth of the spatial derivative for $`\partial_t u - x \partial_x u = 0`

An example showing that bounds on higher derivatives of solutions must depend on the derivatives of
the coefficients. For the scalar system $`\partial_t u - x \partial_x u = 0` ($`A^0 = 1`,
$`A^1(t, x) = -x`, $`B = 0`, so $`\sup |\partial_x A^1| = 1`) and $`u_0` of class $`C^1`,
$`u(t, x) = u_0(x e^t)` is a classical solution, and its spatial derivative at $`x = 0` is
$`\partial_x u(t, 0) = e^t u_0'(0)`: it grows at the rate $`1`, although the coefficient vanishes at
$`x = 0`.

The coefficient $`-x` used here is unbounded, unlike a bounded cut-off of it. It agrees with any
such cut-off near $`x = 0`, which is where the growth is computed.
-/

public section

open Set

namespace TauCeti.SymmetricHyperbolic.Examples

/-- The scalar system $`\partial_t u - x \partial_x u = 0`. -/
noncomputable def dilationSystem : LinearSystem 1 1 :=
  ⟨fun _ _ ↦ 1, fun _ _ x ↦ (-x 0) • 1, fun _ _ ↦ 0⟩

/-- For `u₀` of class `C¹`, `u(t, x) = u₀(x eᵗ)` solves `∂ₜu − x ∂ₓu = 0` classically, and
`∂ₓu(t, 0) = eᵗ u₀'(0)`. -/
example (T : ℝ) (u₀ : ℝ → Fin 1 → ℝ) (hu₀ : ContDiff ℝ 1 u₀) (t : ℝ) :
    dilationSystem.IsClassicalSolution 0 T (fun t x ↦ u₀ (x 0 * Real.exp t)) ∧
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ u₀ (x 0 * Real.exp t)) 0
          (EuclideanSpace.single 0 1) = Real.exp t • deriv u₀ 0 := by
  have hx (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ u₀ (y 0 * Real.exp t))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv u₀ (x 0 * Real.exp t))).comp
          (Real.exp t • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := by
    have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * Real.exp t)
        (Real.exp t • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.mul_const _
    exact (hu₀.differentiable one_ne_zero _).hasDerivAt.hasFDerivAt.comp x hin
  refine ⟨(LinearSystem.isClassicalSolution_iff _ _ _ _).mpr ⟨?_, fun t _ x ↦ ?_⟩, ?_⟩
  · have h0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
    exact (hu₀.comp (h0.mul (Real.contDiff_exp.comp contDiff_fst))).contDiffOn
  · have hd := (hu₀.differentiable one_ne_zero (x 0 * Real.exp t)).hasDerivAt
    have hin : HasDerivAt (fun s ↦ x 0 * Real.exp s) (x 0 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul _
    have ht : HasDerivAt (fun s ↦ u₀ (x 0 * Real.exp s))
        ((x 0 * Real.exp t) • deriv u₀ (x 0 * Real.exp t)) t :=
      hd.scomp t hin
    rw [LinearSystem.apply_def, ht.deriv, (hx t x).fderiv]
    ext i
    simp [dilationSystem, Matrix.neg_mulVec, Matrix.smul_mulVec]
    ring
  · rw [(hx t 0).fderiv]
    simp

end TauCeti.SymmetricHyperbolic.Examples
