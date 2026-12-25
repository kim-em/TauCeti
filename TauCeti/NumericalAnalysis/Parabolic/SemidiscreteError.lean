/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
public import TauCeti.NumericalAnalysis.Parabolic.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Error of the spatially semidiscrete Galerkin method

Let $`u` be a strong solution of the abstract parabolic problem
$`\langle \iota(u'), \iota(v) \rangle + a(u, v) = \langle f, \iota(v) \rangle` on nonnegative time
({name}`TauCeti.PDE.IsStrongSolution`), and $`\operatorname{uh}` the semidiscrete solution in a
finite-dimensional trial space $`S` ({name}`TauCeti.PDE.IsSemidiscreteSolution`). With
$`\operatorname{Ru}(t)` and $`\operatorname{Rdu}(t)` the Ritz projections of $`u(t)` and $`u'(t)`
onto $`S`, the error is bounded by the initial error against the Ritz projection, the Ritz defect at
time $`t` and the integrated Ritz defect of $`u'`:

$`\|\iota(\operatorname{uh}(t) - u(t))\| \le \|\iota(\operatorname{uh}(0) - \operatorname{Ru}(0))\| + \|\iota(\operatorname{Ru}(t) - u(t))\| + \int_0^t \|\iota(\operatorname{Rdu} - u')\|`

({forward}`TauCeti.semidiscrete_error_le`). If moreover
$`\lambda \|\iota(\chi)\|^2 \le a(\chi, \chi)` on $`S`, the initial term carries the factor
$`e^{-\lambda t}` and the integrand $`e^{-\lambda(t - s)}`
({forward}`TauCeti.semidiscrete_error_le_exp`). The form $`a` is not assumed symmetric. These bounds
reduce the error of the evolution problem to approximation properties of the Ritz projection.

## Main results

* {forward}`TauCeti.PDE.IsStrongSolution.isSemidiscreteSolution_of_isRitzProjection`: the Ritz
  projection of a strong solution solves the semidiscrete problem with forcing
  $`f + \iota(\operatorname{Rdu} - u')`.
* {forward}`TauCeti.semidiscrete_error_le_exp`, {forward}`TauCeti.semidiscrete_error_le`: the error
  bounds.

## Proof route

The error is split as $`\operatorname{uh} - u = \theta + (\operatorname{Ru} - u)` with
$`\theta = \operatorname{uh} - \operatorname{Ru}`. The Ritz projection is a continuous linear map
({name}`TauCeti.exists_continuousLinearMap_isRitzProjection`), so $`\operatorname{Ru}` is
differentiable with derivative $`\operatorname{Rdu}`
({name}`TauCeti.hasDerivWithinAt_of_isRitzProjection`), and Galerkin orthogonality
$`a(\operatorname{Ru} - u, \chi) = 0` makes $`\theta` a semidiscrete solution with forcing
$`-\iota(\operatorname{Rdu} - u')`. The stability bound of the semidiscrete problem,
{name}`TauCeti.PDE.IsSemidiscreteSolution.enorm_le_exp_mul_add_lintegral`, bounds $`\theta`.

All bounds are in $`\mathbb{R}\ge0\infty`, with lower Lebesgue integrals, so they need no
integrability or measurability of the Ritz defect.

## References

* V. Thomée, _Galerkin Finite Element Methods for Parabolic Problems_, 2nd ed., Springer, 2006:
  the proof of Theorem 1.2, (1.23)–(1.29), pp. 8–9, and (1.30)–(1.31), pp. 9–10, for the decay.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace PDE

variable {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}

/-- The Ritz projections {lean}`Ru` of a strong solution {lean}`u` solve the semidiscrete problem
with forcing $`f + \iota(\operatorname{Rdu} - u')`, where $`\operatorname{Rdu}(t)` is the Ritz
projection of $`u'(t)`. -/
theorem IsStrongSolution.isSemidiscreteSolution_of_isRitzProjection [FiniteDimensional ℝ S]
    {u Ru Rdu : ℝ → V} (hu : IsStrongSolution ι A f (Ici 0) u)
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) :
    IsSemidiscreteSolution ι A S (fun t ↦ f t + ι (Rdu t - derivWithin u (Ici 0) t)) Ru := by
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt Ru (Rdu t) (Ici 0) t :=
    hasDerivWithinAt_of_isRitzProjection hnd hR (hu.differentiableOn t ht).hasDerivWithinAt
      (hRd t ht) ht
  refine ⟨fun t ht ↦ (hR t ht).mem, fun t ht ↦ (hd t ht).differentiableWithinAt, ?_⟩
  intro t ht v hv
  rw [(hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), (hR t ht).apply_eq v hv, map_sub,
    inner_add_left, inner_sub_left, ← hu.equation t ht v]
  ring
end PDE

open PDE

variable {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}
  {u uh Ru Rdu : ℝ → V}

/-- *Semidiscrete error bound with decay.* Let $`a` be nondegenerate on the finite-dimensional trial
space {lean}`S`, with $`\lambda \|\iota(\chi)\|^2 \le a(\chi, \chi)` there. For a strong solution
{lean}`u`, a semidiscrete solution {lean}`uh`, and Ritz projections {lean}`Ru t` of {lean}`u t` and
{lean}`Rdu t` of $`u'(t)`, the error {lean}`‖ι (uh t - u t)‖` is at most
$`e^{-\lambda t} \|\iota(\operatorname{uh}(0) - \operatorname{Ru}(0))\| + \|\iota(\operatorname{Ru}(t) - u(t))\| + \int_0^t e^{-\lambda(t - s)} \|\iota(\operatorname{Rdu} - u')\|`.
-/
theorem semidiscrete_error_le_exp [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {lam : ℝ}
    (hlam : ∀ χ ∈ S, lam * ‖ι χ‖ ^ 2 ≤ A χ χ) (hu : IsStrongSolution ι A f (Ici 0) u)
    (huh : IsSemidiscreteSolution ι A S f uh)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖ι (uh t - u t)‖ₑ ≤ ENNReal.ofReal (Real.exp (-lam * t)) * ‖ι (uh 0 - Ru 0)‖ₑ +
      ‖ι (Ru t - u t)‖ₑ + ∫⁻ s in Icc 0 t,
        ENNReal.ofReal (Real.exp (-lam * (t - s))) * ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ := by
  -- `θ = uh - Ru` solves the semidiscrete problem with forcing `-ι (Rdu - u')`.
  have hθ := huh.sub (hu.isSemidiscreteSolution_of_isRitzProjection hnd hR hRd)
  have h := hθ.enorm_le_exp_mul_add_lintegral hlam ht
  simp only [Pi.sub_apply, sub_add_cancel_left, eNorm_neg] at h
  calc ‖ι (uh t - u t)‖ₑ = ‖ι (uh t - Ru t) + ι (Ru t - u t)‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (uh t - Ru t)‖ₑ + ‖ι (Ru t - u t)‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
        rw [add_right_comm]
        gcongr

/-- *Semidiscrete error bound.* Let $`a` be nondegenerate and nonnegative on the finite-dimensional
trial space {lean}`S`. For a strong solution {lean}`u`, a semidiscrete solution {lean}`uh`, and Ritz
projections {lean}`Ru t` of {lean}`u t` and {lean}`Rdu t` of $`u'(t)`,
$`\|\iota(\operatorname{uh}(t) - u(t))\| \le \|\iota(\operatorname{uh}(0) - \operatorname{Ru}(0))\| + \|\iota(\operatorname{Ru}(t) - u(t))\| + \int_0^t \|\iota(\operatorname{Rdu} - u')\|`.
Both hypotheses on $`a` hold when $`a(\chi, \chi) > 0` for $`\chi \in S \setminus \{0\}`. -/
theorem semidiscrete_error_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) (hnn : ∀ χ ∈ S, 0 ≤ A χ χ)
    (hu : IsStrongSolution ι A f (Ici 0) u) (huh : IsSemidiscreteSolution ι A S f uh)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖ι (uh t - u t)‖ₑ ≤ ‖ι (uh 0 - Ru 0)‖ₑ + ‖ι (Ru t - u t)‖ₑ +
      ∫⁻ s in Icc 0 t, ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ := by
  simpa using semidiscrete_error_le_exp (lam := 0) hnd (by simpa using hnn) hu huh hR hRd ht

end TauCeti
