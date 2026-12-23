/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import scripts.DocRoles

set_option doc.verso true

/-!
# The Prager–Synge identity

Let $`u \in H^1_0(\Omega)` be the weak solution of $`-\Delta u = f` with $`f \in L^2(\Omega)`. A
flux $`\sigma \in L^2(\Omega)^d` is _equilibrated_ if $`\operatorname{div}(\sigma) = f` in the weak
sense on $`H^1_0(\Omega)`: $`\langle \sigma, \nabla v \rangle = -\langle f, v \rangle` for every
$`v \in H^1_0(\Omega)`. For every equilibrated flux $`\sigma` and every $`u_h \in H^1_0(\Omega)`,
the Prager–Synge identity

$`\|\nabla u - \nabla u_h\|^2 + \|\nabla u + \sigma\|^2 = \|\nabla u_h + \sigma\|^2`

holds, because $`\nabla u + \sigma` is orthogonal to the gradients of $`H^1_0(\Omega)`. Hence
$`\|\nabla u_h + \sigma\|` is a guaranteed upper bound for the energy error
$`\|\nabla u - \nabla u_h\|`, and since $`\sigma = -\nabla u` is equilibrated by the weak equation,
the energy error is the least of these bounds.

## Main results

* {forward}`TauCeti.PDE.norm_sub_sq_add_norm_add_sq_eq_of_equilibrated`: the Prager–Synge identity.
* {forward}`TauCeti.PDE.norm_gradient_sub_le_of_equilibrated`: the guaranteed upper bound
  $`\|\nabla u - \nabla u_h\| \le \|\nabla u_h + \sigma\|`.
* {forward}`TauCeti.PDE.isLeast_norm_gradient_add_of_equilibrated`: the energy error is the least
  value of $`\|\nabla u_h + \sigma\|` over the equilibrated fluxes $`\sigma`.

## References

* R. Verfürth, _A Posteriori Error Estimation Techniques for Finite Element Methods_, Oxford
  University Press, 2013, Proposition 1.40, p. 48.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Exercise 52.6, p. 404.
-/

public section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- *The Prager–Synge identity.* Let $`u \in H^1_0(\Omega)` be the weak solution of $`-\Delta u = f`
and let {lean}`σ` be an $`L^2` flux with $`\operatorname{div}(\sigma) = f` in the weak sense,
$`\langle \sigma, \nabla v \rangle = -\langle f, v \rangle` for every $`v \in H^1_0(\Omega)`. Then
$`\|\nabla u - \nabla u_h\|^2 + \|\nabla u + \sigma\|^2 = \|\nabla u_h + \sigma\|^2` for every
$`u_h \in H^1_0(\Omega)`. -/
theorem norm_sub_sq_add_norm_add_sq_eq_of_equilibrated {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (uh : W1p0 mu Omega 2) (σ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (hdiv : ∀ v : W1p0 mu Omega 2,
      ⟪σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = -⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ) :
    ‖W1p.gradient (u : W1p mu Omega 2) - W1p.gradient (uh : W1p mu Omega 2)‖ ^ 2 +
        ‖W1p.gradient (u : W1p mu Omega 2) + σ‖ ^ 2 =
      ‖W1p.gradient (uh : W1p mu Omega 2) + σ‖ ^ 2 := by
  set gu := W1p.gradient (u : W1p mu Omega 2)
  set guh := W1p.gradient (uh : W1p mu Omega 2)
  -- The weak equation and the equilibration give `⟪∇u + σ, ∇v⟫ = 0` for `v = u_h` and `v = u`.
  have hweak (v : W1p0 mu Omega 2) : ⟪gu + σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = 0 := by
    rw [inner_add_left, hu.inner_gradient_eq v, hdiv v, add_neg_cancel]
  have horth : ⟪gu + σ, guh - gu⟫_ℝ = 0 := by
    rw [inner_sub_right, hweak uh, hweak u, sub_zero]
  calc ‖gu - guh‖ ^ 2 + ‖gu + σ‖ ^ 2 = ‖gu + σ‖ ^ 2 + ‖guh - gu‖ ^ 2 := by
        rw [norm_sub_rev, add_comm]
    _ = ‖(gu + σ) + (guh - gu)‖ ^ 2 := by
        simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_real horth).symm
    _ = ‖guh + σ‖ ^ 2 := by congr 2; abel

/-- *Guaranteed upper bound.* For the weak solution {lean}`u` of $`-\Delta u = f`, every
equilibrated flux {lean}`σ` and every $`u_h \in H^1_0(\Omega)`, the energy error is at most
$`\|\nabla u_h + \sigma\|`. -/
theorem norm_gradient_sub_le_of_equilibrated {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (uh : W1p0 mu Omega 2) (σ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (hdiv : ∀ v : W1p0 mu Omega 2,
      ⟪σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = -⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ) :
    ‖W1p.gradient (u : W1p mu Omega 2) - W1p.gradient (uh : W1p mu Omega 2)‖ ≤
      ‖W1p.gradient (uh : W1p mu Omega 2) + σ‖ := by
  have h := norm_sub_sq_add_norm_add_sq_eq_of_equilibrated uh σ hu hdiv
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp
    (h ▸ le_add_of_nonneg_right (sq_nonneg _))

/-- *The energy error is the least equilibrated bound.* For the weak solution {lean}`u` of
$`-\Delta u = f` and every $`u_h \in H^1_0(\Omega)`, the energy error $`\|\nabla u - \nabla u_h\|`
is the least value of $`\|\nabla u_h + \sigma\|` over the fluxes $`\sigma` with
$`\operatorname{div}(\sigma) = f` in the weak sense; it is attained at $`\sigma = -\nabla u`. -/
theorem isLeast_norm_gradient_add_of_equilibrated {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (uh : W1p0 mu Omega 2)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    IsLeast {r | ∃ σ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega),
        (∀ v : W1p0 mu Omega 2,
          ⟪σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = -⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
        r = ‖W1p.gradient (uh : W1p mu Omega 2) + σ‖}
      ‖W1p.gradient (u : W1p mu Omega 2) - W1p.gradient (uh : W1p mu Omega 2)‖ := by
  refine ⟨⟨-W1p.gradient (u : W1p mu Omega 2), fun v ↦ ?_, ?_⟩, ?_⟩
  · rw [inner_neg_left, hu.inner_gradient_eq v]
  · rw [norm_sub_rev, sub_eq_add_neg]
  · rintro _ ⟨σ, hσ, rfl⟩
    exact norm_gradient_sub_le_of_equilibrated uh σ hu hσ

end PDE

end TauCeti
