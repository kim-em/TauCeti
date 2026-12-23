/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
import TauCeti.Geometry.Symplectic.Complex.AntilinearPart
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradient of $`|\alpha|^2` against the $`\bar\partial`-part of $`\nabla_a \alpha`

For a section $`\alpha` of a trivial Hermitian line with connection form $`a = i b`, the
differential of $`|\alpha|^2` is $`2 \operatorname{Re}(\overline{\alpha}\, \nabla_a \alpha)`, so
$`|\nabla |\alpha|^2| \le 2 |\alpha| |\nabla_a \alpha|`
({name}`TauCeti.SeibergWitten.norm_fderiv_norm_sq_le_mul_norm_covariantDeriv`). When
$`\nabla_a \alpha` is complex-linear for an orthogonal complex structure $`J`, the identity
$`|\nabla |\alpha|^2|^2 = 2 |\alpha|^2 |\nabla_a \alpha|^2` holds instead, with Hilbert–Schmidt
norms. This file proves a lower bound on $`|\nabla |\alpha|^2|^2` that keeps the factor $`2` and
pays for it with the $`J`-antilinear part $`\bar\partial_a \alpha`
({name}`TauCeti.SeibergWitten.covariantDBar`): for every $`\varepsilon > 0`,

$`2 |\alpha|^2 \left((1 - \varepsilon) |\nabla_a \alpha|^2 - (2 + 18 / \varepsilon) |\bar\partial_a \alpha|^2\right) \le |\nabla |\alpha|^2|^2`

({forward}`TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`). This is the
pointwise linear algebra {name}`TauCeti.AlmostComplexStructure.two_mul_norm_sq_mul_sub_le_sum_sq_re`
for $`L = \nabla_a \alpha` and $`a = \alpha` at one point, since $`\bar\partial_a \alpha` is the
complex-antilinear part of $`\nabla_a \alpha`
({name}`TauCeti.SeibergWitten.coe_covariantDBar_eq_complexAntilinearPart`).

The factor $`2` is what cancels the gradient term of $`\Delta \log |\alpha|^2`, so that
$`-\log |\alpha|^2` satisfies a screened inequality where $`|\alpha|` is bounded below; see
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.VacuumDecay`.

## Main results

* {forward}`TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`: the gradient of
  $`|\alpha|^2` against $`\bar\partial_a \alpha`.
-/

public section

open Complex InnerProductSpace
open scoped ComplexConjugate RealInnerProductSpace Gradient

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *The gradient of $`|\alpha|^2` against $`\bar\partial_a \alpha`.* For a section {lean}`α` of the
trivial line, differentiable at {lean}`x`, a connection form {lean}`b`, an orthogonal complex
structure {lean}`J` and an orthonormal basis {lean}`e`, write
$`|\nabla_a \alpha|^2 = \sum_i |\nabla_a \alpha(e_i)|^2` and
$`|\bar\partial_a \alpha|^2 = \sum_i |\bar\partial_a \alpha(e_i)|^2` at {lean}`x`. Then for every
$`\varepsilon > 0`

$`2 |\alpha|^2 \left((1 - \varepsilon) |\nabla_a \alpha|^2 - (2 + 18 / \varepsilon) |\bar\partial_a \alpha|^2\right) \le |\nabla |\alpha|^2|^2`.

The factor $`2` in front of $`|\alpha|^2 |\nabla_a \alpha|^2` is what cancels the gradient term of
$`\Delta \log |\alpha|^2`. -/
theorem two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq {ι : Type*} [Fintype ι]
    (J : AlmostComplexStructure E) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) {α : E → ℂ} {x : E}
    (hα : DifferentiableAt ℝ α x) {ε : ℝ} (hε : 0 < ε) :
    2 * ‖α x‖ ^ 2 * ((1 - ε) * ∑ i, ‖covariantDeriv b α x (e i)‖ ^ 2 -
        (2 + 18 / ε) * ∑ i, ‖covariantDBar J b α x (e i)‖ ^ 2) ≤
      ‖∇ (fun y ↦ ‖α y‖ ^ 2) x‖ ^ 2 := by
  have h := J.two_mul_norm_sq_mul_sub_le_sum_sq_re hJ e (covariantDeriv b α x) (α x) hε
  rw [← coe_covariantDBar_eq_complexAntilinearPart] at h
  rw [← e.sum_sq_inner_left]
  simpa only [inner_gradient_left,
    fderiv_norm_sq_apply_eq_re_conj_mul_covariantDeriv (b := b) hα] using h

end TauCeti.SeibergWitten
