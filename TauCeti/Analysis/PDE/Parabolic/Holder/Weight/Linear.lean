/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Solvability
import TauCeti.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential weights with a linear exponent, and the excluded quadratic exponent

On $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)`, the weighted parabolic theory
({name}`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_mul`) solves $`P u = F`, $`u(\cdot, 0) = G`
in the class $`u / w \in C_b^{2+\alpha,1+\alpha/2}` for a weight $`w = \exp \mathcal{l}` whose
logarithm $`\mathcal{l}` may be unbounded but has bounded $`\alpha`-Hölder first and second
derivatives. Writing $`u = w v` turns
$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u` into the operator
$`P_w` with the same principal coefficients $`a^{ij}` and the lower-order coefficients

* $`b_w^i = b^i + \sum_j (a^{ij} + a^{ji}) \partial_j \ell`,
* $`c_w = c + \sum_{ij} a^{ij} (\partial_i \partial_j \ell + \partial_i \ell \, \partial_j \ell) + \sum_i b^i \partial_i \ell`.

This file treats a linear exponent, which is admissible and reduces to the unweighted theory. A
quadratic exponent is not admissible; that is proved in
{module -checked}`TauCeti.Analysis.PDE.Parabolic.Holder.Weight.UnboundedGradient`.

*A linear exponent.* For $`\ell(x) = \langle \nu, x \rangle` the first derivatives are the constants
$`\nu_j` and the second derivatives vanish, so the weight $`\exp \langle \nu, x \rangle`, which
grows exponentially in the direction $`\nu`, is admissible. Conjugation adds $`(a + a^T) \nu` to the
drift and $`\nu^T a \nu + \langle b, \nu \rangle` to the potential, both bounded Hölder fields; for
constant coefficients these shifts are constants. A parabolic operator with constant coefficients
$`A`, $`B`, $`C` conjugates to the one with constant coefficients $`A`, $`B + (A + A^T) \nu` and
$`C + \nu^T A \nu + \langle B, \nu \rangle`
({name}`TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff_const`,
{name}`TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff_const`). On the line with
$`\nu = 1`, that is for $`w = e^x`, the drift becomes $`b + 2a` and the potential $`c + a + b`; for
the heat operator $`\partial_t - \Delta` the conjugated operator is
$`\partial_t - \Delta - 2 \nu \cdot \nabla - \|\nu\|^2`. So the Cauchy problem with data growing
like $`\exp \langle \nu, x \rangle` is solved by the unweighted theory for the conjugated operator:
$`u = \exp \langle \nu, x \rangle \, v` solves it exactly when $`v` is given by the inverse of the
initial-data isomorphism of the conjugated operator
({forward}`TauCeti.ParabolicC2HolderSpace.eq_euclideanInitialDataCLE_symm_iff_exp_inner_mul`). The
Cauchy problem and the terminal-value problem each have exactly one solution in the weighted class
({forward}`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_inner_mul`,
{forward}`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_inner_mul_backward`).

*A quadratic exponent is excluded.* For $`\ell(x) = \|x\|^2`, so $`w = \exp \|x\|^2`, the first
derivatives $`\partial_i \ell = 2 x_i` are unbounded, so no bounded Hölder fields represent them
({name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Weight.UnboundedGradient")}`TauCeti.ParabolicC2HolderSpace.not_exists_fderiv_norm_sq_eq`,
in {module -checked}`TauCeti.Analysis.PDE.Parabolic.Holder.Weight.UnboundedGradient`) and the
weighted theory does not apply. This is not an artefact of the hypotheses: the conjugated potential
would be

$`c_w = c + 2 \sum_i a^{ii} + 4 \langle x, a x \rangle + 2 \langle b, x \rangle \ge 4 \lambda \|x\|^2 - 2 \|b\| \|x\| - \|c\|`,

which is unbounded above at each time at which $`a` is uniformly elliptic, for bounded $`b`, $`c`
({name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Weight.UnboundedGradient")}`TauCeti.ParabolicC2HolderSpace.not_bddAbove_range_add_sum_sum_mul_add_sum_mul_norm_sq`).
So $`P_w` has no zeroth-order coefficient in $`C_b^{\alpha,\alpha/2}`, and the estimates of the
weighted theory, whose constants depend on a bound for it, do not transport. Nor does the
conclusion: on the line, the heat equation with the datum $`\exp x^2` itself has no solution $`u`
with $`u / \exp x^2` bounded on any time interval
({name (scope := "TauCeti.Analysis.PDE.Parabolic.GaussianBlowUp")}`TauCeti.PDE.not_exists_forall_abs_le_mul_exp`).

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2 (the substitution
  $`u = w v` by a positive weight).
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime Real
open scoped NNReal InnerProductSpace

variable {α : ℝ≥0} {T : ℝ≥0} {ι : Type*} [Fintype ι]

/-! ### A linear exponent -/

section Linear

variable [DecidableEq ι]

/-- The partial derivatives $`\partial_i \langle \nu, x \rangle = \nu_i` of the linear exponent, as
constant Hölder fields. -/
private theorem fderiv_inner_apply_single_eq_const (ν : EuclideanSpace ℝ ι) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ ⟪ν, y⟫_ℝ) x (EuclideanSpace.single i 1) =
      HolderSpace.const (α := α) (ν i) x := by
  simp [EuclideanSpace.inner_single_right]

/-- The second partial derivatives of the linear exponent vanish. -/
private theorem fderiv_fderiv_inner_apply_single_eq_zero (ν : EuclideanSpace ℝ ι) (i j : ι)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ fun y ↦ ⟪ν, y⟫_ℝ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = (0 : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ) i j x := by
  simp

/-- *The Cauchy problem with the weight $`\exp \langle \nu, x \rangle`.* Let
$`v \in C_b^{2+\alpha,1+\alpha/2}` and $`u = \exp \langle \nu, x \rangle \, v`, and let
$`f \in C_b^{\alpha,\alpha/2}` and $`g \in C_b^{2,\alpha}`. Then {lean}`u` is a classical solution
of $`P u = \exp \langle \nu, x \rangle \, f`, $`u(\cdot, 0) = \exp \langle \nu, x \rangle \, g` if
and only if {lean}`v` is the solution of the Cauchy problem with data $`(f, g)` for the operator
with the same principal coefficients $`a^{ij}`, the drift $`b^i + \sum_j (a^{ij} + a^{ji}) \nu_j`
and the potential $`c + \sum_{ij} a^{ij} \nu_i \nu_j + \sum_i b^i \nu_i`. -/
theorem eq_euclideanInitialDataCLE_symm_iff_exp_inner_mul (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : (0 : ℝ) < T) {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ν : EuclideanSpace ℝ ι) (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp ⟪ν, y⟫_ℝ * v (slabMk y s))
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    v = (euclideanInitialDataCLE hα₀ hα₁ hT a
        (euclideanWeightedFirstOrderCoeff a b fun j ↦ HolderSpace.const (ν j))
        (euclideanWeightedZerothOrderCoeff a b c (fun j ↦ HolderSpace.const (ν j)) 0) ha).symm
        (f, g) ↔
      (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) = exp ⟪ν, x⟫_ℝ * f (slabMk x t)) ∧
        ∀ x, u x 0 = exp ⟪ν, x⟫_ℝ * g x :=
  eq_euclideanInitialDataCLE_symm_iff_exp_mul (ℓ := fun y ↦ ⟪ν, y⟫_ℝ) hα₀ hα₁ hT b c ha
    (contDiff_const.inner ℝ contDiff_id) (fderiv_inner_apply_single_eq_const ν)
    (fderiv_fderiv_inner_apply_single_eq_zero ν) v hu f g

/-- *Unique solvability of the Cauchy problem with the weight $`\exp \langle \nu, x \rangle`.* For
uniformly elliptic {lean}`a` and data $`f \in C_b^{\alpha,\alpha/2}`, $`g \in C_b^{2,\alpha}`, there
is exactly one $`v \in C_b^{2+\alpha,1+\alpha/2}` such that $`u = \exp \langle \nu, x \rangle \, v`
is a classical solution of $`P u = \exp \langle \nu, x \rangle \, f`,
$`u(\cdot, 0) = \exp \langle \nu, x \rangle \, g`. The solution and the data may grow like
$`\exp \langle \nu, x \rangle` in the direction {lean}`ν`. -/
theorem existsUnique_exp_inner_mul (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ν : EuclideanSpace ℝ ι) (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    ∃! v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ u : EuclideanSpace ℝ ι → ℝ → ℝ,
        (∀ y (s : Icc (0 : ℝ) T), u y s = exp ⟪ν, y⟫_ℝ * v (slabMk y s)) →
        (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
          (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
            c (slabMk x t) * u x t) = exp ⟪ν, x⟫_ℝ * f (slabMk x t)) ∧
          ∀ x, u x 0 = exp ⟪ν, x⟫_ℝ * g x :=
  existsUnique_exp_mul (ℓ := fun y ↦ ⟪ν, y⟫_ℝ) hα₀ hα₁ hT b c ha
    (contDiff_const.inner ℝ contDiff_id) (fderiv_inner_apply_single_eq_const ν)
    (fderiv_fderiv_inner_apply_single_eq_zero ν) f g

/-- *Unique solvability of the terminal-value problem with the weight
$`\exp \langle \nu, x \rangle`.* For uniformly elliptic {lean}`a` and data
$`f \in C_b^{\alpha,\alpha/2}`, $`g \in C_b^{2,\alpha}`, there is exactly one
$`v \in C_b^{2+\alpha,1+\alpha/2}` such that $`u = \exp \langle \nu, x \rangle \, v` is a classical
solution of
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = \exp \langle \nu, x \rangle \, f`,
$`u(\cdot, T) = \exp \langle \nu, x \rangle \, g`. -/
theorem existsUnique_exp_inner_mul_backward (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ν : EuclideanSpace ℝ ι) (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    ∃! v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ u : EuclideanSpace ℝ ι → ℝ → ℝ,
        (∀ y (s : Icc (0 : ℝ) T), u y s = exp ⟪ν, y⟫_ℝ * v (slabMk y s)) →
        (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t +
          (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
            c (slabMk x t) * u x t) = exp ⟪ν, x⟫_ℝ * f (slabMk x t)) ∧
          ∀ x, u x T = exp ⟪ν, x⟫_ℝ * g x :=
  existsUnique_exp_mul_backward (ℓ := fun y ↦ ⟪ν, y⟫_ℝ) hα₀ hα₁ hT b c ha
    (contDiff_const.inner ℝ contDiff_id) (fderiv_inner_apply_single_eq_const ν)
    (fderiv_fderiv_inner_apply_single_eq_zero ν) f g

end Linear

end TauCeti.ParabolicC2HolderSpace
