/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Lifting
import TauCeti.Analysis.Variational.QuadraticEnergy
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet's principle for the Dirichlet problem with boundary data

Let $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be a divergence-form operator
on an open set $`\Omega \subseteq \mathbb{R}^n` with energy form $`B`
({name}`TauCeti.PDE.energyFormH1`). For a boundary lifting $`g \in H^1(\Omega)` and a forcing
$`\mathcal{l} \in H^{-1}(\Omega) = (H^1_0(\Omega))^*`, the weak Dirichlet problem asks for
$`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_0(\Omega)`; for a coercive form its solution is
{name}`TauCeti.PDE.dirichletSolutionWithLiftingL`.

When $`B` is symmetric and nonnegative on $`H^1_0(\Omega)` the problem is variational: writing
$`u = g + w` with $`w \in H^1_0(\Omega)`, the weak solutions are exactly the minimizers over the
affine space $`g + H^1_0(\Omega)` (unique when $`B` is moreover coercive) of the energy

$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w`.

The forcing is evaluated on $`u - g = w`, the part of $`u` on which an element of $`H^{-1}(\Omega)`
is defined. When $`\mathcal{l}` is the restriction of a functional on all of $`H^1(\Omega)`, such as
$`v \mapsto \int_{\Omega} f v` for $`f \in L^2(\Omega)`, the energy differs from
$`B(u, u) / 2 - \mathcal{l} u` by the constant $`\mathcal{l} g`, so both have the same minimizers on
$`g + H^1_0(\Omega)`. No boundedness or boundary regularity of $`\Omega` is needed.

## Main declarations

All names below are relative to the namespace TauCeti.PDE.

* {forward (full := TauCeti.PDE.isMinOn_w1p0_iff_forall_energyFormH1_eq)}`isMinOn_w1p0_iff_forall_energyFormH1_eq`:
  for a symmetric form nonnegative on $`H^1_0(\Omega)`, the minimizers of $`J` on $`H^1_0(\Omega)`
  are exactly the $`w_0` for which $`g + w_0` is a weak solution.
* {forward (full := TauCeti.PDE.isMinOn_iff_dirichletSolutionWithLiftingL_eq)}`isMinOn_iff_dirichletSolutionWithLiftingL_eq`
  and
  {forward (full := TauCeti.PDE.existsUnique_w1p0_isMinOn_energyFormH1)}`existsUnique_w1p0_isMinOn_energyFormH1`:
  for a symmetric coercive form, $`J` has exactly one minimizer $`w_0`, and $`g + w_0` is the
  solution $`\operatorname{dirichletSolutionWithLiftingL}(g, \mathcal{l})`.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top)}`UniformlyEllipticOn.existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top`:
  the same for a uniformly elliptic, almost everywhere symmetric principal coefficient, no drift and
  a bounded mass coefficient $`c \ge 0`, on a domain of finite measure.
* {forward (full := TauCeti.PDE.isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq)}`isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq`
  and
  {forward (full := TauCeti.PDE.existsUnique_w1p0_isMinOn_norm_gradient_sq_of_measure_ne_top)}`existsUnique_w1p0_isMinOn_norm_gradient_sq_of_measure_ne_top`:
  the classical Dirichlet principle for $`-\Delta u = f` in $`\Omega`, $`u = g` on
  $`\partial\Omega`, whose energy is $`\|\nabla(g + w)\|^2_{L^2} / 2 - \int_{\Omega} f w`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §2.2.5, Theorem 17 (Dirichlet's
  principle) and §6.2.1–§6.2.2 (the lifting of the boundary data).
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  §8.2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))

include hcoeff in
/-- *Dirichlet's principle for the Dirichlet problem.* Let the energy form be symmetric on
$`H^1(\Omega)` and nonnegative on $`H^1_0(\Omega)`. For a boundary lifting $`g \in H^1(\Omega)` and
a forcing $`\mathcal{l} \in H^{-1}(\Omega)`, the energy
$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w` has a minimum on $`H^1_0(\Omega)` at {lean}`w₀`
exactly when $`u = g + w_0` is a weak solution: $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_0(\Omega)`.

The functions $`g + w` run over the affine space $`g + H^1_0(\Omega)` of functions with boundary
values {lean}`g`. With no drift and an almost everywhere symmetric principal coefficient the
symmetry hypothesis is {name}`TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`. -/
theorem isMinOn_w1p0_iff_forall_energyFormH1_eq
    (hsymm : ∀ u v : W1p mu Omega 2, energyFormH1 a b c u v = energyFormH1 a b c v u)
    (hnonneg : ∀ w : W1p0 mu Omega 2,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) (w₀ : W1p0 mu Omega 2) :
    IsMinOn (fun w : W1p0 mu Omega 2 ↦
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (g + (w₀ : W1p mu Omega 2)) (v : W1p mu Omega 2) = ℓ v := by
  simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using
    (energyFormH1L hcoeff).isMinOn_iff_forall_apply_eq
      (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
      (fun u v ↦ by simpa only [energyFormH1L_apply] using hsymm u v)
      (fun w ↦ by simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using hnonneg w)
      g ℓ w₀

/-- *The classical Dirichlet principle.* For a boundary lifting $`g \in H^1(\Omega)` and
$`f \in L^2(\Omega)`, $`w_0 \in H^1_0(\Omega)` minimizes the Dirichlet energy

$`J(w) = \|\nabla(g + w)\|^2_{L^2(\Omega)} / 2 - \int_{\Omega} f w`

on $`H^1_0(\Omega)` exactly when $`u = g + w_0` is a weak solution of $`-\Delta u = f` in $`\Omega`,
$`u = g` on $`\partial\Omega`: $`\int_{\Omega} \nabla u \cdot \nabla v = \int_{\Omega} f v` for
every $`v \in H^1_0(\Omega)`. No boundedness of $`\Omega` is needed. -/
theorem isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega)) (w₀ : W1p0 mu Omega 2) :
    IsMinOn (fun w : W1p0 mu Omega 2 ↦
        ‖W1p.gradient (g + (w : W1p mu Omega 2))‖ ^ 2 / 2 -
          ⟪f, W1p.value (w : W1p mu Omega 2)⟫_ℝ) univ w₀ ↔
      ∀ v : W1p0 mu Omega 2,
        ⟪W1p.gradient (g + (w₀ : W1p mu Omega 2)), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
          ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  classical
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    dirichletForcing_apply] using
    isMinOn_w1p0_iff_forall_energyFormH1_eq (memLp_energyIntegrand_const_zero_zero 1)
      energyFormH1_one_zero_zero_comm
      (fun w ↦ by rw [energyFormH1_one_zero_zero_eq_inner]; exact real_inner_self_nonneg)
      g (dirichletForcing f) w₀

variable (hcoercive : IsCoercive (energyFormH1L0 hcoeff))

/-- *Dirichlet's principle for a coercive symmetric form.* If the energy form is symmetric on
$`H^1(\Omega)` and coercive on $`H^1_0(\Omega)`, then $`w_0 \in H^1_0(\Omega)` minimizes the energy
$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w` exactly when $`g + w_0` is the solution of the
Dirichlet problem with boundary lifting {lean}`g` and forcing {lean}`ℓ`. -/
theorem isMinOn_iff_dirichletSolutionWithLiftingL_eq
    (hsymm : ∀ u v : W1p mu Omega 2, energyFormH1 a b c u v = energyFormH1 a b c v u)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) (w₀ : W1p0 mu Omega 2) :
    IsMinOn (fun w : W1p0 mu Omega 2 ↦
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      dirichletSolutionWithLiftingL hcoeff hcoercive (g, ℓ) = g + (w₀ : W1p mu Omega 2) := by
  rw [isMinOn_w1p0_iff_forall_energyFormH1_eq hcoeff hsymm
      (fun w ↦ by simpa only [energyFormH1L0_apply] using hcoercive.apply_self_nonneg w),
    dirichletSolutionWithLiftingL_eq_iff, add_sub_cancel_left]
  exact (and_iff_right w₀.property).symm

include hcoercive in
/-- *The energy of the Dirichlet problem has exactly one minimizer.* If the energy form is symmetric
on $`H^1(\Omega)` and coercive on $`H^1_0(\Omega)`, then for every boundary lifting
$`g \in H^1(\Omega)` and every forcing $`\mathcal{l} \in H^{-1}(\Omega)` the energy
$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w` has exactly one minimizer $`w_0` on $`H^1_0(\Omega)`,
and $`g + w_0` is the solution of the Dirichlet problem
({name}`TauCeti.PDE.isMinOn_iff_dirichletSolutionWithLiftingL_eq`). -/
theorem existsUnique_w1p0_isMinOn_energyFormH1
    (hsymm : ∀ u v : W1p mu Omega 2, energyFormH1 a b c u v = energyFormH1 a b c v u)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! w₀ : W1p0 mu Omega 2, IsMinOn (fun w : W1p0 mu Omega 2 ↦
      energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
        univ w₀ := by
  simp only [isMinOn_iff_dirichletSolutionWithLiftingL_eq hcoeff hcoercive hsymm]
  exact ⟨⟨_, dirichletSolutionWithLiftingL_sub_mem hcoeff hcoercive g ℓ⟩,
    (add_sub_cancel g _).symm, fun w hw ↦ Subtype.ext (eq_sub_of_add_eq' hw.symm)⟩

/-! ### Domains of finite measure -/

/-- *Dirichlet's principle on a domain of finite measure.* Let $`\Omega` have finite measure, let
{lean}`a` be uniformly elliptic and symmetric almost everywhere, and let {lean}`c` be bounded and
nonnegative, with no drift. For every boundary lifting $`g \in H^1(\Omega)` and every forcing
$`\mathcal{l} \in H^{-1}(\Omega)` the energy

$`J(w) = (\int_{\Omega} \langle a \nabla(g + w), \nabla(g + w)\rangle + c (g + w)^2) / 2 - \mathcal{l} w`

has exactly one minimizer $`w_0` on $`H^1_0(\Omega)`, and $`g + w_0` is the weak solution of
$`-\partial_i(a^{ij} \partial_j u) + c u = \ell` in $`\Omega`, $`u = g` on $`\partial\Omega`
({name}`TauCeti.PDE.isMinOn_w1p0_iff_forall_energyFormH1_eq`). -/
theorem UniformlyEllipticOn.existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! w₀ : W1p0 mu Omega 2, IsMinOn (fun w : W1p0 mu Omega 2 ↦
      energyFormH1 a 0 c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
        univ w₀ :=
  have hcoeff := h.memLp_energyIntegrand_zero_drift ha hc hc_bound
  existsUnique_w1p0_isMinOn_energyFormH1 hcoeff
    (h.isCoercive_energyFormH1L0_of_measure_ne_top ha hc (fun _ _ ↦ rfl) hc_bound hc_nonneg
      hOmega hcoeff)
    (energyFormH1_comm_of_isSymm_ae ha_symm) g ℓ

/-- *The Dirichlet energy has exactly one minimizer on a domain of finite measure.* For $`\Omega` of
finite measure, a boundary lifting $`g \in H^1(\Omega)` and $`f \in L^2(\Omega)`, the energy
$`J(w) = \|\nabla(g + w)\|^2_{L^2(\Omega)} / 2 - \int_{\Omega} f w` has exactly one minimizer $`w_0`
on $`H^1_0(\Omega)`, and $`g + w_0` is the weak solution of $`-\Delta u = f` in $`\Omega`, $`u = g`
on $`\partial\Omega`
({name}`TauCeti.PDE.isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq`). -/
theorem existsUnique_w1p0_isMinOn_norm_gradient_sq_of_measure_ne_top
    [Nonempty ι] (hOmega : mu Omega ≠ ∞) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! w₀ : W1p0 mu Omega 2, IsMinOn (fun w : W1p0 mu Omega 2 ↦
      ‖W1p.gradient (g + (w : W1p mu Omega 2))‖ ^ 2 / 2 -
        ⟪f, W1p.value (w : W1p mu Omega 2)⟫_ℝ) univ w₀ := by
  classical
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    dirichletForcing_apply] using
    (uniformlyEllipticOn_const_one_one _).existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top
      aestronglyMeasurable_const (.of_forall fun _ ↦ Matrix.isSymm_one)
      aestronglyMeasurable_const (c := 0) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      hOmega g (dirichletForcing f)

end Domain

end TauCeti.PDE
