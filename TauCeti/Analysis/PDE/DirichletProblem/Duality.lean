/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of the Dirichlet problem by duality

Let $`a` be measurable and uniformly elliptic on an open set $`\Omega \subseteq \mathbb{R}^n` of
finite measure, not necessarily symmetric, and let $`p \le 2` and $`q \ge 2` be conjugate exponents.
This file shows that an $`L^p` estimate for the gradient of the solutions of the Dirichlet problem
for the transposed field $`a^T` is an $`L^q` estimate for the gradient of the solutions for $`a`:

$`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}` for the $`H^1_0(\Omega)` solutions of
$`-\partial_j(a^{ij} \partial_i u) = \partial_i F^i`

implies, for every $`v \in H^1_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j v) = f - \partial_i G^i`,

$`\|\nabla v\|_{L^q(\Omega)} \le C (P \|f\|_{L^q(\Omega)} + \|G\|_{L^q(\Omega)})`,

with $`P` the constant of Poincaré's inequality in $`W^{1,p}_0(\Omega)`
({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`). In
particular a failure of $`L^q` regularity above $`2` for $`a` is a failure of the $`L^p` estimate
below $`2` for $`a^T`, which is how the range of exponents in Meyers' theorem below $`2` is bounded.

## The argument

The $`L^q` norm of $`\nabla v` is the supremum of $`\left|\int \langle \nabla v, g \rangle\right|`
over bounded fields $`g` with support of finite measure and $`\|g\|_{L^p} \le 1`
({name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`). Let
$`u \in H^1_0(\Omega)` solve the adjoint problem
$`-\partial_j(a^{ij} \partial_i u) = \partial_i g^i`. Testing its equation with $`v` and the
equation of $`v` with $`u` gives

$`\int \langle \nabla v, g \rangle = -\left(\int f u + \int \langle G, \nabla u \rangle\right)`,

which Hölder's inequality bounds by $`\|f\|_q \|u\|_p + \|G\|_q \|\nabla u\|_p`. Poincaré's
inequality in $`W^{1,p}_0(\Omega)`, which contains $`H^1_0(\Omega)` since $`p \le 2` and $`\Omega`
has finite measure, and the hypothesis bound both by $`\|g\|_p`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- *Regularity by duality.* Let $`\Omega \subseteq \mathbb{R}^n` be open of finite measure, let
$`p \le 2` and {lean}`q` be conjugate exponents, and let $`a` be measurable and uniformly elliptic
on $`\Omega`. Suppose that the $`H^1_0(\Omega)` solutions of the Dirichlet problem for the
transposed field, $`-\partial_j(a^{ij} \partial_i u) = \partial_i F^i` with $`F \in L^2(\Omega)`,
satisfy the a priori estimate $`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`. Then every
$`v \in H^1_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j v) = f - \partial_i G^i`, that is
$`a(v, w) = \int_\Omega f w + \int_\Omega \langle G, \nabla w \rangle` for every
$`w \in H^1_0(\Omega)`, satisfies

$`\|\nabla v\|_{L^q(\Omega)} \le C (P \|f\|_{L^q(\Omega)} + \|G\|_{L^q(\Omega)})`,

where $`P` is the constant of Poincaré's inequality in $`W^{1,p}_0(\Omega)`, depending only on
$`\Omega` and {lean}`p`. So an estimate below $`2` for $`a^T` is regularity above $`2` for $`a`. -/
theorem exists_eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp2 : p ≤ 2)
    {Omega : Opens (EuclideanSpace ℝ ι)} (hfin : mu Omega ≠ ∞) :
    ∃ P : ℝ≥0, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {C : ℝ≥0∞}
      {f : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {v : W1p0 mu Omega 2},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : W1p0 mu Omega 2),
        MemLp F 2 (mu.restrict Omega) →
        (∀ w : W1p0 mu Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (u : W1p mu Omega 2)
          (w : W1p mu Omega 2) =
            -∫ x in Omega, ⟪F x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) →
        eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) ≤
          C * eLpNorm F p (mu.restrict Omega)) →
      (∀ w : W1p0 mu Omega 2, energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (w : W1p mu Omega 2) x ∂mu +
          ∫ x in Omega, ⟪G x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) ≤
        C * (P * eLpNorm f q (mu.restrict Omega) + eLpNorm G q (mu.restrict Omega)) := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  obtain ⟨P, hP⟩ := W1p.exists_forall_enorm_le_mul_enorm_gradient_of_measure_ne_top
    (mu := mu) (Omega := Omega) hp hfin
  refine ⟨P, fun {a lam Lam C f G v} h ha hest hv => ?_⟩
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  refine (Lp.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℝ)
    (q' := p) fun g s _ _ hg => ?_
  have hg2 : MemLp g 2 (mu.restrict Omega) := hg.mono_exponent le_top
  -- The solution `u` of the adjoint problem with datum `g`.
  obtain ⟨u, hu⟩ := h.transpose.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) hfin hg2
  have hgu := hest g u hg2 hu
  -- Poincaré's inequality in `W^{1,p}_0(Ω)` for `u`.
  have hval : eLpNorm (W1p.value (u : W1p mu Omega 2)) p (mu.restrict Omega) ≤
      P * eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) := by
    simpa only [W1p0.coe_ofExponentLEL, Lp.eNorm_def, W1p.coeFn_value_ofExponentLE,
      W1p.coeFn_gradient_ofExponentLE] using (W1p.enorm_value_le _).trans
        (hP _ (W1p0.ofExponentLEL hp2 u).property)
  -- Testing the equation of `v` with `u` and the equation of `u` with `v`.
  have hid : ∫ x in Omega, ⟪W1p.gradient (v : W1p mu Omega 2) x, g x⟫_ℝ ∂mu =
      -(∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu +
        ∫ x in Omega, ⟪G x, W1p.gradient (u : W1p mu Omega 2) x⟫_ℝ ∂mu) := by
    have h1 := hu v
    have h2 := hv u
    rw [energyFormH1_zero_zero_eq_setIntegral] at h1 h2
    simp only [matrixBilinearForm_transpose_apply] at h1
    rw [← h2, h1, neg_neg]
    simp_rw [real_inner_comm (g _)]
  rw [hid, eNorm_neg]
  have hf : ‖∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu‖ₑ ≤
      eLpNorm f q (mu.restrict Omega) *
        eLpNorm (W1p.value (u : W1p mu Omega 2)) p (mu.restrict Omega) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using enorm_integral_inner_le (𝕜 := ℝ)
      (μ := mu.restrict Omega) (p := q) (q := p) (u := f)
      (v := fun x => W1p.value (u : W1p mu Omega 2) x)
  refine ((eNorm_add_le _ _).trans
    (add_le_add hf (enorm_integral_inner_le (p := q) (q := p)))).trans ?_
  calc eLpNorm f q (mu.restrict Omega) *
        eLpNorm (W1p.value (u : W1p mu Omega 2)) p (mu.restrict Omega) +
      eLpNorm G q (mu.restrict Omega) *
        eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega)
      ≤ (P * eLpNorm f q (mu.restrict Omega) + eLpNorm G q (mu.restrict Omega)) *
        eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) := by
        rw [add_mul, mul_comm (P : ℝ≥0∞), mul_assoc]
        gcongr
    _ ≤ _ := by
        rw [mul_comm (C : ℝ≥0∞), mul_assoc]
        gcongr

end PDE

end TauCeti
