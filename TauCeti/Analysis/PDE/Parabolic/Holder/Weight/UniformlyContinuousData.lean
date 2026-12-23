/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.UniformlyContinuousData
public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Solvability
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted Cauchy and terminal-value problems with uniformly continuous data

On $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` and a time slab
$`\mathbb{R}^n \times [0, T]`, let

$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`

have coefficients in $`C_b^{\alpha,\alpha/2}`, $`0 < \alpha < 1`, with $`a` uniformly elliptic, and
let $`w = \exp \mathcal{l}` be a positive time-independent weight whose logarithm $`\mathcal{l}` is
$`C^2` with bounded $`\alpha`-Hölder partial derivatives $`\partial_i \ell`,
$`\partial_i \partial_j \ell`. The logarithm itself may be unbounded, so $`w` may grow or decay
exponentially at infinity. This file treats the Cauchy problem $`P u = w f`, $`u(\cdot, 0) = w g`
for $`f \in C_b^{\alpha,\alpha/2}` and initial data $`g` that are only bounded and uniformly
continuous, so that the initial values $`w g` are measured in the weighted uniform norm
$`\|u(\cdot, 0) / w\|_{\infty}`.

Writing $`u = w V`, the conjugation identity $`P (w V) = w P_w V`
({name}`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq`) turns the weighted
problem into a Cauchy problem for the operator $`P_w`, which has the same principal coefficients and
the lower-order coefficients $`b_w`, given by
{name}`TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff` applied to $`a`, $`b`,
$`d\ell` and $`c_w`, given by
{name}`TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff` applied to $`a`, $`b`,
$`c`, $`d\ell`, $`d2\ell`, again in $`C_b^{\alpha,\alpha/2}`. The solution operator of $`P_w` for
bounded uniformly continuous initial data
({name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC`), multiplied by $`w`, is the
weighted solution operator studied here,

$`u(x, t) = \exp(\ell(x)) V(x, t)`, with
$`V = \operatorname{euclideanCauchySolutionBUC}(\ldots, a, b_w, c_w, \ldots)(f, g)`:

* on data with $`g \in C_b^{2,\alpha}` it agrees with the classical weighted solution $`u = w v`
  ({forward (full := TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanCauchySolutionBUC_weightedCoeff_eq)}`exp_mul_euclideanCauchySolutionBUC_weightedCoeff_eq`),
  and it then satisfies $`P u = w f` pointwise on the slab
  ({forward (full := TauCeti.ParabolicC2HolderSpace.derivWithin_sub_eq_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC)}`derivWithin_sub_eq_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC`);
* it is the only continuous linear map $`C_b^{\alpha,\alpha/2} \times \mathrm{BUC} \to C_b` that
  sends the weighted data of every classical weighted solution $`u = w v` to $`v`
  ({forward (full := TauCeti.ParabolicC2HolderSpace.eq_euclideanCauchySolutionBUC_weightedCoeff)}`eq_euclideanCauchySolutionBUC_weightedCoeff`);
* *approximation by classical solutions:* if $`u'` is a classical solution of $`P u' = w f`,
  $`u'(\cdot, 0) = w g'` in the weighted class $`u' / w \in C_b^{2+\alpha,1+\alpha/2}`, with $`g'` a
  bounded $`C^{2,\alpha}` function uniformly within $`\delta` of $`g`, then
  $`|u(x, t) - u'(x, t)| \le w(x) \exp (\|c_w\| T) (1 + T) \delta`
  ({forward (full := TauCeti.ParabolicC2HolderSpace.abs_sub_le_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC)}`abs_sub_le_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC`).
  Since $`C_b^{2,\alpha}` is dense in the uniformly continuous functions, $`u` is the limit in the
  weighted uniform norm of the classical weighted solutions with approximating initial data;
* $`\sup |u / w| \le C \max(\|f\|_{\alpha,\mathrm{par}}, \sup |g|)`, with $`C` depending only on the
  dimension, bounds on the coefficient norms and on the norms of $`\partial_i \ell`,
  $`\partial_i \partial_j \ell`, and a bound on the horizon
  ({forward (full := TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchySolutionBUC_weightedCoeff_le)}`exists_norm_euclideanCauchySolutionBUC_weightedCoeff_le`).

Since $`u / w = V`, the statements about $`u / w` alone are the unweighted results for
{name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC` with the coefficients $`a`,
$`b_w`, $`c_w`, and are not restated here:
{name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC_apply_slabMk_zero` gives the
initial values $`u(x, 0) = w(x) g(x)`,
{name}`TauCeti.ParabolicC2HolderSpace.tendstoUniformly_euclideanCauchySolutionBUC` gives
$`u(\cdot, t) / w \to g` uniformly on $`\mathbb{R}^n` as $`t \to 0^+` (the initial trace in the
weighted uniform norm), and
{name}`TauCeti.ParabolicC2HolderSpace.abs_euclideanCauchySolutionBUC_apply_le` with $`c := c_w`
gives the maximum principle $`|u(x, t)| \le w(x) \exp (\gamma t) (M + t K)` when $`c_w \le \gamma`,
$`0 \le \gamma`, $`|f| \le K` and $`|g| \le M`.

The terminal-value problem
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = w f`,
$`u(\cdot, T) = w g` with $`g` bounded and uniformly continuous is treated in the same way. The
weight does not depend on time, so the backward operator conjugates with the same coefficients
$`b_w`, $`c_w`
({name}`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanBackwardParabolicOperatorL_eq`), and
$`u = w V` with
$`V = \operatorname{euclideanTerminalSolutionBUC}(\ldots, a, b_w, c_w, \ldots)(f, g)`, the time
reversal of the Cauchy solution operator, is the weighted terminal solution. It agrees with the
classical weighted terminal solutions, is the only continuous linear map that does, is within
$`w(x) \exp (\|c_w\| T) (1 + T) \delta` of the classical weighted solution whose $`C_b^{2,\alpha}`
terminal datum is uniformly within $`\delta` of $`g`, solves the equation pointwise when
$`g \in C_b^{2,\alpha}`, and satisfies the same uniform bound. As for the Cauchy problem, the
statements about $`u / w = V` alone are the unweighted ones for
{name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC` with $`c := c_w`: the terminal
values $`u(x, T) = w(x) g(x)`, the uniform attainment $`u(\cdot, t) / w \to g` as $`t \to T^-`
({name}`TauCeti.ParabolicC2HolderSpace.tendstoUniformly_euclideanTerminalSolutionBUC`), and the
maximum principle
({name}`TauCeti.ParabolicC2HolderSpace.abs_euclideanTerminalSolutionBUC_apply_le`).

On the line, the weight $`1 + \exp x` qualifies:
{name}`TauCeti.contDiff_log_one_add_exp_and_exists_fderiv_eq` supplies the derivatives $`d\ell`,
$`d2\ell` of $`\mathcal{l} = \log(1 + \exp x)`, and with them the statements above cover data
growing like $`\exp x` as $`x \to \infty`, measured in the norm $`\sup |u / (1 + \exp x)|`.

## Main declarations

All declarations are in the {name}`TauCeti.ParabolicC2HolderSpace` namespace.

* {forward (full := TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanCauchySolutionBUC_weightedCoeff_eq)}`exp_mul_euclideanCauchySolutionBUC_weightedCoeff_eq`:
  agreement with the classical weighted solution.
* {forward (full := TauCeti.ParabolicC2HolderSpace.eq_euclideanCauchySolutionBUC_weightedCoeff)}`eq_euclideanCauchySolutionBUC_weightedCoeff`:
  uniqueness of the weighted solution operator.
* {forward (full := TauCeti.ParabolicC2HolderSpace.abs_sub_le_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC)}`abs_sub_le_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC`:
  the comparison with classical weighted solutions.
* {forward (full := TauCeti.ParabolicC2HolderSpace.derivWithin_sub_eq_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC)}`derivWithin_sub_eq_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC`:
  the solution satisfies $`P u = w f` pointwise for initial data in $`C_b^{2,\alpha}`.
* {forward (full := TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchySolutionBUC_weightedCoeff_le)}`exists_norm_euclideanCauchySolutionBUC_weightedCoeff_le`:
  the uniform bound.
* {forward (full := TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanTerminalSolutionBUC_weightedCoeff_eq)}`exp_mul_euclideanTerminalSolutionBUC_weightedCoeff_eq`,
  {forward (full := TauCeti.ParabolicC2HolderSpace.eq_euclideanTerminalSolutionBUC_weightedCoeff)}`eq_euclideanTerminalSolutionBUC_weightedCoeff`,
  {forward (full := TauCeti.ParabolicC2HolderSpace.abs_sub_le_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC)}`abs_sub_le_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC`,
  {forward (full := TauCeti.ParabolicC2HolderSpace.derivWithin_add_eq_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC)}`derivWithin_add_eq_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC`
  and
  {forward (full := TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanTerminalSolutionBUC_weightedCoeff_le)}`exists_norm_euclideanTerminalSolutionBUC_weightedCoeff_le`:
  the same for the terminal-value problem.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2 (the substitution
  $`u = w v` by a positive weight).
* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4
  (solutions with continuous initial data as limits of solutions with smooth data).
-/

public section
noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set Filter ParabolicSpaceTime Real BoundedContinuousFunction
open scoped NNReal Topology

variable {α : ℝ≥0} {T : ℝ≥0}

/-! ### The weighted solution operator -/

section Solution

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
  {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
  {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
  {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
  (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
  {dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ}
  {d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ} {ℓ : EuclideanSpace ℝ ι → ℝ}

/-- *Agreement with the classical weighted solution.* Let $`w = \exp \mathcal{l}` be a spatial
weight as in {name}`eq_euclideanInitialDataCLE_symm_iff_exp_mul`, let $`u = w v` with
$`v \in C_b^{2+\alpha,1+\alpha/2}` be a classical solution of $`P u = w f`, $`u(\cdot, 0) = w g`
with $`f \in C_b^{\alpha,\alpha/2}` and $`g \in C_b^{2,\alpha}`, and let {lean}`g'` be {lean}`g`
regarded as a bounded uniformly continuous function. Then {lean}`u` is $`w` times the solution with
data $`(f, g')` of the conjugated problem for bounded uniformly continuous initial data. -/
theorem exp_mul_euclideanCauchySolutionBUC_weightedCoeff_eq (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) * v (slabMk y s))
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (g' : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (hg' : ∀ x, (g' : EuclideanSpace ℝ ι →ᵇ ℝ) x = g x)
    (hP : ∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t))
    (h0 : ∀ x, u x 0 = exp (ℓ x) * g x) (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T) :
    exp (ℓ x) * euclideanCauchySolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
      (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha (f, g') (slabMk x t) = u x t := by
  have hv := (eq_euclideanInitialDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ v hu f
    g).2 ⟨hP, h0⟩
  rw [euclideanCauchySolutionBUC_apply_of_ckHolderSpace hα₀ hα₁ hT ha f g' g hg', ← hv,
    valueL_apply, hu]

/-- *Uniqueness of the weighted solution operator.* Let $`w = \exp \mathcal{l}` be a spatial weight
as in {name}`eq_euclideanInitialDataCLE_symm_iff_exp_mul`. A continuous linear map {lean}`L` from
$`C_b^{\alpha,\alpha/2} \times \mathrm{BUC}` to the bounded continuous functions on the slab that
recovers $`v` from the data $`(f, g)` of every classical solution $`u = w v` of $`P u = w f`,
$`u(\cdot, 0) = w g`, with $`v \in C_b^{2+\alpha,1+\alpha/2}` and $`g \in C_b^{2,\alpha}`, is the
solution operator of the conjugated problem for bounded uniformly continuous initial data. -/
theorem eq_euclideanCauchySolutionBUC_weightedCoeff (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (L : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        (slab (E := EuclideanSpace ℝ ι) 0 T →ᵇ ℝ))
    (hL : ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
      (g' : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
      (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) (u : EuclideanSpace ℝ ι → ℝ → ℝ),
      (∀ x, (g' : EuclideanSpace ℝ ι →ᵇ ℝ) x = g x) →
      (∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) * v (slabMk y s)) →
      (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t)) →
      (∀ x, u x 0 = exp (ℓ x) * g x) → L (f, g') = valueL v) :
    L = euclideanCauchySolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
      (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha := by
  refine eq_euclideanCauchySolutionBUC hα₀ hα₁ hT ha L fun f g' g hg' ↦ ?_
  -- The classical solution of the conjugated problem, extended in time and multiplied by the
  -- weight, is a classical solution of the weighted problem.
  set v := (euclideanInitialDataCLE hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
    (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha).symm (f, g)
  have hu (y : EuclideanSpace ℝ ι) (s : Icc (0 : ℝ) T) :
      exp (ℓ y) * timeExtension hT.le v y s = exp (ℓ y) * v (slabMk y s) := by
    rw [timeExtension_of_mem]
  obtain ⟨hP, h0⟩ := (eq_euclideanInitialDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ
    v (u := fun y s ↦ exp (ℓ y) * timeExtension hT.le v y s) hu f g).1 rfl
  exact hL f g g' v _ hg' hu hP h0

/-- *Comparison with classical weighted solutions.* Let $`w = \exp \mathcal{l}` be a spatial weight
as in {name}`eq_euclideanInitialDataCLE_symm_iff_exp_mul`, let $`f \in C_b^{\alpha,\alpha/2}` and
let {lean}`g` be bounded and uniformly continuous. Let $`u = \exp \mathcal{l} \cdot V`, where $`V`
is the extended solution of the conjugated problem $`P_w V = f`, $`V(\cdot, 0) = g`. Let
$`u' = \exp \mathcal{l} \cdot v` with $`v \in C_b^{2+\alpha,1+\alpha/2}` be a classical solution of
$`P(u') = \exp \mathcal{l} \cdot f`, $`u'(\cdot, 0) = \exp \mathcal{l} \cdot g'`, where
$`g' \in C_b^{2,\alpha}` satisfies $`|g - g'| \le \delta`. Then
$`|u(x, t) - u'(x, t)| \le \exp (\mathcal{l} x) \exp (\|c_w\| T) (1 + T) \delta`. -/
theorem abs_sub_le_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) *
      euclideanCauchySolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha (f, g) (slabMk y s))
    (g' : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) {δ : ℝ}
    (hg' : ∀ x, |(g : EuclideanSpace ℝ ι →ᵇ ℝ) x - g' x| ≤ δ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) {u' : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu' : ∀ y (s : Icc (0 : ℝ) T), u' y s = exp (ℓ y) * v (slabMk y s))
    (hP : ∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u' x) (Icc 0 T) t -
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u' y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u' y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u' x t) = exp (ℓ x) * f (slabMk x t))
    (hinit : ∀ x, u' x 0 = exp (ℓ x) * g' x) (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T) :
    |u x t - u' x t| ≤ exp (ℓ x) *
      (Real.exp (‖euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ‖ * T) * (1 + T) * δ) := by
  -- The classical solution `u'` is `exp ℓ` times the classical solution of the conjugated problem.
  have hv := (eq_euclideanInitialDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ v hu' f
    g').2 ⟨hP, hinit⟩
  rw [hu x t, hu' x t, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), hv]
  exact mul_le_mul_of_nonneg_left
    (abs_euclideanCauchySolutionBUC_apply_sub_le hα₀ hα₁ hT ha f g g' hg' _) (exp_pos _).le

/-- *Agreement with the classical weighted solution.* If the initial datum {lean}`g` of
{name}`abs_sub_le_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC` is a bounded $`C^{2,\alpha}`
function {lean}`g'`, then $`u = \exp \mathcal{l} \cdot V` satisfies
$`P(u) = \exp \mathcal{l} \cdot f` pointwise on the slab, with the derivatives of {lean}`u` taken by
{name}`derivWithin` and {name}`fderiv`. -/
theorem derivWithin_sub_eq_exp_mul_of_eq_exp_mul_euclideanCauchySolutionBUC (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) *
      euclideanCauchySolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha (f, g) (slabMk y s))
    (g' : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (hg' : ∀ x, (g : EuclideanSpace ℝ ι →ᵇ ℝ) x = g' x)
    (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T) :
    derivWithin (u x) (Icc 0 T) t -
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t) := by
  have hu' (y : EuclideanSpace ℝ ι) (s : Icc (0 : ℝ) T) : u y s = exp (ℓ y) *
      (euclideanInitialDataCLE hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha).symm (f, g') (slabMk y s) := by
    rw [hu, euclideanCauchySolutionBUC_apply_of_ckHolderSpace hα₀ hα₁ hT ha f g g' hg',
      valueL_apply]
  exact ((eq_euclideanInitialDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ _ hu' f
    g').1 rfl).1 x t

/-! ### The weighted terminal-value problem -/

/-- *Agreement with the classical weighted terminal solution.* Let $`w = \exp \mathcal{l}` be a
spatial weight as in {name}`eq_euclideanInitialDataCLE_symm_iff_exp_mul`, let $`u = w v` with
$`v \in C_b^{2+\alpha,1+\alpha/2}` be a classical solution of
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = w f`,
$`u(\cdot, T) = w g` with $`f \in C_b^{\alpha,\alpha/2}` and $`g \in C_b^{2,\alpha}`, and let
{lean}`g'` be {lean}`g` regarded as a bounded uniformly continuous function. Then {lean}`u` is $`w`
times the solution with data $`(f, g')` of the conjugated terminal-value problem for bounded
uniformly continuous terminal data. -/
theorem exp_mul_euclideanTerminalSolutionBUC_weightedCoeff_eq (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) * v (slabMk y s))
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (g' : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (hg' : ∀ x, (g' : EuclideanSpace ℝ ι →ᵇ ℝ) x = g x)
    (hP : ∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t +
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t))
    (hfin : ∀ x, u x T = exp (ℓ x) * g x) (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T) :
    exp (ℓ x) * euclideanTerminalSolutionBUC hα₀ hα₁ hT a
      (euclideanWeightedFirstOrderCoeff a b dℓ) (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ)
      ha (f, g') (slabMk x t) = u x t := by
  have hv := (eq_euclideanTerminalDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ v hu f
    g).2 ⟨hP, hfin⟩
  rw [euclideanTerminalSolutionBUC_apply_of_ckHolderSpace hα₀ hα₁ hT ha f g' g hg', ← hv,
    valueL_apply, hu]

/-- *Uniqueness of the weighted terminal solution operator.* Let $`w = \exp \mathcal{l}` be a
spatial weight as in {name}`eq_euclideanInitialDataCLE_symm_iff_exp_mul`. A continuous linear map
{lean}`L` from $`C_b^{\alpha,\alpha/2} \times \mathrm{BUC}` to the bounded continuous functions on
the slab that recovers $`v` from the data $`(f, g)` of every classical solution $`u = w v` of
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = w f`,
$`u(\cdot, T) = w g`, with $`v \in C_b^{2+\alpha,1+\alpha/2}` and $`g \in C_b^{2,\alpha}`, is the
solution operator of the conjugated terminal-value problem for bounded uniformly continuous terminal
data. -/
theorem eq_euclideanTerminalSolutionBUC_weightedCoeff (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (L : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        (slab (E := EuclideanSpace ℝ ι) 0 T →ᵇ ℝ))
    (hL : ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
      (g' : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
      (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) (u : EuclideanSpace ℝ ι → ℝ → ℝ),
      (∀ x, (g' : EuclideanSpace ℝ ι →ᵇ ℝ) x = g x) →
      (∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) * v (slabMk y s)) →
      (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t +
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t)) →
      (∀ x, u x T = exp (ℓ x) * g x) → L (f, g') = valueL v) :
    L = euclideanTerminalSolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
      (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha := by
  refine eq_euclideanTerminalSolutionBUC hα₀ hα₁ hT ha L fun f g' v hPv hg' ↦ ?_
  -- A classical solution of the conjugated problem, extended in time and multiplied by the
  -- weight, is a classical solution of the weighted problem whose terminal datum is its trace.
  set g := spatialTraceL ⟨T, right_mem_Icc.2 hT.le⟩ v
  have hv : v = (euclideanTerminalDataCLE hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
      (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha).symm (f, g) := by
    rw [ContinuousLinearEquiv.eq_symm_apply, euclideanTerminalDataCLE_apply, hPv]
  have hu (y : EuclideanSpace ℝ ι) (s : Icc (0 : ℝ) T) :
      exp (ℓ y) * timeExtension hT.le v y s = exp (ℓ y) * v (slabMk y s) := by
    rw [timeExtension_of_mem]
  obtain ⟨hP, hfin⟩ := (eq_euclideanTerminalDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ
    hd2ℓ v (u := fun y s ↦ exp (ℓ y) * timeExtension hT.le v y s) hu f g).1 hv
  exact hL f g g' v _ (fun x ↦ by rw [hg', spatialTraceL_apply]) hu hP hfin

/-- *Comparison with classical weighted terminal solutions.* Let $`w = \exp \mathcal{l}` be a
spatial weight as in {name}`eq_euclideanInitialDataCLE_symm_iff_exp_mul`, let
$`f \in C_b^{\alpha,\alpha/2}` and let {lean}`g` be bounded and uniformly continuous. Let
$`u = \exp \mathcal{l} \cdot V`, where $`V` is the extended solution of the conjugated
terminal-value problem $`P_{\mathrm{back},w} V = f`, $`V(\cdot, T) = g`. Let
$`u' = \exp \mathcal{l} \cdot v` with $`v \in C_b^{2+\alpha,1+\alpha/2}` be a classical solution of
$`\partial_t u' + a^{ij} \partial_i \partial_j u' + b^i \partial_i u' + c u' = \exp \ell \cdot f`,
$`u'(\cdot, T) = \exp \mathcal{l} \cdot g'`, where $`g' \in C_b^{2,\alpha}` satisfies
$`|g - g'| \le \delta`. Then
$`|u(x, t) - u'(x, t)| \le \exp (\mathcal{l} x) \exp (\|c_w\| T) (1 + T) \delta`. -/
theorem abs_sub_le_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) *
      euclideanTerminalSolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha (f, g) (slabMk y s))
    (g' : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) {δ : ℝ}
    (hg' : ∀ x, |(g : EuclideanSpace ℝ ι →ᵇ ℝ) x - g' x| ≤ δ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) {u' : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu' : ∀ y (s : Icc (0 : ℝ) T), u' y s = exp (ℓ y) * v (slabMk y s))
    (hP : ∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u' x) (Icc 0 T) t +
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u' y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u' y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u' x t) = exp (ℓ x) * f (slabMk x t))
    (hfin : ∀ x, u' x T = exp (ℓ x) * g' x) (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T) :
    |u x t - u' x t| ≤ exp (ℓ x) *
      (Real.exp (‖euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ‖ * T) * (1 + T) * δ) := by
  -- The classical solution `u'` is `exp ℓ` times the classical solution of the conjugated problem.
  have hv := (eq_euclideanTerminalDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ v hu' f
    g').2 ⟨hP, hfin⟩
  rw [hu x t, hu' x t, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), hv]
  exact mul_le_mul_of_nonneg_left
    (abs_euclideanTerminalSolutionBUC_apply_sub_le hα₀ hα₁ hT ha f g g' hg' _) (exp_pos _).le

/-- *The weighted terminal solution solves the equation.* If the terminal datum {lean}`g` of
{name}`abs_sub_le_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC` is a bounded $`C^{2,\alpha}`
function {lean}`g'`, then $`u = \exp \mathcal{l} \cdot V` satisfies
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = \exp \ell \cdot f`
pointwise on the slab, with the derivatives of {lean}`u` taken by {name}`derivWithin` and
{name}`fderiv`. -/
theorem derivWithin_add_eq_exp_mul_of_eq_exp_mul_euclideanTerminalSolutionBUC
    (hℓ : ContDiff ℝ 2 ℓ) (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) *
      euclideanTerminalSolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha (f, g) (slabMk y s))
    (g' : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (hg' : ∀ x, (g : EuclideanSpace ℝ ι →ᵇ ℝ) x = g' x)
    (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T) :
    derivWithin (u x) (Icc 0 T) t +
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t) := by
  have hu' (y : EuclideanSpace ℝ ι) (s : Icc (0 : ℝ) T) : u y s = exp (ℓ y) *
      (euclideanTerminalDataCLE hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha).symm (f, g') (slabMk y s) := by
    rw [hu, euclideanTerminalSolutionBUC_apply_of_ckHolderSpace hα₀ hα₁ hT ha f g g' hg',
      valueL_apply]
  exact ((eq_euclideanTerminalDataCLE_symm_iff_exp_mul hα₀ hα₁ hT b c ha hℓ hdℓ hd2ℓ _ hu' f
    g').1 rfl).1 x t

end Solution

/-! ### The uniform bound -/

section Bound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The uniform bound in the weighted uniform norm.* For $`0 < \alpha < 1`, a bound {lean}`K` on
the Hölder norms of the coefficients, a bound {lean}`L` on the Hölder norms of the derivatives
$`\partial_i \ell`, $`\partial_i \partial_j \ell` of the logarithm of the weight and a bound
{lean}`T₀` on the horizon, the solution operators of the conjugated problems for bounded uniformly
continuous initial data on $`\mathbb{R}^n \times [0, T]`, $`T \le T_0`, are bounded uniformly. Thus
$`v`, the value of {name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC` at $`(f, g)`
satisfies $`\sup |v| \le C \max(\|f\|_{\alpha,\mathrm{par}}, \sup |g|)`, that is,
$`\sup |u / w| \le C \max(\|f\|_{\alpha,\mathrm{par}}, \sup |g|)` for $`u = w v`. The constant does
not depend on the ellipticity constant, and the weight itself enters only through {lean}`L`. -/
theorem exists_norm_euclideanCauchySolutionBUC_weightedCoeff_le (hα₀ : 0 < α) (hα₁ : α < 1)
    (K L T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
        (d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
        (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        (∀ i, ‖dℓ i‖ ≤ L) → (∀ i j, ‖d2ℓ i j‖ ≤ L) →
        ‖euclideanCauchySolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
          (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha‖ ≤ C := by
  set K' : ℝ := K + Fintype.card ι * (Fintype.card ι * (K * (L + L * L))) +
    Fintype.card ι * (K * L)
  refine ⟨exp (K' * T₀) * (1 + T₀), by positivity,
    fun T hT hTT₀ a b c dℓ d2ℓ ha hak hbk hck hdℓ hd2ℓ ↦ ?_⟩
  have hc := norm_euclideanWeightedZerothOrderCoeff_le_of_le hak hbk hck hdℓ hd2ℓ
  have hTT₀' : (T : ℝ) ≤ T₀ := hTT₀
  refine (norm_euclideanCauchySolutionBUC_le hα₀ hα₁ hT ha).trans ?_
  gcongr

/-- *The uniform bound for the weighted terminal-value problem.* Under the bounds of
{name}`exists_norm_euclideanCauchySolutionBUC_weightedCoeff_le`, the solution operators of the
conjugated terminal-value problems for bounded uniformly continuous terminal data on
$`\mathbb{R}^n \times [0, T]`, $`T \le T_0`, are bounded uniformly:
$`\sup |u / w| \le C \max(\|f\|_{\alpha,\mathrm{par}}, \sup |g|)` for $`u = w V` with $`V`, the
value of {name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC` at $`(f, g)`. -/
theorem exists_norm_euclideanTerminalSolutionBUC_weightedCoeff_le (hα₀ : 0 < α) (hα₁ : α < 1)
    (K L T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
        (d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
        (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        (∀ i, ‖dℓ i‖ ≤ L) → (∀ i j, ‖d2ℓ i j‖ ≤ L) →
        ‖euclideanTerminalSolutionBUC hα₀ hα₁ hT a (euclideanWeightedFirstOrderCoeff a b dℓ)
          (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha‖ ≤ C := by
  set K' : ℝ := K + Fintype.card ι * (Fintype.card ι * (K * (L + L * L))) +
    Fintype.card ι * (K * L)
  refine ⟨exp (K' * T₀) * (1 + T₀), by positivity,
    fun T hT hTT₀ a b c dℓ d2ℓ ha hak hbk hck hdℓ hd2ℓ ↦ ?_⟩
  have hc := norm_euclideanWeightedZerothOrderCoeff_le_of_le hak hbk hck hdℓ hd2ℓ
  have hTT₀' : (T : ℝ) ≤ T₀ := hTT₀
  refine (norm_euclideanTerminalSolutionBUC_le hα₀ hα₁ hT ha).trans ?_
  gcongr

end Bound

end TauCeti.ParabolicC2HolderSpace
