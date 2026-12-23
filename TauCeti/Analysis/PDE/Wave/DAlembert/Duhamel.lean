/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.ParametricFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The inhomogeneous one-dimensional wave equation

This file solves the Cauchy problem for the one-dimensional wave equation with a forcing term,

$`\partial_t^2 u = \partial_x^2 u + G`, $`u(0, x) = f(x)`, $`\partial_t u(0, x) = g(x)`,

by d'Alembert's formula for the data and *Duhamel's formula* for the forcing,

$`u(t, x) = \operatorname{dAlembert}(f, g, t, x) + \frac{1}{2} \int_0^t \int_{x - (t - s)}^{x + (t - s)} G(s, y) \, dy \, ds`.

The second term, {forward}`TauCeti.PDE.dAlembertDuhamel` of $`G`, superposes d'Alembert's formulas
with zero displacement and velocity $`G(s, \cdot)`, started at each time $`s`
({forward}`TauCeti.PDE.dAlembertDuhamel_eq_integral_dAlembert`); it is the integral of $`G / 2` over
the characteristic triangle with apex $`(t, x)` and base the interval between $`x - t` and $`x + t`
at time $`0`, for either sign of $`t`. The conventions are those of
{module}`TauCeti.Analysis.PDE.Wave.DAlembert.Basic`: functions take the time first, take values in a
real Banach space, and classical solutions are $`C^2` on the whole space-time plane.

* *Existence.* For $`G` continuous with a continuous spatial derivative,
  {forward}`TauCeti.PDE.dAlembertDuhamel` of $`G` is $`C^2`, solves
  $`\partial_t^2 u = \partial_x^2 u + G` and has zero initial data; together with d'Alembert's
  formula it solves the Cauchy problem. No derivative of $`G` in time is needed.
* *Representation, uniqueness and finite speed of propagation.* Every $`C^2` solution is the sum
  of d'Alembert's formula for its own data and Duhamel's formula for its forcing, with no
  regularity assumption on $`G`. Hence $`u(t, x)` depends only on the data on $`[x - |t|, x + |t|]`
  and on the forcing on the characteristic triangle between $`(t, x)` and time $`0`.
* *Bound.* If $`\|G\| \le K` on that triangle, then
  $`\|\operatorname{dAlembertDuhamel}(G, t, x)\| \le t^2 K / 2`. The real-valued constant forcing
  $`G = K`, with solution $`u = t^2 K / 2`, attains it.
* *Superposition.* Duhamel's formula is linear in the forcing:
  {forward (full := TauCeti.PDE.dAlembertDuhamel_smul)}`dAlembertDuhamel_smul`, and
  {forward (full := TauCeti.PDE.dAlembertDuhamel_add)}`dAlembertDuhamel_add` for continuous
  forcings.

## The argument

Writing $`P(s, z) = \int_0^z G(s, y) dy`, Duhamel's formula is half the integral
$`\int_0^t (P(s, x + (t - s)) - P(s, x - (t - s))) ds` along the two characteristics through
$`(t, x)`. Both its integrand and its upper limit depend on $`t`, and the Leibniz integral rule
({name}`intervalIntegral.hasDerivAt_parametric_primitive_comp`) differentiates such integrals of the
form $`\int_0^t (k(s, x + (t - s)) + c k(s, x - (t - s))) ds`. The derivatives are integrals of the
same form, with $`k` replaced by its spatial derivative and, in time, the boundary term
$`(1 + c) k(t, x)`. Applied to $`P` and then to $`G`, this gives

$`\partial_t w = \frac{1}{2} \int_0^t (G(s, x + (t - s)) + G(s, x - (t - s))) \, ds`,
$`\partial_x w = \frac{1}{2} \int_0^t (G(s, x + (t - s)) - G(s, x - (t - s))) \, ds`,

and, with $`G'` the spatial derivative of $`G`,
$`\partial_t^2 w = G + \frac{1}{2} \int_0^t (G'(\ldots) - G'(\ldots)) \, ds` while $`\partial_x^2 w`
is the same integral without the boundary term $`G(t, x)`. The partial derivatives are jointly
continuous, so Mathlib's criterion {name}`hasStrictFDerivAt_uncurry_coprod` makes $`w` jointly
$`C^2`. When $`G` has a continuous spatial derivative, the representation therefore reduces to the
homogeneous equation, {name}`TauCeti.PDE.eq_dAlembert_of_deriv_deriv_eq`, applied to $`u - w`. For a
general $`C^2` solution $`u`, the forcing $`G` is only continuous, but the spatial primitive
$`Q(t, x) = \int_0^x u(t, y) dy` solves the forced equation with forcing
$`\int_0^x G(t, y) \, dy - \partial_x u(t, 0)`, whose spatial derivative is $`G`. Differentiating
the representation of $`Q` in $`x` gives that of $`u`.

## Main declarations

All declarations are in the TauCeti.PDE namespace.

* {forward (full := TauCeti.PDE.dAlembertDuhamel)}`dAlembertDuhamel`: Duhamel's formula for the
  forcing, and
  {forward (full := TauCeti.PDE.dAlembertDuhamel_eq_integral_dAlembert)}`dAlembertDuhamel_eq_integral_dAlembert`,
  Duhamel's principle.
* {forward (full := TauCeti.PDE.dAlembertDuhamel_smul)}`dAlembertDuhamel_smul`,
  {forward (full := TauCeti.PDE.dAlembertDuhamel_add)}`dAlembertDuhamel_add`: superposition of
  forcings.
* {forward (full := TauCeti.PDE.hasDerivAt_dAlembertDuhamel_time)}`hasDerivAt_dAlembertDuhamel_time`,
  {forward (full := TauCeti.PDE.hasDerivAt_dAlembertDuhamel_space)}`hasDerivAt_dAlembertDuhamel_space`:
  its first derivatives.
* {forward (full := TauCeti.PDE.contDiff_dAlembertDuhamel)}`contDiff_dAlembertDuhamel`,
  {forward (full := TauCeti.PDE.deriv_deriv_dAlembertDuhamel)}`deriv_deriv_dAlembertDuhamel`,
  {forward (full := TauCeti.PDE.dAlembertDuhamel_time_zero)}`dAlembertDuhamel_time_zero`,
  {forward (full := TauCeti.PDE.deriv_dAlembertDuhamel_zero)}`deriv_dAlembertDuhamel_zero`: it is a
  classical solution with zero initial data.
* {forward (full := TauCeti.PDE.deriv_deriv_dAlembert_add_dAlembertDuhamel)}`deriv_deriv_dAlembert_add_dAlembertDuhamel`:
  d'Alembert's and Duhamel's formulas together solve the forced equation; their initial data come
  from {name (full := TauCeti.PDE.dAlembert_time_zero)}`dAlembert_time_zero`,
  {name (full := TauCeti.PDE.deriv_dAlembert_zero)}`deriv_dAlembert_zero`,
  {forward (full := TauCeti.PDE.dAlembertDuhamel_time_zero)}`dAlembertDuhamel_time_zero` and
  {forward (full := TauCeti.PDE.deriv_dAlembertDuhamel_zero)}`deriv_dAlembertDuhamel_zero`.
* {forward (full := TauCeti.PDE.eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq)}`eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq`:
  every classical solution is given by these formulas.
* {forward (full := TauCeti.PDE.eq_of_deriv_deriv_eq_add_of_eqOn_initial)}`eq_of_deriv_deriv_eq_add_of_eqOn_initial`,
  {forward (full := TauCeti.PDE.eq_of_deriv_deriv_eq_add_of_eq_initial)}`eq_of_deriv_deriv_eq_add_of_eq_initial`:
  the domain of dependence and uniqueness.
* {forward (full := TauCeti.PDE.norm_dAlembertDuhamel_le)}`norm_dAlembertDuhamel_le`: the bound
  $`t^2 K / 2`.
* {forward (full := TauCeti.PDE.continuous_uncurry_of_deriv_deriv_eq_add)}`continuous_uncurry_of_deriv_deriv_eq_add`:
  the forcing of a classical solution is continuous.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 2.4.2 (the nonhomogeneous
  problem and Duhamel's principle).
* F. John, _Partial Differential Equations_, 4th ed., Chapter 2, Section 1.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set Function MeasureTheory intervalIntegral
open scoped Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Duhamel's formula -/

section Duhamel

variable {G G' : ℝ → ℝ → F} {t x : ℝ}

/-- *Duhamel's formula* for the one-dimensional wave equation with forcing {lean}`G`:
$`\operatorname{dAlembertDuhamel}(G, t, x) = \frac{1}{2} \int_0^t \int_{x - (t - s)}^{x + (t - s)} G(s, y) \, dy \, ds`,
the integral of $`G / 2` over the characteristic triangle with apex $`(t, x)` and base at time $`0`.
For {lean}`G` continuous with a continuous spatial derivative, it is a $`C^2` solution of
$`\partial_t^2 u = \partial_x^2 u + G` with zero initial data ({forward}`contDiff_dAlembertDuhamel`,
{forward}`deriv_deriv_dAlembertDuhamel`). -/
def dAlembertDuhamel (G : ℝ → ℝ → F) (t x : ℝ) : F :=
  (2 : ℝ)⁻¹ • ∫ s in 0..t, ∫ y in x - (t - s)..x + (t - s), G s y

theorem dAlembertDuhamel_def (G : ℝ → ℝ → F) (t x : ℝ) :
    dAlembertDuhamel G t x =
      (2 : ℝ)⁻¹ • ∫ s in 0..t, ∫ y in x - (t - s)..x + (t - s), G s y :=
  (rfl)

/-- *Duhamel's principle.* Duhamel's formula superposes d'Alembert's formulas with zero displacement
and velocity $`G(s, \cdot)`, evaluated at the elapsed time $`t - s`. When every slice $`G(s, \cdot)`
is $`C^1`, these are classical solutions of the homogeneous wave equation started at time $`s`. -/
theorem dAlembertDuhamel_eq_integral_dAlembert (G : ℝ → ℝ → F) (t x : ℝ) :
    dAlembertDuhamel G t x = ∫ s in 0..t, dAlembert 0 (G s) (t - s) x := by
  simp [dAlembertDuhamel_def, dAlembert_def]

/-- At time zero, Duhamel's formula vanishes. -/
@[simp]
theorem dAlembertDuhamel_time_zero (G : ℝ → ℝ → F) (x : ℝ) : dAlembertDuhamel G 0 x = 0 := by
  simp [dAlembertDuhamel_def]

/-- Without forcing, Duhamel's formula vanishes. -/
@[simp]
theorem dAlembertDuhamel_zero : dAlembertDuhamel (0 : ℝ → ℝ → F) = 0 := by
  ext t x
  simp [dAlembertDuhamel_def]

/-- Duhamel's formula commutes with real scalar multiplication of the forcing. -/
@[simp]
theorem dAlembertDuhamel_smul (c : ℝ) (G : ℝ → ℝ → F) :
    dAlembertDuhamel (c • G) = c • dAlembertDuhamel G := by
  ext t x
  simp [dAlembertDuhamel_def, intervalIntegral.integral_smul, smul_comm c]

/-- *The domain of dependence.* Duhamel's formula at $`(t, x)` only depends on the forcing on the
characteristic triangle with apex $`(t, x)` and base at time $`0`: the points $`(s, y)` with $`s`
between $`0` and {lean}`t` and $`y` between $`x - (t - s)` and $`x + (t - s)`. -/
theorem dAlembertDuhamel_congr
    (hG : ∀ s ∈ uIcc 0 t, EqOn (G s) (G' s) (uIcc (x - (t - s)) (x + (t - s)))) :
    dAlembertDuhamel G t x = dAlembertDuhamel G' t x := by
  rw [dAlembertDuhamel_def, dAlembertDuhamel_def,
    integral_congr fun s hs ↦ integral_congr (hG s hs)]

/-- *A priori bound.* If $`\|G\| \le K` on the characteristic triangle with apex $`(t, x)` and base
at time $`0`, then $`\|\operatorname{dAlembertDuhamel}(G, t, x)\| \le t^2 K / 2`. For real-valued
forcing, the constant forcing $`G = K` attains the bound. -/
theorem norm_dAlembertDuhamel_le {K : ℝ}
    (hG : ∀ s ∈ uIcc 0 t, ∀ y ∈ uIcc (x - (t - s)) (x + (t - s)), ‖G s y‖ ≤ K) :
    ‖dAlembertDuhamel G t x‖ ≤ t ^ 2 / 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hG t right_mem_uIcc x (by simp))
  have hinner : ∀ s ∈ Ι (0 : ℝ) t,
      ‖∫ y in x - (t - s)..x + (t - s), G s y‖ ≤ 2 * K * |t - s| := by
    intro s hs
    calc ‖∫ y in x - (t - s)..x + (t - s), G s y‖
        ≤ K * |x + (t - s) - (x - (t - s))| := norm_integral_le_of_norm_le_const
          fun y hy ↦ hG s (uIoc_subset_uIcc hs) y (uIoc_subset_uIcc hy)
      _ = 2 * K * |t - s| := by
        rw [show x + (t - s) - (x - (t - s)) = 2 * (t - s) by ring, abs_mul, abs_two]
        ring
  have habs : |(∫ s in (0 : ℝ)..t, |t - s|)| = t ^ 2 / 2 := by
    rw [integral_comp_sub_left (fun u ↦ |u|), sub_self, sub_zero]
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    rcases le_total 0 t with ht | ht
    · simp [integral_congr fun _ hu ↦ abs_of_nonneg (uIcc_of_le ht ▸ hu).1, ht2]
    · rw [integral_congr fun _ hu ↦ abs_of_nonpos (uIcc_of_ge ht ▸ hu).2,
        intervalIntegral.integral_neg]
      simp [ht2]
  have houter := norm_integral_le_abs_of_norm_le (μ := volume)
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ hinner))
    ((by fun_prop : Continuous fun s : ℝ ↦ 2 * K * |t - s|).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity),
    habs] at houter
  rw [dAlembertDuhamel_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

end Duhamel

/-! ### Integrals along the characteristics -/

section Characteristic

/-- The integral $`\int_0^t (k(s, x + (t - s)) + c k(s, x - (t - s))) ds` along the two
characteristics through $`(t, x)`. Duhamel's formula and its first derivatives are of this form. -/
private def charIntegral (c : ℝ) (k : ℝ → ℝ → F) (t x : ℝ) : F :=
  ∫ s in 0..t, (k s (x + (t - s)) + c • k s (x - (t - s)))

private theorem charIntegral_one (k : ℝ → ℝ → F) (t x : ℝ) :
    charIntegral 1 k t x = ∫ s in 0..t, (k s (x + (t - s)) + k s (x - (t - s))) := by
  simp [charIntegral]

private theorem charIntegral_neg_one (k : ℝ → ℝ → F) (t x : ℝ) :
    charIntegral (-1) k t x = ∫ s in 0..t, (k s (x + (t - s)) - k s (x - (t - s))) := by
  simp [charIntegral, sub_eq_add_neg]

variable {k k' : ℝ → ℝ → F}

/-- The integrand of {name}`charIntegral`, as a function of the space-time point and of $`s`, is
jointly continuous. -/
private theorem continuous_charIntegrand (c : ℝ) (hk : Continuous (uncurry k)) :
    Continuous fun q : (ℝ × ℝ) × ℝ ↦
      k q.2 (q.1.2 + (q.1.1 - q.2)) + c • k q.2 (q.1.2 - (q.1.1 - q.2)) := by
  have h₁ : Continuous fun q : (ℝ × ℝ) × ℝ ↦ k q.2 (q.1.2 + (q.1.1 - q.2)) :=
    hk.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2 + (q.1.1 - q.2)))
  have h₂ : Continuous fun q : (ℝ × ℝ) × ℝ ↦ k q.2 (q.1.2 - (q.1.1 - q.2)) :=
    hk.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2 - (q.1.1 - q.2)))
  exact h₁.add (h₂.const_smul c)

private theorem continuous_charIntegral (c : ℝ) (hk : Continuous (uncurry k)) :
    Continuous (uncurry (charIntegral c k)) :=
  continuous_parametric_intervalIntegral_of_continuous (continuous_charIntegrand c hk)
    continuous_fst

variable [CompleteSpace F]

/-- The time derivative of {name}`charIntegral`: the boundary term $`(1 + c) k(t, x)` at $`s = t`
plus the integral of the time derivative of the integrand. -/
private theorem hasDerivAt_charIntegral_time (c : ℝ) (hk : Continuous (uncurry k))
    (hk' : Continuous (uncurry k')) (hd : ∀ s z, HasDerivAt (k s) (k' s z) z) (t x : ℝ) :
    HasDerivAt (fun r ↦ charIntegral c k r x) ((1 + c) • k t x + charIntegral (-c) k' t x) t := by
  have hderiv (r s : ℝ) : HasDerivAt (fun r ↦ k s (x + (r - s)) + c • k s (x - (r - s)))
      (k' s (x + (r - s)) + (-c) • k' s (x - (r - s))) r := by
    have h₁ : HasDerivAt (fun r ↦ x + (r - s)) 1 r := ((hasDerivAt_id r).sub_const s).const_add x
    have h₂ : HasDerivAt (fun r ↦ x - (r - s)) (-1) r := ((hasDerivAt_id r).sub_const s).const_sub x
    exact (((hd s _).scomp r h₁).add (((hd s _).scomp r h₂).const_smul c)).congr_deriv
      (by module)
  have h := hasDerivAt_parametric_primitive_comp
    (f := fun r s ↦ k s (x + (r - s)) + c • k s (x - (r - s)))
    (f' := fun r s ↦ k' s (x + (r - s)) + (-c) • k' s (x - (r - s))) 0
    ((continuous_charIntegrand c hk).comp (by fun_prop :
      Continuous fun q : ℝ × ℝ ↦ ((q.1, x), q.2))) hderiv
    ((continuous_charIntegrand (-c) hk').comp (by fun_prop :
      Continuous fun q : ℝ × ℝ ↦ ((q.1, x), q.2))) (hasDerivAt_id t)
  refine h.congr_deriv ?_
  simp only [id_eq, sub_self, add_zero, sub_zero, one_smul, charIntegral]
  module

/-- The space derivative of {name}`charIntegral`: the integral of the space derivative of the
integrand. -/
private theorem hasDerivAt_charIntegral_space (c : ℝ) (hk : Continuous (uncurry k))
    (hk' : Continuous (uncurry k')) (hd : ∀ s z, HasDerivAt (k s) (k' s z) z) (t x : ℝ) :
    HasDerivAt (charIntegral c k t) (charIntegral c k' t x) x := by
  have hderiv (y s : ℝ) : HasDerivAt (fun y ↦ k s (y + (t - s)) + c • k s (y - (t - s)))
      (k' s (y + (t - s)) + c • k' s (y - (t - s))) y := by
    have h₁ : HasDerivAt (fun y ↦ y + (t - s)) 1 y := (hasDerivAt_id y).add_const _
    have h₂ : HasDerivAt (fun y ↦ y - (t - s)) 1 y := (hasDerivAt_id y).sub_const _
    exact (((hd s _).scomp y h₁).add (((hd s _).scomp y h₂).const_smul c)).congr_deriv
      (by module)
  have h := hasDerivAt_parametric_primitive_comp (c := fun _ ↦ t)
    (f := fun y s ↦ k s (y + (t - s)) + c • k s (y - (t - s)))
    (f' := fun y s ↦ k' s (y + (t - s)) + c • k' s (y - (t - s))) 0
    ((continuous_charIntegrand c hk).comp (by fun_prop :
      Continuous fun q : ℝ × ℝ ↦ ((t, q.1), q.2))) hderiv
    ((continuous_charIntegrand c hk').comp (by fun_prop :
      Continuous fun q : ℝ × ℝ ↦ ((t, q.1), q.2))) (hasDerivAt_const x t)
  refine h.congr_deriv ?_
  simp [charIntegral]

/-- {name}`charIntegral` is jointly strictly differentiable, with the partial derivatives of
{name}`hasDerivAt_charIntegral_time` and {name}`hasDerivAt_charIntegral_space`. -/
private theorem hasStrictFDerivAt_charIntegral (c : ℝ) (hk : Continuous (uncurry k))
    (hk' : Continuous (uncurry k')) (hd : ∀ s z, HasDerivAt (k s) (k' s z) z) (p : ℝ × ℝ) :
    HasStrictFDerivAt (uncurry (charIntegral c k))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((1 + c) • k p.1 p.2 + charIntegral (-c) k' p.1 p.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (charIntegral c k' p.1 p.2)) p := by
  have hc₁ : Continuous fun q : ℝ × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ
      ((1 + c) • k q.1 q.2 + charIntegral (-c) k' q.1 q.2) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ F).continuous.comp
      ((hk.const_smul _).add (continuous_charIntegral (-c) hk'))
  have hc₂ : Continuous fun q : ℝ × ℝ ↦
      ContinuousLinearMap.toSpanSingleton ℝ (charIntegral c k' q.1 q.2) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ F).continuous.comp (continuous_charIntegral c hk')
  have h := hasStrictFDerivAt_uncurry_coprod (u := p) (f := charIntegral c k)
    (f₁ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ
      ((1 + c) • k t x + charIntegral (-c) k' t x))
    (f₂ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (charIntegral c k' t x))
    (Filter.Eventually.of_forall fun q ↦
      (hasDerivAt_charIntegral_time c hk hk' hd q.1 q.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun q ↦
      (hasDerivAt_charIntegral_space c hk hk' hd q.1 q.2).hasFDerivAt)
    hc₁.continuousAt hc₂.continuousAt
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [Function.HasUncurry.uncurry, smul_add, add_assoc])

/-- {name}`charIntegral` is $`C^1` on space-time. -/
private theorem contDiff_charIntegral (c : ℝ) (hk : Continuous (uncurry k))
    (hk' : Continuous (uncurry k')) (hd : ∀ s z, HasDerivAt (k s) (k' s z) z) :
    ContDiff ℝ 1 (uncurry (charIntegral c k)) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_,
    (contDiff_zero.1 (contDiff_const.smulRight (contDiff_zero.2
        ((hk.const_smul _).add (continuous_charIntegral (-c) hk'))))).add
      (contDiff_zero.1 (contDiff_const.smulRight (contDiff_zero.2
        (continuous_charIntegral c hk')))),
    fun p ↦ (hasStrictFDerivAt_charIntegral c hk hk' hd p).hasFDerivAt⟩

end Characteristic

/-! ### Duhamel's formula solves the forced wave equation -/

section Solution

variable {G : ℝ → ℝ → F}

/-- The integral of a continuous slice {lean}`G s` between $`x - (t - s)` and $`x + (t - s)` is the
difference of the values of its spatial primitive $`z \mapsto \int_0^z G(s, y) dy` at the two
endpoints. -/
private theorem integral_slice_eq_sub (hG : Continuous (uncurry G)) (s t x : ℝ) :
    ∫ y in x - (t - s)..x + (t - s), G s y =
      (∫ y in 0..x + (t - s), G s y) - ∫ y in 0..x - (t - s), G s y :=
  (integral_interval_sub_left ((hG.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
    ((hG.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)).symm

/-- Duhamel's formula is half the characteristic integral of the spatial primitive of {lean}`G`. -/
private theorem dAlembertDuhamel_eq_charIntegral (hG : Continuous (uncurry G)) (t x : ℝ) :
    dAlembertDuhamel G t x =
      (2 : ℝ)⁻¹ • charIntegral (-1) (fun s z ↦ ∫ y in 0..z, G s y) t x := by
  rw [dAlembertDuhamel_def, charIntegral_neg_one]
  congr 1
  exact integral_congr fun s _ ↦ integral_slice_eq_sub hG s t x

/-- *Superposition.* For continuous forcings, Duhamel's formula is additive in the forcing. -/
theorem dAlembertDuhamel_add {G' : ℝ → ℝ → F} (hG : Continuous (uncurry G))
    (hG' : Continuous (uncurry G')) :
    dAlembertDuhamel (G + G') = dAlembertDuhamel G + dAlembertDuhamel G' := by
  have hint {H : ℝ → ℝ → F} (hH : Continuous (uncurry H)) (t x : ℝ) :
      IntervalIntegrable (fun s ↦ ∫ y in x - (t - s)..x + (t - s), H s y) volume 0 t := by
    have hP : Continuous fun p : ℝ × ℝ ↦ ∫ y in 0..p.2, H p.1 y :=
      continuous_parametric_primitive_of_continuous hH
    rw [funext fun s ↦ integral_slice_eq_sub hH s t x]
    exact ((hP.comp (by fun_prop : Continuous fun s ↦ (s, x + (t - s)))).sub
      (hP.comp (by fun_prop : Continuous fun s ↦ (s, x - (t - s))))).intervalIntegrable 0 t
  ext t x
  simp only [dAlembertDuhamel_def, Pi.add_apply, ← smul_add]
  rw [← integral_add (hint hG t x) (hint hG' t x)]
  exact congrArg _ (integral_congr fun s _ ↦ integral_add
    ((hG.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
    ((hG'.comp (Continuous.prodMk_right s)).intervalIntegrable _ _))

variable [CompleteSpace F]

/-- The spatial primitive $`z \mapsto \int_0^z G(s, y) dy` of a continuous {lean}`G` has derivative
$`G(s, z)`. -/
private theorem hasDerivAt_spatialPrimitive (hG : Continuous (uncurry G)) (s z : ℝ) :
    HasDerivAt (fun z ↦ ∫ y in 0..z, G s y) (G s z) z :=
  ((hG.comp (Continuous.prodMk_right s)).integral_hasStrictDerivAt 0 z).hasDerivAt

/-- The time derivative of Duhamel's formula:
$`\partial_t w(t, x) = \frac{1}{2} \int_0^t (G(s, x + (t - s)) + G(s, x - (t - s))) \, ds`. -/
theorem hasDerivAt_dAlembertDuhamel_time (hG : Continuous (uncurry G)) (t x : ℝ) :
    HasDerivAt (fun s ↦ dAlembertDuhamel G s x)
      ((2 : ℝ)⁻¹ • ∫ s in 0..t, (G s (x + (t - s)) + G s (x - (t - s)))) t := by
  simp only [dAlembertDuhamel_eq_charIntegral hG]
  refine ((hasDerivAt_charIntegral_time (-1) (k := fun s z ↦ ∫ y in 0..z, G s y)
    (continuous_parametric_primitive_of_continuous hG) hG (hasDerivAt_spatialPrimitive hG)
    t x).const_smul (2 : ℝ)⁻¹).congr_deriv ?_
  rw [neg_neg, charIntegral_one, add_neg_cancel, zero_smul, zero_add]

/-- The space derivative of Duhamel's formula:
$`\partial_x w(t, x) = \frac{1}{2} \int_0^t (G(s, x + (t - s)) - G(s, x - (t - s))) \, ds`. -/
theorem hasDerivAt_dAlembertDuhamel_space (hG : Continuous (uncurry G)) (t x : ℝ) :
    HasDerivAt (dAlembertDuhamel G t)
      ((2 : ℝ)⁻¹ • ∫ s in 0..t, (G s (x + (t - s)) - G s (x - (t - s)))) x := by
  rw [funext (dAlembertDuhamel_eq_charIntegral hG t), ← charIntegral_neg_one]
  exact (hasDerivAt_charIntegral_space (-1) (k := fun s z ↦ ∫ y in 0..z, G s y)
    (continuous_parametric_primitive_of_continuous hG) hG (hasDerivAt_spatialPrimitive hG)
    t x).const_smul _

/-- At time zero, the time derivative of Duhamel's formula vanishes. -/
@[simp]
theorem deriv_dAlembertDuhamel_zero (hG : Continuous (uncurry G)) (x : ℝ) :
    deriv (fun t ↦ dAlembertDuhamel G t x) 0 = 0 := by
  simp [(hasDerivAt_dAlembertDuhamel_time hG 0 x).deriv]

variable (hG : Continuous (uncurry G)) (hGd : ∀ s, Differentiable ℝ (G s))
  (hGd' : Continuous (uncurry fun s ↦ deriv (G s)))
include hG hGd hGd'

/-- If {lean}`G` is continuous with a continuous spatial derivative, Duhamel's formula is $`C^2` on
space-time. No derivative of {lean}`G` in time is needed. -/
theorem contDiff_dAlembertDuhamel : ContDiff ℝ 2 (uncurry (dAlembertDuhamel G)) := by
  have hd (s z : ℝ) : HasDerivAt (G s) (deriv (G s) z) z := (hGd s z).hasDerivAt
  rw [← one_add_one_eq_two]
  refine (contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 : ℝ)⁻¹ • charIntegral 1 G p.1 p.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((2 : ℝ)⁻¹ • charIntegral (-1) G p.1 p.2),
    (contDiff_const.smulRight ((contDiff_charIntegral 1 hG hGd' hd).const_smul _)).add
      (contDiff_const.smulRight ((contDiff_charIntegral (-1) hG hGd' hd).const_smul _)),
    fun p ↦ ?_⟩
  have h := ((hasStrictFDerivAt_charIntegral (-1) (k := fun s z ↦ ∫ y in 0..z, G s y)
    (continuous_parametric_primitive_of_continuous hG) hG (hasDerivAt_spatialPrimitive hG)
    p).const_smul (2 : ℝ)⁻¹).hasFDerivAt
  have heq : uncurry (dAlembertDuhamel G) = fun q ↦ (2 : ℝ)⁻¹ •
      uncurry (charIntegral (-1) fun s z ↦ ∫ y in 0..z, G s y) q :=
    funext fun q ↦ dAlembertDuhamel_eq_charIntegral hG q.1 q.2
  rw [heq]
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_comm _ (2 : ℝ)⁻¹])

/-- *Duhamel's formula solves the forced wave equation.* If {lean}`G` is continuous with a
continuous spatial derivative, $`w = \operatorname{dAlembertDuhamel}(G)` satisfies
$`\partial_t^2 w = \partial_x^2 w + G` everywhere. -/
theorem deriv_deriv_dAlembertDuhamel (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ dAlembertDuhamel G r x) s) t =
      deriv (deriv (dAlembertDuhamel G t)) x + G t x := by
  have hd (s z : ℝ) : HasDerivAt (G s) (deriv (G s) z) z := (hGd s z).hasDerivAt
  have ht : deriv (fun r ↦ dAlembertDuhamel G r x) = fun s ↦ (2 : ℝ)⁻¹ • charIntegral 1 G s x :=
    funext fun s ↦ by rw [(hasDerivAt_dAlembertDuhamel_time hG s x).deriv, charIntegral_one]
  have hx : deriv (dAlembertDuhamel G t) = fun y ↦ (2 : ℝ)⁻¹ • charIntegral (-1) G t y :=
    funext fun y ↦ by rw [(hasDerivAt_dAlembertDuhamel_space hG t y).deriv, charIntegral_neg_one]
  have h₁ : HasDerivAt (fun s ↦ (2 : ℝ)⁻¹ • charIntegral 1 G s x)
      ((2 : ℝ)⁻¹ • (((1 : ℝ) + 1) • G t x + charIntegral (-1) (fun s ↦ deriv (G s)) t x)) t :=
    (hasDerivAt_charIntegral_time 1 hG hGd' hd t x).const_smul _
  have h₂ : HasDerivAt (fun y ↦ (2 : ℝ)⁻¹ • charIntegral (-1) G t y)
      ((2 : ℝ)⁻¹ • charIntegral (-1) (fun s ↦ deriv (G s)) t x) x :=
    (hasDerivAt_charIntegral_space (-1) hG hGd' hd t x).const_smul _
  rw [ht, hx, h₁.deriv, h₂.deriv]
  module

end Solution

/-! ### The Cauchy problem -/

section CauchyProblem

variable {G G' : ℝ → ℝ → F} {u v : ℝ → ℝ → F}

/-- The wave operator $`\partial_t^2 w - \partial_x^2 w` of the sum $`w = u + v` of two $`C^2`
space-time functions is the sum of the wave operators of {lean}`u` and {lean}`v`. -/
private theorem deriv_deriv_sub_deriv_deriv_add (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v)) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ u r x + v r x) s) t - deriv (deriv fun y ↦ u t y + v t y) x =
      (deriv (fun s ↦ deriv (fun r ↦ u r x) s) t - deriv (deriv (u t)) x) +
        (deriv (fun s ↦ deriv (fun r ↦ v r x) s) t - deriv (deriv (v t)) x) := by
  rw [deriv_deriv_fun_add (f := fun r ↦ u r x) (g := fun r ↦ v r x)
      (hu.comp (contDiff_prodMk_left x)).contDiffAt (hv.comp (contDiff_prodMk_left x)).contDiffAt,
    deriv_deriv_fun_add (f := u t) (g := v t)
      (hu.comp (contDiff_prodMk_right t)).contDiffAt (hv.comp (contDiff_prodMk_right t)).contDiffAt]
  abel

/-- The wave operator $`\partial_t^2 w - \partial_x^2 w` of the difference $`w = u - v` of two
$`C^2` space-time functions is the difference of the wave operators of {lean}`u` and {lean}`v`. -/
private theorem deriv_deriv_sub_deriv_deriv_sub (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v)) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ u r x - v r x) s) t - deriv (deriv fun y ↦ u t y - v t y) x =
      (deriv (fun s ↦ deriv (fun r ↦ u r x) s) t - deriv (deriv (u t)) x) -
        (deriv (fun s ↦ deriv (fun r ↦ v r x) s) t - deriv (deriv (v t)) x) := by
  rw [deriv_deriv_fun_sub (f := fun r ↦ u r x) (g := fun r ↦ v r x)
      (hu.comp (contDiff_prodMk_left x)).contDiffAt (hv.comp (contDiff_prodMk_left x)).contDiffAt,
    deriv_deriv_fun_sub (f := u t) (g := v t)
      (hu.comp (contDiff_prodMk_right t)).contDiffAt (hv.comp (contDiff_prodMk_right t)).contDiffAt]
  abel

/-- The difference of two $`C^2` solutions of $`\partial_t^2 u = \partial_x^2 u + G` with the same
forcing solves the homogeneous wave equation. -/
private theorem deriv_deriv_sub_eq (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hwu : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (hwv : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t = deriv (deriv (v t)) x + G t x)
    (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ u r x - v r x) s) t =
      deriv (deriv fun y ↦ u t y - v t y) x := by
  rw [← sub_eq_zero, deriv_deriv_sub_deriv_deriv_sub hu hv, hwu, hwv]
  abel

/-- For a $`C^2` solution of $`\partial_t^2 u = \partial_x^2 u + G`, the forcing {lean}`G` is the
difference of the second derivatives of {lean}`u` in the directions $`(1, 0)` and $`(0, 1)`. -/
private theorem forcing_eq_fderiv (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (t x : ℝ) :
    G t x = fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (1, 0) (1, 0) -
      fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (0, 1) (0, 1) := by
  rw [← deriv_deriv_sub_deriv_deriv_eq_fderiv hu, hwave, add_sub_cancel_left]

/-- The forcing of a $`C^2` solution of $`\partial_t^2 u = \partial_x^2 u + G` is jointly
continuous, since it is $`\partial_t^2 u - \partial_x^2 u`. -/
theorem continuous_uncurry_of_deriv_deriv_eq_add (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x) :
    Continuous (uncurry G) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ (uncurry u))) :=
    (hu.fderiv_right (m := 1) one_add_one_eq_two.le).continuous_fderiv one_ne_zero
  rw [show uncurry G = fun p ↦ fderiv ℝ (fderiv ℝ (uncurry u)) p (1, 0) (1, 0) -
      fderiv ℝ (fderiv ℝ (uncurry u)) p (0, 1) (0, 1) from
    funext fun p ↦ forcing_eq_fderiv hu hwave p.1 p.2]
  exact ((hD2.clm_apply continuous_const).clm_apply continuous_const).sub
    ((hD2.clm_apply continuous_const).clm_apply continuous_const)

variable [CompleteSpace F]

section Regular

variable (hG : Continuous (uncurry G)) (hGd : ∀ s, Differentiable ℝ (G s))
  (hGd' : Continuous (uncurry fun s ↦ deriv (G s)))
include hG hGd hGd'

/-- *The forced wave equation.* For {lean}`f` of class $`C^2`, {lean}`g` of class $`C^1` and
{lean}`G` continuous with a continuous spatial derivative,
$`u = \operatorname{dAlembert}(f, g) + \operatorname{dAlembertDuhamel}(G)` satisfies
$`\partial_t^2 u = \partial_x^2 u + G` everywhere. It is $`C^2` by {name}`contDiff_dAlembert` and
{name}`contDiff_dAlembertDuhamel`, and its initial displacement {lean}`f` and initial velocity
{lean}`g` come from {name}`dAlembert_time_zero`, {name}`deriv_dAlembert_zero` and their Duhamel
counterparts. -/
theorem deriv_deriv_dAlembert_add_dAlembertDuhamel {f g : ℝ → F} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ dAlembert f g r x + dAlembertDuhamel G r x) s) t =
      deriv (deriv fun y ↦ dAlembert f g t y + dAlembertDuhamel G t y) x + G t x := by
  rw [← sub_eq_iff_eq_add', deriv_deriv_sub_deriv_deriv_add (contDiff_dAlembert hf hg)
    (contDiff_dAlembertDuhamel hG hGd hGd'), deriv_deriv_dAlembert hf hg,
    deriv_deriv_dAlembertDuhamel hG hGd hGd']
  abel

/-- The representation of classical solutions for {lean}`G` continuous with a continuous spatial
derivative: then {lean}`dAlembertDuhamel G` is a classical solution, and
{lean}`u - dAlembertDuhamel G` solves the homogeneous equation. -/
private theorem eq_dAlembert_add_dAlembertDuhamel_of_differentiable
    (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (t x : ℝ) :
    u t x = dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t x + dAlembertDuhamel G t x := by
  have hW := contDiff_dAlembertDuhamel hG hGd hGd'
  have h := eq_dAlembert_of_deriv_deriv_eq (u := fun t x ↦ u t x - dAlembertDuhamel G t x)
    (hu.sub hW) (deriv_deriv_sub_eq hu hW hwave (deriv_deriv_dAlembertDuhamel hG hGd hGd')) t x
  have h1 (y : ℝ) : deriv (fun s ↦ u s y - dAlembertDuhamel G s y) 0 = deriv (fun s ↦ u s y) 0 := by
    rw [deriv_fun_sub (f := fun s ↦ u s y)
      ((hu.comp (contDiff_prodMk_left y)).differentiable two_ne_zero 0)
      (hasDerivAt_dAlembertDuhamel_time hG 0 y).differentiableAt,
      deriv_dAlembertDuhamel_zero hG, sub_zero]
  simp only [dAlembertDuhamel_time_zero, sub_zero, h1] at h
  exact eq_add_of_sub_eq h

end Regular

/-- The time derivative of the spatial primitive $`\int_0^x u(t, y) dy` of a $`C^1` function
{lean}`u` is $`\int_0^x \partial_t u(t, y) \, dy`. -/
private theorem hasDerivAt_spatialPrimitive_time (hu : ContDiff ℝ 1 (uncurry u)) (t x : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in 0..x, u r y) (∫ y in 0..x, fderiv ℝ (uncurry u) (t, y) (1, 0))
      t := by
  have hU1 : Differentiable ℝ (uncurry u) := hu.differentiable one_ne_zero
  have hD : Continuous (fderiv ℝ (uncurry u)) := hu.continuous_fderiv one_ne_zero
  simpa using hasDerivAt_parametric_primitive_comp (c := fun _ ↦ x) (c' := 0) (f := u)
    (f' := fun r y ↦ fderiv ℝ (uncurry u) (r, y) (1, 0)) 0 hu.continuous
    (fun r y ↦ hasDerivAt_parameterCurve_uncurry (hU1 (r, y))) (hD.clm_apply continuous_const)
    (hasDerivAt_const t x)

/-- *Integrating a forced wave in space.* The spatial primitive $`Q(t, x) = \int_0^x u(t, y) dy` of
a $`C^2` solution of $`\partial_t^2 u = \partial_x^2 u + G` solves
$`\partial_t^2 Q = \partial_x^2 Q + H` with
$`H(t, x) = \int_0^x G(t, y) \, dy - \partial_x u(t, 0)`, a forcing with the continuous spatial
derivative {lean}`G`. -/
private theorem deriv_deriv_spatialPrimitive (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ ∫ y in 0..x, u r y) s) t =
      deriv (deriv fun z ↦ ∫ y in 0..z, u t y) x +
        ((∫ y in 0..x, G t y) - fderiv ℝ (uncurry u) (t, 0) (0, 1)) := by
  set D := fderiv ℝ (uncurry u)
  have hD1 : ContDiff ℝ 1 D := hu.fderiv_right (m := 1) one_add_one_eq_two.le
  have hD : Differentiable ℝ D := hD1.differentiable one_ne_zero
  have hDc : Continuous D := hD1.continuous
  have hD2 : Continuous (fderiv ℝ D) := hD1.continuous_fderiv one_ne_zero
  have hGt : Continuous (G t) :=
    (continuous_uncurry_of_deriv_deriv_eq_add hu hwave).comp (Continuous.prodMk_right t)
  have h₁ : deriv (fun r ↦ ∫ y in 0..x, u r y) = fun s ↦ ∫ y in 0..x, D (s, y) (1, 0) :=
    funext fun s ↦ (hasDerivAt_spatialPrimitive_time (hu.of_le one_le_two) s x).deriv
  have h₂ : HasDerivAt (fun s ↦ ∫ y in 0..x, D (s, y) (1, 0))
      (∫ y in 0..x, fderiv ℝ D (t, y) (1, 0) (1, 0)) t := by
    simpa using hasDerivAt_parametric_primitive_comp (c := fun _ ↦ x) (c' := 0)
      (f := fun r y ↦ D (r, y) (1, 0)) (f' := fun r y ↦ fderiv ℝ D (r, y) (1, 0) (1, 0)) 0
      (hDc.clm_apply continuous_const) (fun r y ↦ hasDerivAt_fderiv_apply_fst (hD _) _)
      ((hD2.clm_apply continuous_const).clm_apply continuous_const) (hasDerivAt_const t x)
  have hx : deriv (fun z ↦ ∫ y in 0..z, u t y) = u t :=
    funext fun z ↦ (hasDerivAt_spatialPrimitive hu.continuous t z).deriv
  have hxx : Continuous fun y ↦ fderiv ℝ D (t, y) (0, 1) (0, 1) :=
    ((hD2.comp (Continuous.prodMk_right t)).clm_apply continuous_const).clm_apply continuous_const
  have hint : ∫ y in 0..x, fderiv ℝ D (t, y) (1, 0) (1, 0) =
      (D (t, x) (0, 1) - D (t, 0) (0, 1)) + ∫ y in 0..x, G t y := by
    rw [integral_congr fun y _ ↦ sub_eq_iff_eq_add'.1 (forcing_eq_fderiv hu hwave t y).symm,
      integral_add (hxx.intervalIntegrable _ _) (hGt.intervalIntegrable _ _),
      integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_fderiv_apply_snd (hD _) (0, 1))
        (hxx.intervalIntegrable _ _)]
  rw [h₁, h₂.deriv, hx, hint,
    (hasDerivAt_timeSlice_uncurry (hu.differentiable two_ne_zero (t, x))).deriv]
  abel

/-- *Representation of classical solutions.* Every $`C^2` solution {lean}`u` of the forced wave
equation $`\partial_t^2 u = \partial_x^2 u + G` on the space-time plane is the sum of d'Alembert's
formula for its initial displacement $`u(0, \cdot)` and initial velocity $`\partial_t u(0, \cdot)`
and Duhamel's formula for the forcing. No regularity of {lean}`G` and no growth condition at
infinity is assumed: the spatial primitive of {lean}`u` solves a forced equation whose forcing has a
continuous spatial derivative, and differentiating its representation in space gives that of
{lean}`u`. -/
theorem eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (t x : ℝ) :
    u t x = dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t x + dAlembertDuhamel G t x := by
  set D := fderiv ℝ (uncurry u)
  have hDc : Continuous D := hu.continuous_fderiv two_ne_zero
  have hG := continuous_uncurry_of_deriv_deriv_eq_add hu hwave
  set g : ℝ → F := fun y ↦ deriv (fun s ↦ u s y) 0
  have hg : g = fun y ↦ D (0, y) (1, 0) := funext fun y ↦
    (hasDerivAt_parameterCurve_uncurry (hu.differentiable two_ne_zero (0, y))).deriv
  have hgc : Continuous g := (contDiff_deriv_slice_left (n := 1) hu 0).continuous
  set H : ℝ → ℝ → F := fun s z ↦ (∫ y in 0..z, G s y) - D (s, 0) (0, 1)
  have hH : Continuous (uncurry H) :=
    (continuous_parametric_primitive_of_continuous hG).sub (by fun_prop)
  have hHd (s z : ℝ) : HasDerivAt (H s) (G s z) z :=
    (hasDerivAt_spatialPrimitive hG s z).sub_const _
  have hHG : (fun s ↦ deriv (H s)) = G := funext fun s ↦ funext fun z ↦ (hHd s z).deriv
  have hP1 : (fun y ↦ deriv (fun s ↦ ∫ z in 0..y, u s z) 0) = fun y ↦ ∫ z in 0..y, g z := by
    rw [hg]
    exact funext fun y ↦ (hasDerivAt_spatialPrimitive_time (hu.of_le one_le_two) 0 y).deriv
  have hrep := eq_dAlembert_add_dAlembertDuhamel_of_differentiable hH
    (fun s z ↦ (hHd s z).differentiableAt) (hHG ▸ hG)
    (u := fun r z ↦ ∫ y in 0..z, u r y) (contDiff_parametric_primitive_of_contDiff hu 0)
    (deriv_deriv_spatialPrimitive hu hwave) t
  simp only [hP1] at hrep
  have hd := ((hasDerivAt_dAlembert_space
    (fun z ↦ (hasDerivAt_spatialPrimitive hu.continuous 0 z).differentiableAt)
    (continuous_primitive (μ := volume) (hgc.intervalIntegrable · ·) 0) t x).add
    (hasDerivAt_dAlembertDuhamel_space hH t x))
  replace hd := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hrep)
  have hP0 (z : ℝ) : deriv (fun x ↦ ∫ y in 0..x, u 0 y) z = u 0 z :=
    (hasDerivAt_spatialPrimitive hu.continuous 0 z).deriv
  have hHsub (s : ℝ) : H s (x + (t - s)) - H s (x - (t - s)) =
      ∫ y in x - (t - s)..x + (t - s), G s y := by
    simp only [H, sub_sub_sub_cancel_right]
    exact (integral_slice_eq_sub hG s t x).symm
  rw [(hasDerivAt_spatialPrimitive hu.continuous t x).unique hd, hP0, hP0,
    integral_congr fun s _ ↦ hHsub s, dAlembert_def, dAlembertDuhamel_def,
    ← integral_interval_sub_left (hgc.intervalIntegrable 0 (x + t))
      (hgc.intervalIntegrable 0 (x - t))]
  module

/-- *The domain of dependence.* Let {lean}`u` and {lean}`v` be $`C^2` solutions of
$`\partial_t^2 u = \partial_x^2 u + G` and $`\partial_t^2 v = \partial_x^2 v + G'`. If their initial
displacements and velocities agree on the interval between $`x - t` and $`x + t`, and the forcings
agree on the characteristic triangle with apex $`(t, x)` and base at time $`0`, then {lean}`u` and
{lean}`v` agree at $`(t, x)`: forced waves also propagate with speed at most one. No regularity of
{lean}`G` or {lean}`G'` is needed. -/
theorem eq_of_deriv_deriv_eq_add_of_eqOn_initial (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hwu : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (hwv : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t = deriv (deriv (v t)) x + G' t x)
    {t x : ℝ} (h0 : EqOn (u 0) (v 0) (uIcc (x - t) (x + t)))
    (h1 : EqOn (fun y ↦ deriv (fun s ↦ u s y) 0) (fun y ↦ deriv (fun s ↦ v s y) 0)
      (uIcc (x - t) (x + t)))
    (hGG' : ∀ s ∈ uIcc 0 t, EqOn (G s) (G' s) (uIcc (x - (t - s)) (x + (t - s)))) :
    u t x = v t x := by
  rw [eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq hu hwu,
    eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq hv hwv,
    dAlembert_congr h0 h1, dAlembertDuhamel_congr hGG']

/-- *Uniqueness for the forced Cauchy problem.* Two $`C^2` solutions of
$`\partial_t^2 u = \partial_x^2 u + G` on the space-time plane with the same initial displacement
and the same initial velocity are equal. No regularity of the forcing {lean}`G` is needed. -/
theorem eq_of_deriv_deriv_eq_add_of_eq_initial (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hwu : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (hwv : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t = deriv (deriv (v t)) x + G t x)
    (h0 : u 0 = v 0) (h1 : ∀ y, deriv (fun s ↦ u s y) 0 = deriv (fun s ↦ v s y) 0) : u = v :=
  funext fun _ ↦ funext fun _ ↦ eq_of_deriv_deriv_eq_add_of_eqOn_initial hu hv hwu hwv
    (fun y _ ↦ congrFun h0 y) (fun y _ ↦ h1 y) (fun _ _ _ _ ↦ rfl)

end CauchyProblem

end PDE

end TauCeti
