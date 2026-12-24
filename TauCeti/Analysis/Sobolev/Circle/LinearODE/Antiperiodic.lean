/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic

import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Instances.AddCircle.Coe
import scripts.DocRoles

set_option doc.verso true

/-!
# The antiperiodic loop operator in the periodic gauge

Let $`E` be a finite-dimensional complex normed space and
$`S \colon \mathrm{AddCircle}\,T \to (E \to_{L[\mathbb{R}]} E)` a continuous loop of
real-linear maps, with propagator $`\Psi` of $`\zeta' = S \zeta` and return map $`P = \Psi(T)`.
Besides the periodic operator $`\zeta \mapsto \zeta' - S \zeta` of
{name}`TauCeti.CircleSobolev.loopOperator`, the same differential expression acts on _antiperiodic_
loops, $`\zeta (t + T) = -\zeta t`. Its kernel and cokernel are those of $`-1 - P`
({name}`TauCeti.kerTwistedLinearOperatorEquiv`,
{name}`TauCeti.quotientRangeTwistedLinearOperatorEquiv`, for the realization on $`C^1` maps). For
the normal operator of an orbit torus these are the operators twisted by the sign character which is
$`-1` along the orbit. Since $`E` is a complex space, its real dimension is even, so
$`\det (-1 - P) = (-1)^{\dim_{\mathbb{R}} E} \det (1 + P) = \det (1 + P)`.

Since $`E` is a complex space, multiplication by the phase $`u(t) = \exp(\pi(i, t) / T)`, which
satisfies $`u(t + T) = -u(t)`, identifies $`T`-periodic loops $`\eta` with $`T`-antiperiodic loops
$`\zeta = u \eta`. Under this identification $`\zeta' - S \zeta = u (\eta' - S_a \eta)`, where

$`S_a(t) v = u(t)^{-1} S(t) (u(t) v) - (\pi i / T) v`

({forward}`TauCeti.CircleSobolev.antiperiodicGaugeLoop`,
{forward}`TauCeti.CircleSobolev.hasDerivAt_antiperiodicGaugeLoop_add_iff`). The loop $`S_a` is
$`T`-periodic: replacing $`u` by $`-u` does not change the conjugation $`v \mapsto u^{-1} S(u v)`,
because $`S` is real-linear. So the antiperiodic operator is realized on the circle Sobolev spaces
as the periodic operator $`L_{S_a} = \operatorname{loopOperator}(T, S_a) : H^1(E) \to H^0(E)`, a
Fredholm operator of index zero ({name}`TauCeti.CircleSobolev.isFredholm_loopOperator`,
{name}`TauCeti.CircleSobolev.index_loopOperator`).

This file computes the propagator and the invertibility of this realization:

* the propagator of $`S_a` is $`\Psi_a(t) = u(t)^{-1} \Psi(t)`, so the return map of $`S_a` is $`-P`
  ({forward}`TauCeti.CircleSobolev.dysonSeriesLeft_antiperiodicGaugeLoop_apply`,
  {forward}`TauCeti.CircleSobolev.dysonSeriesLeft_antiperiodicGaugeLoop_period`). Statements about
  the periodic operator $`L_{S_a}` phrased through $`1 - \Psi_a(T)` are therefore statements about
  $`1 + P`;
* the kernel of $`L_{S_a}` consists of the $`\eta \in H^1` whose continuous representative,
  multiplied by $`u`, solves $`\zeta' = S \zeta`
  ({forward}`TauCeti.CircleSobolev.loopOperator_antiperiodicGaugeLoop_eq_zero_iff`);
* $`L_{S_a}` is invertible exactly when $`\zeta' = S \zeta` has no nonzero continuous antiperiodic
  solution ({forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_antiperiodicGaugeLoop_iff`),
  that is, exactly when $`\det (1 + P) \ne 0`
  ({forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero`,
  from {name}`TauCeti.CircleSobolev.isInvertible_loopOperator_iff_det_ne_zero` applied to $`S_a`),
  and equivalently when $`\det (-1 - P) \ne 0`
  ({forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_ne_zero`).

## Main definitions

* {forward}`TauCeti.CircleSobolev.antiperiodicGaugeLoop` applied to $`T` and $`S`: the periodic loop
  $`S_a`.

## Main statements

* {forward}`TauCeti.CircleSobolev.antiperiodicGaugeLoop_apply_coe`: the formula for $`S_a(t)`.
* {forward}`TauCeti.CircleSobolev.antiperiodicGaugeLoop_zero`: for $`S = 0`, $`S_a` is the constant
  loop $`-(\pi i / T)`.
* {forward}`TauCeti.CircleSobolev.lipschitzWith_antiperiodicGaugeLoop`,
  {forward}`TauCeti.CircleSobolev.continuous_antiperiodicGaugeLoop`: $`S_a` depends $`1`-Lipschitz
  on $`S`.
* {forward}`TauCeti.CircleSobolev.im_inner_antiperiodicGaugeLoop_add_eq_zero`: $`S_a` is
  infinitesimally symplectic for $`\operatorname{Im} \langle \cdot, \cdot \rangle` when $`S` is.
* {forward}`TauCeti.CircleSobolev.hasDerivAt_antiperiodicGaugeLoop_add_iff`,
  {forward}`TauCeti.CircleSobolev.hasDerivAt_antiperiodicGaugeLoop_iff`: $`\eta' = S_a \eta + f`
  exactly when $`(u \eta)' = S (u \eta) + u f`, and its homogeneous case $`f = 0`.
* {forward}`TauCeti.CircleSobolev.dysonSeriesLeft_antiperiodicGaugeLoop_apply`,
  {forward}`TauCeti.CircleSobolev.dysonSeriesLeft_antiperiodicGaugeLoop_period`:
  $`\Psi_a(t) = u(t)^{-1} \Psi(t)` and $`\Psi_a(T) = -\Psi(T)`, and
  {forward}`TauCeti.CircleSobolev.one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period`:
  $`1 - \Psi_a(T) = 1 + \Psi(T)`.
* {forward}`TauCeti.CircleSobolev.loopOperator_antiperiodicGaugeLoop_eq_zero_iff`: the kernel of
  $`L_{S_a}`.
* {forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_antiperiodicGaugeLoop_iff`,
  {forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_ne_zero`,
  {forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero`:
  the Fredholm alternative for the antiperiodic operator.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893 (the operators of an orbit torus twisted by its sign characters).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the operator $`J_0 \partial_t + S` on $`W^{1,2}(S^1)`).
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

namespace CircleSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (T : ℝ)

/-! ### The phase $`u(t) = \exp(\pi(i, t) / T)` -/

private theorem phase_zero : cexp (↑(π / T * 0) * I) = 1 := by simp

private theorem hasDerivAt_phase (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cexp (↑(π / T * t) * I))
      (cexp (↑(π / T * t) * I) * (↑(π / T) * I)) t := by
  simpa using (((hasDerivAt_id t).const_mul (π / T)).ofReal_comp.mul_const I).cexp

private theorem continuous_phase : Continuous fun t : ℝ ↦ cexp (↑(π / T * t) * I) := by
  fun_prop

/-! ### The periodic loop $`S_a` -/

/-- The loop $`t \mapsto u(t)^{-1} S(t) (u(t) \cdot) - (\pi i / T)` on $`\mathbb{R}`, with
$`u(t) = \exp(\pi(i, t) / T)`. -/
private def gaugeFun (S : C(AddCircle T, E →L[ℝ] E)) (t : ℝ) : E →L[ℝ] E :=
  (cexp (↑(π / T * t) * I))⁻¹ •
      (S t).comp (cexp (↑(π / T * t) * I) • ContinuousLinearMap.id ℝ E) -
    (↑(π / T) * I) • ContinuousLinearMap.id ℝ E

private theorem gaugeFun_apply (S : C(AddCircle T, E →L[ℝ] E)) (t : ℝ) (v : E) :
    gaugeFun T S t v = (cexp (↑(π / T * t) * I))⁻¹ • S t (cexp (↑(π / T * t) * I) • v) -
      (↑(π / T) * I) • v := by
  simp [gaugeFun]

private theorem continuous_gaugeFun (S : C(AddCircle T, E →L[ℝ] E)) :
    Continuous (gaugeFun T S) := by
  have hu := continuous_phase T
  exact ((hu.inv₀ fun _ ↦ exp_ne_zero _).smul
    ((AddCircle.continuous_comp_coe S).clm_comp (hu.smul continuous_const))).sub
      continuous_const

variable [hT : Fact (0 < T)]

private theorem phase_add_period (t : ℝ) :
    cexp (↑(π / T * (t + T)) * I) = -cexp (↑(π / T * t) * I) := by
  have hT0 : T ≠ 0 := hT.out.ne'
  have h : π / T * (t + T) = π / T * t + π := by field_simp
  rw [h, ofReal_add, add_mul]
  exact exp_antiperiodic _

private theorem phase_period : cexp (↑(π / T * T) * I) = -1 := by
  simpa [phase_zero] using phase_add_period T 0

/-- $`S_a` is periodic: replacing $`u` by $`-u` does not change the conjugation by $`u`, because
{lean}`S` is real-linear. -/
private theorem periodic_gaugeFun (S : C(AddCircle T, E →L[ℝ] E)) :
    Function.Periodic (gaugeFun T S) T := fun t ↦ by
  ext v
  simp only [gaugeFun_apply, phase_add_period, AddCircle.coe_add_period]
  simp

/-- *The antiperiodic operator in the periodic gauge.* For a continuous loop {lean}`S` of
real-linear maps of a complex space {lean}`E`, the {lean}`T`-periodic loop

$`S_a(t) v = u(t)^{-1} S(t) (u(t) v) - (\pi i / T) v`,  $`u(t) = \exp(\pi(i, t) / T)`.

Multiplication by $`u` identifies {lean}`T`-periodic loops $`\eta` with {lean}`T`-antiperiodic loops
$`u \eta`, and $`(u \eta)' - S (u \eta) = u (\eta' - S_a \eta)`
({forward}`TauCeti.CircleSobolev.hasDerivAt_antiperiodicGaugeLoop_add_iff`), so the periodic
operator $`\operatorname{loopOperator}(T, \operatorname{antiperiodicGaugeLoop}(T, S))` realizes
$`\zeta \mapsto \zeta' - S \zeta` on antiperiodic loops. -/
def antiperiodicGaugeLoop (S : C(AddCircle T, E →L[ℝ] E)) : C(AddCircle T, E →L[ℝ] E) :=
  ⟨(periodic_gaugeFun T S).lift, continuous_coinduced_dom.2 (continuous_gaugeFun T S)⟩

/-- The value of $`S_a` at a real time {lean}`t`. -/
@[simp]
theorem antiperiodicGaugeLoop_apply_coe (S : C(AddCircle T, E →L[ℝ] E)) (t : ℝ) (v : E) :
    antiperiodicGaugeLoop T S t v =
      (cexp (↑(π / T * t) * I))⁻¹ • S t (cexp (↑(π / T * t) * I) • v) -
        (↑(π / T) * I) • v := by
  rw [← gaugeFun_apply, antiperiodicGaugeLoop, ContinuousMap.coe_mk, Function.Periodic.lift_coe]

/-- *The reference loop.* For the zero loop, $`S_a` is the constant loop $`-(\pi i / T)`, so the
antiperiodic realization of $`\zeta \mapsto \zeta'` is the complex-linear operator
$`\eta \mapsto \eta' + (\pi i / T) \eta`. -/
@[simp]
theorem antiperiodicGaugeLoop_zero :
    antiperiodicGaugeLoop T (0 : C(AddCircle T, E →L[ℝ] E)) =
      ContinuousMap.const _ ((-(↑(π / T) * I)) • ContinuousLinearMap.id ℝ E) := by
  ext t v
  induction t using QuotientAddGroup.induction_on with
  | H t => simp [neg_smul, sub_eq_add_neg]

/-- *Dependence on the loop.* The passage $`S \mapsto S_a` is $`1`-Lipschitz for the uniform norm:
$`S_a(t) - S'_a(t)` is the conjugate of $`S(t) - S'(t)` by the unit phase $`u(t)`. -/
theorem lipschitzWith_antiperiodicGaugeLoop :
    LipschitzWith 1 (antiperiodicGaugeLoop (E := E) T) := by
  refine LipschitzWith.of_dist_le_mul fun S S' ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).2 fun t ↦ ?_
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    set u := cexp (↑(π / T * t) * I)
    have hu : ‖u‖ = 1 := by simp only [u, norm_exp_ofReal_mul_I]
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun v ↦ ?_)
    have h : (antiperiodicGaugeLoop T S ↑t - antiperiodicGaugeLoop T S' ↑t) v =
        u⁻¹ • (S t - S' t) (u • v) := by
      simp only [sub_apply, antiperiodicGaugeLoop_apply_coe, smul_sub, u]
      abel
    rw [h, norm_smul, norm_inv, hu, inv_one, one_mul]
    calc ‖(S t - S' t) (u • v)‖ ≤ ‖S t - S' t‖ * ‖u • v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ dist S S' * ‖v‖ := by
        rw [norm_smul, hu, one_mul, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist _) (norm_nonneg v)

/-- The loop $`S_a` depends continuously on $`S`, for the uniform norm. -/
@[fun_prop]
theorem continuous_antiperiodicGaugeLoop : Continuous (antiperiodicGaugeLoop (E := E) T) :=
  (lipschitzWith_antiperiodicGaugeLoop T).continuous

/-- The periodic gauge $`S_a` of a loop of complex-linear maps is a loop of complex-linear maps. -/
theorem antiperiodicGaugeLoop_apply_I_smul {S : C(AddCircle T, E →L[ℝ] E)}
    (hS : ∀ t v, S t (I • v) = I • S t v) (t : AddCircle T) (v : E) :
    antiperiodicGaugeLoop T S t (I • v) = I • antiperiodicGaugeLoop T S t v := by
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    simp only [antiperiodicGaugeLoop_apply_coe, smul_sub]
    rw [smul_comm _ I v, hS, smul_comm _ I, smul_comm _ I v]

/-! ### Solutions -/

/-- *The gauge identity.* With $`u(t) = \exp(\pi(i, t) / T)`, a map $`\eta : \mathbb{R} \to E`
satisfies $`\eta' = S_a \eta + f` at {lean}`x` exactly when $`u \eta` satisfies
$`(u \eta)' = S (u \eta) + u f` at {lean}`x`. -/
theorem hasDerivAt_antiperiodicGaugeLoop_add_iff (S : C(AddCircle T, E →L[ℝ] E)) {η : ℝ → E}
    {f : E} {x : ℝ} :
    HasDerivAt η (antiperiodicGaugeLoop T S x (η x) + f) x ↔
      HasDerivAt (fun t ↦ cexp (↑(π / T * t) * I) • η t)
        (S x (cexp (↑(π / T * x) * I) • η x) + cexp (↑(π / T * x) * I) • f) x := by
  rw [antiperiodicGaugeLoop_apply_coe,
    ← (hasDerivAt_phase T x).hasDerivAt_iff_hasDerivAt_smul (exp_ne_zero _), smul_add,
    inv_smul_smul₀ (exp_ne_zero _), add_sub_right_comm]

/-- *The homogeneous gauge identity.* With $`u(t) = \exp(\pi(i, t) / T)`, a map
$`\eta : \mathbb{R} \to E` satisfies $`\eta' = S_a \eta` at {lean}`x` exactly when $`u \eta`
satisfies $`(u \eta)' = S (u \eta)` at {lean}`x`. -/
theorem hasDerivAt_antiperiodicGaugeLoop_iff (S : C(AddCircle T, E →L[ℝ] E)) {η : ℝ → E}
    {x : ℝ} :
    HasDerivAt η (antiperiodicGaugeLoop T S x (η x)) x ↔
      HasDerivAt (fun t ↦ cexp (↑(π / T * t) * I) • η t)
        (S x (cexp (↑(π / T * x) * I) • η x)) x := by
  rw [antiperiodicGaugeLoop_apply_coe]
  exact (hasDerivAt_phase T x).hasDerivAt_iff_hasDerivAt_smul (exp_ne_zero _)

variable [FiniteDimensional ℂ E]

/-- *The propagator of $`S_a`.* With $`\Psi` and $`\Psi_a` the propagators of $`\zeta' = S \zeta`
and $`\eta' = S_a \eta`, $`\Psi_a(t) = u(t)^{-1} \Psi(t)` for $`u(t) = \exp(\pi(i, t) / T)`. -/
theorem dysonSeriesLeft_antiperiodicGaugeLoop_apply (S : C(AddCircle T, E →L[ℝ] E)) (t : ℝ)
    (v : E) :
    dysonSeriesLeft (fun t : ℝ ↦ antiperiodicGaugeLoop T S t) t v =
      (cexp (↑(π / T * t) * I))⁻¹ • dysonSeriesLeft (fun t : ℝ ↦ S t) t v := by
  set w : ℝ → E := fun t ↦ (cexp (↑(π / T * t) * I))⁻¹ • dysonSeriesLeft (fun t : ℝ ↦ S t) t v
  have hw (x : ℝ) : HasDerivAt w (antiperiodicGaugeLoop T S x (w x)) x := by
    simp only [hasDerivAt_antiperiodicGaugeLoop_iff, w, smul_inv_smul₀ (exp_ne_zero _)]
    exact hasDerivAt_dysonSeriesLeft_apply (AddCircle.continuous_comp_coe S) v x
  have h :=
    eq_dysonSeriesLeft_apply (AddCircle.continuous_comp_coe (antiperiodicGaugeLoop T S)) hw t
  have hw0 : w 0 = v := by simp [w, dysonSeriesLeft_zero]
  rw [hw0] at h
  exact h.symm

/-- *The return map of $`S_a` is $`-P`.* The propagator of $`S_a` over one period is the negative of
the return map $`P = \Psi(T)` of $`\zeta' = S \zeta`, so $`1 - \Psi_a(T) = 1 + P`. -/
theorem dysonSeriesLeft_antiperiodicGaugeLoop_period (S : C(AddCircle T, E →L[ℝ] E)) :
    dysonSeriesLeft (fun t : ℝ ↦ antiperiodicGaugeLoop T S t) T =
      -dysonSeriesLeft (fun t : ℝ ↦ S t) T := by
  ext v
  rw [dysonSeriesLeft_antiperiodicGaugeLoop_apply, phase_period]
  simp

/-- *The endomorphism of the return map.* Since the return map of $`S_a` is $`-P`, the endomorphism
$`1 - \Psi_a(T)` of {lean}`E` is $`1 + P`. -/
theorem one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period (S : C(AddCircle T, E →L[ℝ] E)) :
    (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ antiperiodicGaugeLoop T S t) T) : E →ₗ[ℝ] E)) =
      1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : E →ₗ[ℝ] E) := by
  rw [dysonSeriesLeft_antiperiodicGaugeLoop_period, ContinuousLinearMap.toLinearMap_neg,
    sub_neg_eq_add]

/-! ### The Sobolev realization -/

/-- *The kernel of the antiperiodic operator.* An element $`a \in H^1(E)` lies in the kernel of
$`\eta \mapsto \eta' - S_a \eta` exactly when its continuous representative $`\eta`, multiplied by
$`u(t) = \exp(\pi(i, t) / T)`, solves $`\zeta' = S \zeta`. -/
theorem loopOperator_antiperiodicGaugeLoop_eq_zero_iff (S : C(AddCircle T, E →L[ℝ] E))
    (a : CircleSobolev 1 E) :
    loopOperator T (antiperiodicGaugeLoop T S) a = 0 ↔ ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ cexp (↑(π / T * y) * I) • toContinuousMap T (by norm_num) a y)
        (S x (cexp (↑(π / T * x) * I) • toContinuousMap T (by norm_num) a x)) x := by
  rw [loopOperator_eq_zero_iff]
  exact forall_congr' fun x ↦ hasDerivAt_antiperiodicGaugeLoop_iff T S

/-- *Invertibility of the antiperiodic operator.* The realization $`L_{S_a} : H^1(E) \to H^0(E)` of
$`\zeta \mapsto \zeta' - S \zeta` on antiperiodic loops is invertible exactly when
$`\zeta' = S \zeta` has no nonzero continuous {lean}`T`-antiperiodic solution. -/
theorem isInvertible_loopOperator_antiperiodicGaugeLoop_iff (S : C(AddCircle T, E →L[ℝ] E)) :
    (loopOperator T (antiperiodicGaugeLoop T S)).IsInvertible ↔
      ∀ ζ : ℝ → E, Continuous ζ → Function.Antiperiodic ζ T →
        (∀ x : ℝ, HasDerivAt ζ (S x (ζ x)) x) → ζ = 0 := by
  rw [isInvertible_loopOperator_iff]
  constructor
  · intro h ζ hζc hζa hζ
    -- `u⁻¹ ζ` is periodic, so it descends to a continuous loop solving `η' = Sₐ η`.
    set η : ℝ → E := fun t ↦ (cexp (↑(π / T * t) * I))⁻¹ • ζ t
    have hηp : Function.Periodic η T := fun t ↦ by
      simp only [η, phase_add_period, hζa t, inv_neg, neg_smul, smul_neg, neg_neg]
    have hηc : Continuous η :=
      ((continuous_phase T).inv₀ fun _ ↦ exp_ne_zero _).smul hζc
    set ηc : C(AddCircle T, E) := ⟨hηp.lift, continuous_coinduced_dom.2 hηc⟩
    have hηc_coe (t : ℝ) : ηc t = η t := hηp.lift_coe t
    have huη (t : ℝ) : cexp (↑(π / T * t) * I) • η t = ζ t := smul_inv_smul₀ (exp_ne_zero _) _
    have hsol (x : ℝ) : HasDerivAt (fun y : ℝ ↦ ηc y) (antiperiodicGaugeLoop T S x (ηc x)) x := by
      simp only [hηc_coe, hasDerivAt_antiperiodicGaugeLoop_iff, huη]
      exact hζ x
    have h0 := h ηc hsol
    funext t
    rw [← huη t, ← hηc_coe, h0, zero_apply, smul_zero, Pi.zero_apply]
  · intro h η hη
    -- `u η` is an antiperiodic solution of `ζ' = S ζ`.
    have hsol (x : ℝ) : HasDerivAt (fun y ↦ cexp (↑(π / T * y) * I) • η y)
        (S x (cexp (↑(π / T * x) * I) • η x)) x :=
      (hasDerivAt_antiperiodicGaugeLoop_iff T S).1 (hη x)
    have h0 := h (fun y : ℝ ↦ cexp (↑(π / T * y) * I) • η y)
      ((continuous_phase T).smul (AddCircle.continuous_comp_coe η))
      (fun t ↦ by simp only [phase_add_period, AddCircle.coe_add_period, neg_smul]) hsol
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      have ht := congrFun h0 t
      simp only [Pi.zero_apply, smul_eq_zero, exp_ne_zero, false_or] at ht
      exact ht

/-- *The Fredholm alternative for the antiperiodic operator.* The realization
$`L_{S_a} : H^1(E) \to H^0(E)` of $`\zeta \mapsto \zeta' - S \zeta` on antiperiodic loops is
invertible exactly when $`\det (1 + P) \ne 0`, where $`P = \Psi(T)` is the return map of
$`\zeta' = S \zeta`: the return map of $`S_a` is $`-P`. -/
theorem isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero
    (S : C(AddCircle T, E →L[ℝ] E)) :
    (loopOperator T (antiperiodicGaugeLoop T S)).IsInvertible ↔
      LinearMap.det (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : E →ₗ[ℝ] E)) ≠ 0 := by
  rw [isInvertible_loopOperator_iff_det_ne_zero,
    one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period]

/-- *The Fredholm alternative in the form $`\det (-1 - P)`.* The realization
$`L_{S_a} : H^1(E) \to H^0(E)` of $`\zeta \mapsto \zeta' - S \zeta` on antiperiodic loops is
invertible exactly when $`\det (-1 - P) \ne 0`, where $`P = \Psi(T)` is the return map of
$`\zeta' = S \zeta`. Since {lean}`E` is a complex space, its real dimension is even, so
$`\det (-1 - P) = \det (1 + P)`. -/
theorem isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_ne_zero
    (S : C(AddCircle T, E →L[ℝ] E)) :
    (loopOperator T (antiperiodicGaugeLoop T S)).IsInvertible ↔
      LinearMap.det ((-1 : ℝ) • 1 -
        (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : E →ₗ[ℝ] E)) ≠ 0 := by
  rw [isInvertible_loopOperator_antiperiodicGaugeLoop_iff_det_one_add_ne_zero, neg_one_smul,
    ← neg_add', LinearMap.det_neg_of_complex]

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- *$`S_a` is infinitesimally symplectic with {lean}`S`.* If every $`S(t)` is infinitesimally
symplectic for $`\operatorname{Im} \langle \cdot, \cdot \rangle`, so is every $`S_a(t)`: conjugation
by the unit phase $`u(t)` preserves $`\operatorname{Im} \langle \cdot, \cdot \rangle`, and
multiplication by the imaginary scalar $`\pi i / T` is infinitesimally symplectic.
-/
theorem im_inner_antiperiodicGaugeLoop_add_eq_zero {S : C(AddCircle T, F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) (t : AddCircle T)
    (v w : F) :
    (inner ℂ (antiperiodicGaugeLoop T S t v) w).im +
      (inner ℂ v (antiperiodicGaugeLoop T S t w)).im = 0 := by
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    rw [antiperiodicGaugeLoop_apply_coe, antiperiodicGaugeLoop_apply_coe]
    set u := cexp (↑(π / T * t) * I)
    have hu : u⁻¹ = (starRingEnd ℂ) u := inv_eq_conj (by simp only [u, norm_exp_ofReal_mul_I])
    -- Move the phases across the inner products, then apply `hS` to `u v` and `u w`.
    have h₁ : inner ℂ (u⁻¹ • S t (u • v)) w = inner ℂ (S t (u • v)) (u • w) := by
      rw [inner_smul_left, inner_smul_right, hu, conj_conj]
    have h₂ : inner ℂ v (u⁻¹ • S t (u • w)) = inner ℂ (u • v) (S t (u • w)) := by
      rw [inner_smul_right, inner_smul_left, hu]
    have hc : (inner ℂ ((↑(π / T) * I) • v) w).im + (inner ℂ v ((↑(π / T) * I) • w)).im = 0 := by
      simp only [inner_smul_left, inner_smul_right, map_mul, conj_ofReal, conj_I, mul_im,
        ofReal_re, ofReal_im, I_re, I_im, neg_im, mul_neg, neg_mul]
      ring
    rw [inner_sub_left, inner_sub_right, h₁, h₂, sub_im, sub_im]
    linarith [hS t (u • v) (u • w)]

end Inner

end CircleSobolev

end TauCeti
