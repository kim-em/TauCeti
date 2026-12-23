/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Separated solutions of the parabolic Dirichlet problem

Let $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` have time-independent
coefficients on an open set $`\Omega \subseteq \mathbb{R}^n`, and let $`s \in H^1_0(\Omega)` be a
weak Dirichlet eigenfunction of $`L` with eigenvalue $`\kappa \in \mathbb{R}`:

$`a(s, v) = \kappa \int_{\Omega} s v` for every $`v \in H^1_0(\Omega)`,

where $`a` is the energy form {name}`TauCeti.PDE.energyFormH1` of $`L`. Then the separated function
$`u(t) = e^{-\kappa (t - t_0)} s` is a weak solution of $`\partial_t u + L u = 0` in the sense of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`: the curve
$`t \mapsto u(t) \in H^{-1}(\Omega)` has the weak time derivative
$`u'(t) = -\kappa e^{-\kappa (t - t_0)} s`, and $`u'(t)(v) + a(u(t), v) = 0` for every
$`v \in H^1_0(\Omega)` ({forward}`TauCeti.PDE.hasWeakLineDerivOn_gelfandDual_valueL_exp_smul`,
{forward}`TauCeti.PDE.smul_gelfandDual_apply_add_energyFormH1_exp_smul_eq_zero`). No sign of
$`\kappa` and no ellipticity is needed for this. For uniformly elliptic coefficients the weak
solution is unique, so every weak solution with initial value $`s` is the separated one
({forward}`TauCeti.PDE.eqOn_exp_smul_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`).

The same construction runs backward in time: if $`L` has eigenfunctions with arbitrarily large
eigenvalues, then $`e^{\kappa (t - t_0)} s` solves the backward equation $`\partial_t u - L u = 0`
and grows like $`e^{\kappa (t - t_0)}`, so the backward problem admits no stability estimate
$`\|u(t_1)\| \le C \|u(t_0)\|`
({forward}`TauCeti.PDE.not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero`).

On the interval $`(a, b)` the sine modes $`\sin (k \pi (x - a) / (b - a))` are such eigenfunctions
of $`-\Delta`, with eigenvalues $`\kappa_k = (k \pi / (b - a))^2`. This gives two explicit
computations.

* *The heat equation.* The weak solution of $`\partial_t u - \Delta u = 0` on $`(a, b)` with zero
  boundary values and the sine mode $`s` as initial value is $`e^{-\kappa_k (t - t_0)} s`
  ({forward}`TauCeti.PDE.eqOn_exp_smul_of_value_ae_eq_sin`), and both sides of its energy identity
  $`\|u(t)\|^2 + 2 \int_{t_0}^t \|\partial_x u\|^2 = \|u(t_0)\|^2` equal $`(b - a) / 2`
  ({forward}`TauCeti.PDE.norm_sq_add_two_mul_integral_energyFormH1_eq_of_value_ae_eq_sin`). On
  $`(0, \pi)` with $`k = 1` and $`t_0 = 0` this is $`u(t) = e^{-t} \sin x`, and both sides are
  $`\pi / 2`.
* *The backward heat equation is ill-posed.* For $`\partial_t u + \Delta u = 0`, the equation
  $`\partial_t u + L u = 0` for the operator $`L = \Delta` of the wrong sign, the separated
  solutions are $`e^{\kappa_k (t - t_0)} s`. Their initial values all have $`L^2` norm
  {forward_lean}`√((b - a) / 2)` while their values at any later time are unbounded in $`k`, so no
  bound $`\|u(t_1)\| \le C \|u(t_0)\|` holds for weak solutions
  ({forward}`TauCeti.PDE.not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero_intervalDomain`).
  The energy form of $`\Delta` satisfies no Gårding inequality on $`H^1_0(a, b)`
  ({forward}`TauCeti.PDE.not_exists_forall_mul_norm_sq_sub_mul_norm_sq_le_neg_energyFormH1`), and
  Gårding's inequality is the hypothesis of the existence and uniqueness theorems for the forward
  problem.

## Main declarations

* {forward}`TauCeti.PDE.hasWeakLineDerivOn_gelfandDual_valueL_exp_smul`: the weak time derivative of
  $`t \mapsto e^{\mu (t - t_0)} s`.
* {forward}`TauCeti.PDE.smul_gelfandDual_apply_add_energyFormH1_exp_smul_eq_zero` and
  {forward}`TauCeti.PDE.smul_gelfandDual_apply_sub_energyFormH1_exp_smul_eq_zero`: separated
  solutions of the forward and backward equations.
* {forward}`TauCeti.PDE.eqOn_exp_smul_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`: weak
  solutions with eigenfunction data are separated.
* {forward}`TauCeti.PDE.not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero`: the
  backward problem admits no stability estimate when the eigenvalues are unbounded.
* {forward}`TauCeti.PDE.eqOn_exp_smul_of_value_ae_eq_sin`,
  {forward}`TauCeti.PDE.norm_sq_add_two_mul_integral_energyFormH1_eq_of_value_ae_eq_sin`,
  {forward}`TauCeti.PDE.not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero_intervalDomain`
  and {forward}`TauCeti.PDE.not_exists_forall_mul_norm_sq_sub_mul_norm_sq_le_neg_energyFormH1`: the
  heat and backward heat equations on an interval.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1.2 (energy estimates and
  uniqueness for weak solutions) and §2.3.3 (the backward heat equation).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Real InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

section Separated

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {s : W1p0 mu Omega 2} {κ t₀ t₁ : ℝ}

/-- The separated curve $`t \mapsto e^{\mu (t - t_0)} s`, read in $`H^{-1}(\Omega)` through the
Gelfand triple $`H^1_0(\Omega) \hookrightarrow L^2(\Omega) \hookrightarrow H^{-1}(\Omega)`, has the
weak time derivative $`t \mapsto \mu e^{\mu (t - t_0)} s` on every interval. -/
theorem hasWeakLineDerivOn_gelfandDual_valueL_exp_smul (s : W1p0 mu Omega 2) (μ t₀ t₁ : ℝ) :
    HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (Real.exp (μ * (t - t₀)) • s)))
      (fun t => (μ * Real.exp (μ * (t - t₀))) •
        (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s)) 1 := by
  -- The scalar factor `t ↦ e^{μ (t - t₀)}` is smooth, and the curve is its image under the
  -- continuous linear map `r ↦ r • s` into `H⁻¹(Ω)`.
  have hscalar : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => Real.exp (μ * (t - t₀))) (fun t => μ * Real.exp (μ * (t - t₀))) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _)
      ((Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _) fun t _ => ?_
    have h := (((hasDerivAt_id t).sub_const t₀).const_mul μ).exp
    rw [mul_one, mul_comm] at h
    simpa using h.hasFDerivAt.hasLineDerivAt 1
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, map_smul] using hscalar.clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ
      ((W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s)))

/-- *Separated solutions.* If $`s \in H^1_0(\Omega)` is a weak Dirichlet eigenfunction of $`L` with
eigenvalue {lean}`κ`, $`a(s, v) = \kappa \int_{\Omega} s v` for every {lean}`v`, then
$`u(t) = e^{-\kappa (t - t_0)} s` satisfies the weak form $`u'(t)(v) + a(u(t), v) = 0` of
$`\partial_t u + L u = 0`, with the weak time derivative $`u'(t) = -\kappa e^{-\kappa (t - t_0)} s`
of {name}`TauCeti.PDE.hasWeakLineDerivOn_gelfandDual_valueL_exp_smul`. -/
theorem smul_gelfandDual_apply_add_energyFormH1_exp_smul_eq_zero
    (hs : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (s : W1p mu Omega 2) (v : W1p mu Omega 2) =
      κ * ⟪W1p0.valueL s, W1p0.valueL v⟫_ℝ) (t : ℝ) (v : W1p0 mu Omega 2) :
    ((-κ * Real.exp (-κ * (t - t₀))) •
        (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s)) v +
      energyFormH1 a b c ((Real.exp (-κ * (t - t₀)) • s : W1p0 mu Omega 2) : W1p mu Omega 2)
        (v : W1p mu Omega 2) = 0 := by
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul,
    Submodule.coe_smul, energyFormH1_smul_left, hs]
  ring

/-- *Separated solutions of the backward equation.* If $`s \in H^1_0(\Omega)` is a weak Dirichlet
eigenfunction of $`L` with eigenvalue {lean}`κ`, then $`u(t) = e^{\kappa (t - t_0)} s`, with the
weak time derivative $`u'(t) = \kappa e^{\kappa (t - t_0)} s` of
{name}`TauCeti.PDE.hasWeakLineDerivOn_gelfandDual_valueL_exp_smul`, satisfies the weak form
$`u'(t)(v) - a(u(t), v) = 0` of the backward equation $`\partial_t u - L u = 0`. -/
theorem smul_gelfandDual_apply_sub_energyFormH1_exp_smul_eq_zero
    (hs : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (s : W1p mu Omega 2) (v : W1p mu Omega 2) =
      κ * ⟪W1p0.valueL s, W1p0.valueL v⟫_ℝ) (t : ℝ) (v : W1p0 mu Omega 2) :
    ((κ * Real.exp (κ * (t - t₀))) •
        (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s)) v -
      energyFormH1 a b c ((Real.exp (κ * (t - t₀)) • s : W1p0 mu Omega 2) : W1p mu Omega 2)
        (v : W1p mu Omega 2) = 0 := by
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul,
    Submodule.coe_smul, energyFormH1_smul_left, hs]
  ring

/-- A curve $`t \mapsto \varphi t \cdot x` with continuous {lean}`φ` is square integrable on every
bounded interval. Stated for an abstract normed space, so that instance search stays cheap when it
is applied in $`H^{-1}(\Omega)`. -/
private theorem memLp_smul_const_restrict_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → ℝ} (hφ : Continuous φ) (x : F) (t₀ t₁ : ℝ) :
    MemLp (fun t => φ t • x) 2 (volume.restrict (Ioo t₀ t₁)) :=
  (hφ.smul continuous_const).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2

/-- *The backward equation is ill-posed when the eigenvalues are unbounded.* Suppose that $`L` has
weak Dirichlet eigenfunctions with arbitrarily large eigenvalues, as $`-\Delta` does on a bounded
domain. Then weak solutions of the backward equation $`\partial_t u - L u = 0` on
$`(t_0, t_1) \times \Omega`, $`t_0 < t_1`, with zero boundary values, whose weak form is
$`u'(t)(v) - a(u(t), v) = 0`, admit no bound $`\|u(t_1)\|_{L^2} \le C \|u(t_0)\|_{L^2}`: the
separated solution $`e^{\kappa (t - t_0)} s` of an eigenfunction $`s` with eigenvalue $`\kappa` has
$`\|u(t_1)\| = e^{\kappa (t_1 - t_0)} \|u(t_0)\|`. -/
theorem not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero (ht : t₀ < t₁)
    (hev : ∀ C : ℝ, ∃ κ : ℝ, ∃ s : W1p0 mu Omega 2, C < κ ∧ 0 < ‖W1p0.valueL s‖ ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (s : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ * ⟪W1p0.valueL s, W1p0.valueL v⟫_ℝ) :
    ¬ ∃ C : ℝ, ∀ (u : ℝ → W1p0 mu Omega 2) (u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2))
      (w : ℝ → Lp ℝ 2 (mu.restrict Omega)),
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
          (W1p0.valueL (u t))) u' 1 →
      MemLp u 2 (volume.restrict (Ioo t₀ t₁)) → MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v - energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) →
      ContinuousOn w (Icc t₀ t₁) →
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w →
      ‖w t₁‖ ≤ C * ‖w t₀‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨κ, s, hκ, hpos, hs⟩ := hev (C / (t₁ - t₀))
  have hsol := hC (fun t => Real.exp (κ * (t - t₀)) • s)
    (fun t => (κ * Real.exp (κ * (t - t₀))) •
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s))
    (fun t => Real.exp (κ * (t - t₀)) • W1p0.valueL s)
    (hasWeakLineDerivOn_gelfandDual_valueL_exp_smul s κ t₀ t₁)
    (memLp_smul_const_restrict_Ioo (by fun_prop) s t₀ t₁)
    (memLp_smul_const_restrict_Ioo (by fun_prop)
      ((W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s)) t₀ t₁)
    (ae_of_all _ fun t v => smul_gelfandDual_apply_sub_energyFormH1_exp_smul_eq_zero hs t v)
    (Continuous.continuousOn (by fun_prop)) (ae_of_all _ fun t => map_smul _ _ _)
  rw [norm_smul, norm_smul, sub_self, mul_zero, Real.exp_zero, norm_one, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hsol
  have hle := le_of_mul_le_mul_right hsol hpos
  rw [div_lt_iff₀ (sub_pos.2 ht)] at hκ
  linarith [Real.add_one_le_exp (κ * (t₁ - t₀))]

variable [DecidableEq ι] {lam Lam beta gamma : ℝ}

/-- *Weak solutions with eigenfunction data are separated.* Let the time-independent coefficients of
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be a.e. strongly measurable on
$`\Omega`, {lean}`a` uniformly elliptic with constants $`\lambda, \Lambda`, $`\|b\| \le \beta` and
$`|c| \le \gamma`, and let $`s \in H^1_0(\Omega)` be a weak Dirichlet eigenfunction of $`L` with
eigenvalue {lean}`κ`. Then every weak solution of $`\partial_t u + L u = 0` on
$`(t_0, t_1) \times \Omega` with zero boundary values and initial value {lean}`s`, in the sense of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, is
$`e^{-\kappa (t - t_0)} s`: its continuous $`L^2(\Omega)`-valued representative is
$`w(t) = e^{-\kappa (t - t_0)} s` on $`[t_0, t_1]`. -/
theorem eqOn_exp_smul_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hs : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (s : W1p mu Omega 2) (v : W1p mu Omega 2) =
      κ * ⟪W1p0.valueL s, W1p0.valueL v⟫_ℝ)
    {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL s) :
    EqOn w (fun t => Real.exp (-κ * (t - t₀)) • W1p0.valueL s) (Icc t₀ t₁) := by
  have h₂ :=
    hasWeakLineDerivOn_gelfandDual_valueL_exp_smul (mu := mu) (Omega := Omega) s (-κ) t₀ t₁
  have hae₂ : (fun t => W1p0.valueL (Real.exp (-κ * (t - t₀)) • s))
      =ᵐ[volume.restrict (Ioo t₀ t₁)] fun t => Real.exp (-κ * (t - t₀)) • W1p0.valueL s :=
    ae_of_all _ fun t => map_smul _ _ _
  have hw₂ : ContinuousOn (fun t => Real.exp (-κ * (t - t₀)) • W1p0.valueL s) (Icc t₀ t₁) :=
    Continuous.continuousOn (by fun_prop)
  have h₀' : w t₀ = Real.exp (-κ * (t₀ - t₀)) • W1p0.valueL s := by
    rw [h₀, sub_self, mul_zero, Real.exp_zero, one_smul]
  exact eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 (a := fun _ => a) (b := fun _ => b)
    (c := fun _ => c) (f := fun _ => 0) ha.comp_snd hb.comp_snd hc.comp_snd
    (ae_of_all _ fun _ => hell) (ae_of_all _ fun _ => hb_bound) (ae_of_all _ fun _ => hc_bound)
    hd h₂ hu hu' (memLp_smul_const_restrict_Ioo (by fun_prop) s t₀ t₁)
    (memLp_smul_const_restrict_Ioo (by fun_prop)
      ((W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (W1p0.valueL s)) t₀ t₁)
    heq (ae_of_all _ fun t v => smul_gelfandDual_apply_add_energyFormH1_exp_smul_eq_zero hs t v)
    hw hae hw₂ hae₂ h₀'

end Separated

section Interval

attribute [local instance] W1p0.instNormedAddCommGroup

variable {a b t₀ t₁ : ℝ}

/-- *The heat equation with a sine mode as initial value.* On the interval $`(a, b)`, every weak
solution of $`\partial_t u - \Delta u = 0` in $`(t_0, t_1) \times (a, b)` with zero boundary values
and initial value the sine mode $`s = \sin (k \pi (x - a) / (b - a))` is
$`e^{-(k \pi / (b - a))^2 (t - t_0)} s`. On $`(0, \pi)` with $`k = 1` this is
$`u(t) = e^{-(t - t_0)} \sin x`. -/
theorem eqOn_exp_smul_of_value_ae_eq_sin (hab : a < b) (k : ℕ)
    {s : W1p0 volume (intervalDomain a b) 2}
    (hs : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin (k * π * (x 0 - a) / (b - a)))
    {u : ℝ → W1p0 volume (intervalDomain a b) 2}
    {u' : ℝ → StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume (intervalDomain a b) 2,
      u' t v + energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL s) :
    EqOn w (fun t => Real.exp (-(k * π / (b - a)) ^ 2 * (t - t₀)) • W1p0.valueL s)
      (Icc t₀ t₁) := by
  exact eqOn_exp_smul_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 (lam := 1) (Lam := 1)
    (beta := 0) (gamma := 0) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (uniformlyEllipticOn_const_one_one _)
    (fun _ _ => by simp) (fun _ _ => (norm_eq_zero.2 rfl).le)
    (energyFormH1_eq_of_value_ae_eq_sin hab k hs) hd hu hu' heq hw hae h₀

/-- *The energy identity for a sine mode.* On the interval $`(a, b)`, every weak solution of
$`\partial_t u - \Delta u = 0` with zero boundary values and initial value the sine mode
$`s = \sin (k \pi (x - a) / (b - a))`, $`k \ge 1`, satisfies

$`\|u(t)\|^2_{L^2} + 2 \int_{t_0}^t \|\partial_x u(r)\|^2_{L^2} \, dr = (b - a) / 2 = \|s\|^2_{L^2}`

for every $`t \in [t_0, t_1]`, where $`\int \|\partial_x u\|^2` is the energy form of $`-\Delta`. On
$`(0, \pi)` with $`k = 1`, where the solution is $`e^{-(t - t_0)} \sin x`
({name}`TauCeti.PDE.eqOn_exp_smul_of_value_ae_eq_sin`), both sides are $`\pi / 2`. -/
theorem norm_sq_add_two_mul_integral_energyFormH1_eq_of_value_ae_eq_sin (hab : a < b) {k : ℕ}
    (hk : 0 < k) {s : W1p0 volume (intervalDomain a b) 2}
    (hs : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin (k * π * (x 0 - a) / (b - a)))
    {u : ℝ → W1p0 volume (intervalDomain a b) 2}
    {u' : ℝ → StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume (intervalDomain a b) 2,
      u' t v + energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL s) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖w t‖ ^ 2 + 2 * ∫ r in t₀..t, energyFormH1 (fun _ => 1) 0 0
        (u r : W1p volume (intervalDomain a b) 2) (u r : W1p volume (intervalDomain a b) 2) =
      (b - a) / 2 := by
  rw [norm_sq_add_two_mul_integral_energyFormH1_eq_norm_sq_of_hasWeakLineDerivOn_gelfandDual
    (a := fun _ _ => 1) (b := fun _ => 0) (c := fun _ => 0) hd hu hu' heq hw hae
    ⟨le_rfl, ht.1.trans ht.2⟩ ht, h₀, W1p0.valueL_apply]
  exact norm_value_sq_of_value_ae_eq_sin hab hk hs

/-- *The backward heat equation is ill-posed.* On the interval $`(a, b)` and a time interval
$`(t_0, t_1)`, $`t_0 < t_1`, consider weak solutions of the backward heat equation
$`\partial_t u + \Delta u = 0` with zero boundary values, whose weak form is
$`u'(t)(v) - \int \partial_x u(t) \, \partial_x v = 0` for $`v \in H^1_0(a, b)`: the equation
$`\partial_t u + L u = 0` for the operator $`L = \Delta` of the wrong sign. They admit no bound
$`\|u(t_1)\|_{L^2} \le C \|u(t_0)\|_{L^2}`. The separated solutions
$`e^{(k \pi / (b - a))^2 (t - t_0)} s`, $`s` the $`k`-th sine mode, have the initial norm
{lean}`√((b - a) / 2)` for every $`k \ge 1`, while their norm at {lean}`t₁` grows without bound in
$`k`. -/
theorem not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero_intervalDomain
    (hab : a < b) (ht : t₀ < t₁) :
    ¬ ∃ C : ℝ, ∀ (u : ℝ → W1p0 volume (intervalDomain a b) 2)
      (u' : ℝ → StrongDual ℝ (W1p0 volume (intervalDomain a b) 2))
      (w : ℝ → Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))),
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t => (W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).gelfandDual
          (W1p0.valueL (u t))) u' 1 →
      MemLp u 2 (volume.restrict (Ioo t₀ t₁)) → MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume (intervalDomain a b) 2,
        u' t v - energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) = 0) →
      ContinuousOn w (Icc t₀ t₁) →
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w →
      ‖w t₁‖ ≤ C * ‖w t₀‖ :=
  not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero ht
    (exists_lt_and_energyFormH1_eq_intervalDomain hab)

/-- *No Gårding inequality for the backward heat equation.* The energy form of $`\Delta` on
$`H^1_0(a, b)`, $`-\int |v'|^2`, satisfies no Gårding inequality
$`\alpha \|v\|^2_{H^1} - \beta \|v\|^2_{L^2} \le -\int |v'|^2` with $`\alpha > 0`: on the $`k`-th
sine mode it would give $`\alpha - \beta \le -(k \pi / (b - a))^2` for every $`k \ge 1`. Gårding's
inequality is the hypothesis of the existence and uniqueness theorems for the parabolic Dirichlet
problem, and the backward problem is ill-posed
({name}`TauCeti.PDE.not_exists_forall_norm_le_mul_norm_of_sub_energyFormH1_eq_zero_intervalDomain`).
-/
theorem not_exists_forall_mul_norm_sq_sub_mul_norm_sq_le_neg_energyFormH1 (hab : a < b) :
    ¬ ∃ α > 0, ∃ β : ℝ, ∀ v : W1p0 volume (intervalDomain a b) 2,
      α * ‖v‖ ^ 2 - β * ‖W1p0.valueL v‖ ^ 2 ≤
        -energyFormH1 (fun _ => 1) 0 0 (v : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) := by
  rintro ⟨α, hα, β, h⟩
  obtain ⟨k, hk, hlt⟩ := exists_lt_sq_natCast_mul_pi_div hab.ne (β - α)
  obtain ⟨s, hs, -⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq hab k
  have hs' := h s
  rw [energyFormH1_self_eq_of_value_ae_eq_sin hab hk hs, W1p0.valueL_apply,
    norm_value_sq_of_value_ae_eq_sin hab hk hs] at hs'
  have hle : ‖W1p.value (s : W1p volume (intervalDomain a b) 2)‖ ^ 2 ≤ ‖s‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le _) 2
  rw [norm_value_sq_of_value_ae_eq_sin hab hk hs] at hle
  nlinarith [mul_le_mul_of_nonneg_left hle hα.le]

end Interval

end PDE

end TauCeti
