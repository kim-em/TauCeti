/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ContDiff.UniformOn
public import TauCeti.Analysis.ODE.LyapunovPerron.Graph
public import TauCeti.Analysis.ODE.LyapunovPerron.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth dependence of Lyapunov--Perron solutions on the parameter

Let $`A` and $`P` be bounded operators on a real Banach space $`X` satisfying the forward and
backward exponential estimates of the Lyapunov--Perron construction, with constant $`K` and rate
$`\alpha`, and let the nonlinearity $`N` be $`\varepsilon`-Lipschitz with
$`2 K \varepsilon < \alpha`. The Lyapunov--Perron solution
{name}`ContinuousLinearMap.lyapunovPerronSolution` at the parameter $`ξ` is the fixed point of the
operator

$`T \xi \gamma = (t \mapsto \exp(t A)(P(\xi))) + I(N \circ \gamma)`

on bounded continuous curves on $`[0, \infty)`, where $`I` is the bounded linear integral operator
{name}`ContinuousLinearMap.lyapunovPerronIntegralCLM`. It is Lipschitz in $`\xi`.

This file shows that it is $`C^1` in $`\xi` wherever the nonlinearity is $`C^1` along the solution.
Suppose that $`N` has derivative $`N'(x)` at every point $`x` of a set $`s`, that $`N'` is uniformly
continuous on $`s`, and that the values of the solution with parameter $`\xi_0` stay a fixed
distance $`\delta > 0` inside $`s`. The superposition operator $`\gamma \mapsto N \circ \gamma` is
then $`C^1` near that solution ({name}`BoundedContinuousFunction.contDiffAt_comp`), with derivative
pointwise multiplication by $`N'(\gamma(t))`, of operator norm at most $`\varepsilon`. So the
partial derivative in $`\gamma` of the equation $`\gamma - T \xi \gamma = 0` is the identity minus
an operator of norm at most $`2 K \varepsilon / \alpha < 1`, hence invertible, and the implicit
function theorem ({name}`ContDiffAt.implicitFunction`) gives a $`C^1` solution of the equation near
$`\xi_0`. Uniqueness of fixed points of the contraction $`T \xi` identifies it with the
Lyapunov--Perron solution.

Differentiating the fixed-point equation then shows that the derivative $`\eta` in the direction
$`v` solves the _variational_ Lyapunov--Perron equation, the linearization of the integral equation
along the solution $`\gamma_0`:

$`\eta(t) = \exp(t A)(P(v)) + \operatorname{lyapunovPerronIntegral}(A, P, s \mapsto N'(\gamma_0(s))(\eta(s)))(t)`.

The Lyapunov--Perron graph map, the value at time $`0` minus $`P \xi`, is therefore $`C^1` as well.
If $`N` is uniformly $`C^n` on $`s` ({name}`TauCeti.UniformContDiffOn`), the same argument with
{name}`BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn` gives a $`C^n` solution and
graph map. After a cutoff, the graph map describes the local stable manifold at a hyperbolic
equilibrium ({module -checked}`TauCeti.Analysis.ODE.LyapunovPerron.Local`), so these results upgrade
that Lipschitz graph to a $`C^1` one.

The same implicit function argument applies to a family of nonlinearities $`M(c)`,
$`\varepsilon`-Lipschitz for every value of a parameter $`c` in a Banach space. If
$`(c, x) \mapsto M c x` is uniformly $`C^n` near the points $`(c_0, \gamma_0 t)` of the solution
$`\gamma_0` with nonlinearity $`M c_0`, the superposition $`(c, \gamma) \mapsto M c \circ \gamma` is
jointly $`C^n` ({name}`BoundedContinuousFunction.contDiffAt_prod_comp_of_uniformContDiffOn`), and
the solution and the graph map are jointly $`C^n` in $`\xi` and $`c`. The partial derivative in
$`\gamma` is controlled by the Lipschitz constant $`\varepsilon` alone, through the bound on the
derivative of a Lipschitz map.

## Main declarations

* {forward}`ContinuousLinearMap.contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn`: the
  Lyapunov--Perron solution is $`C^n` in its parameter when the nonlinearity is uniformly $`C^n`
  near the solution.
* {forward}`ContinuousLinearMap.contDiffAt_lyapunovPerronSolution`: the Lyapunov--Perron solution is
  $`C^1` in its parameter at every parameter whose solution stays a positive distance inside the
  region where the nonlinearity is $`C^1` with uniformly continuous derivative.
* {forward}`ContinuousLinearMap.fderiv_lyapunovPerronSolution_apply`: its derivative solves the
  variational Lyapunov--Perron equation.
* {forward}`ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn`: the graph
  map is $`C^n` at such parameters.
* {forward}`ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap`: the Lyapunov--Perron graph map
  is $`C^1` at such parameters.
* {forward}`ContinuousLinearMap.contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn` and
  {forward}`ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap_prod_of_uniformContDiffOn`: the
  solution and the graph map of a family of nonlinearities $`M(c)` are jointly $`C^n` in $`\xi` and
  $`c`.

## References

* C. Chicone, _Ordinary Differential Equations with Applications_, 2nd ed., Springer, 2006,
  Section 4.3 (smoothness of the stable manifold via the fixed-point equation).
* W. A. Coppel, _Dichotomies in Stability Theory_, Lecture Notes in Mathematics 629, Springer,
  1978, Chapter 5.
-/

public section

open Metric NormedSpace Set Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {K α ε : ℝ≥0} {A P : X →L[ℝ] X} {N : X → X}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hα : 0 < α) (hN : LipschitzWith ε N) (hsmall : 2 * K * ε < α)

omit [CompleteSpace X] in
include hs in
/-- The homogeneous term of the Lyapunov--Perron equation is bounded by $`K \|\xi\|` in forward
time. -/
private theorem norm_exp_smul_apply_le (ξ : X) (t : ℝ≥0) :
    ‖exp ((t : ℝ) • A) (P ξ)‖ ≤ K * ‖ξ‖ :=
  calc ‖exp ((t : ℝ) • A) (P ξ)‖ ≤ K * Real.exp (-α * t) * ‖ξ‖ := hs t t.val_nonneg ξ
    _ ≤ K * 1 * ‖ξ‖ := by
      gcongr
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 α.coe_nonneg) t.val_nonneg)
    _ = K * ‖ξ‖ := by ring

/-- The homogeneous term $`\xi \mapsto (t \mapsto \exp(t A)(P(\xi)))` of the Lyapunov--Perron
equation, as a bounded linear map into bounded continuous curves on $`[0, \infty)`. -/
private def lyapunovPerronHomogeneousCLM : X →L[ℝ] (ℝ≥0 →ᵇ X) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ≥0 ↦ exp ((t : ℝ) • A) (P ξ))
        (((differentiable_exp_smul_const ℝ A).continuous.comp NNReal.continuous_coe).clm_apply
          continuous_const)
        (K * ‖ξ‖) (norm_exp_smul_apply_le hs ξ)
      map_add' := fun ξ ζ ↦ by ext t; simp
      map_smul' := fun c ξ ↦ by ext t; simp }
    K fun ξ ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity)
      (norm_exp_smul_apply_le hs ξ)

private theorem lyapunovPerronHomogeneousCLM_apply (ξ : X) (t : ℝ≥0) :
    lyapunovPerronHomogeneousCLM hs ξ t = exp ((t : ℝ) • A) (P ξ) :=
  (rfl)

/-- The Lyapunov--Perron operator splits as the homogeneous term plus the integral operator
applied to the superposition $`N \circ \gamma`. -/
private theorem lyapunovPerronMap_eq_add (ξ : X) (γ : ℝ≥0 →ᵇ X) :
    lyapunovPerronMap A P N hs hu hα hN ξ γ =
      lyapunovPerronHomogeneousCLM hs ξ +
        lyapunovPerronIntegralCLM A P hs hu hα (γ.comp N hN) := by
  ext t
  simp [lyapunovPerronHomogeneousCLM_apply]

/-- The Lyapunov--Perron solution is the homogeneous term plus the integral operator applied to
the superposition of the nonlinearity with the solution. -/
private theorem lyapunovPerronSolution_eq_add (ξ : X) :
    lyapunovPerronSolution A P N hs hu hα hN hsmall ξ =
      lyapunovPerronHomogeneousCLM hs ξ + lyapunovPerronIntegralCLM A P hs hu hα
        ((lyapunovPerronSolution A P N hs hu hα hN hsmall ξ).comp N hN) := by
  rw [← lyapunovPerronMap_eq_add hs hu hα hN]
  exact (isFixedPt_lyapunovPerronSolution hs hu hα hN hsmall ξ).symm

include hsmall in
/-- Postcomposing an operator of norm at most {lean}`ε` with the Lyapunov--Perron integral operator
gives an operator of norm less than $`1`. -/
private theorem norm_lyapunovPerronIntegralCLM_comp_lt_one {D : (ℝ≥0 →ᵇ X) →L[ℝ] ℝ≥0 →ᵇ X}
    (hD : ‖D‖ ≤ ε) : ‖lyapunovPerronIntegralCLM A P hs hu hα ∘L D‖ < 1 := by
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  have hsmallR : 2 * (K : ℝ) * ε < α := by exact_mod_cast hsmall
  calc _ ≤ ‖lyapunovPerronIntegralCLM A P hs hu hα‖ * ‖D‖ := opNorm_comp_le _ _
    _ ≤ 2 * K / α * ε := mul_le_mul (norm_lyapunovPerronIntegralCLM_le hs hu hα) hD
        (norm_nonneg _) (by positivity)
    _ = 2 * K * ε / α := by ring
    _ < 1 := (div_lt_one hαR).2 hsmallR

/-- A solution of the Lyapunov--Perron equation $`\gamma = E \xi + I (N \circ \gamma)` is the
Lyapunov--Perron solution, by uniqueness of the fixed point of the contraction. -/
private theorem eq_lyapunovPerronSolution_of_eq_add {ξ : X} {γ : ℝ≥0 →ᵇ X}
    (hγ : γ = lyapunovPerronHomogeneousCLM hs ξ +
      lyapunovPerronIntegralCLM A P hs hu hα (γ.comp N hN)) :
    γ = lyapunovPerronSolution A P N hs hu hα hN hsmall ξ := by
  have hfix : γ = lyapunovPerronMap A P N hs hu hα hN ξ γ := by
    rw [lyapunovPerronMap_eq_add hs hu hα hN]
    exact hγ
  exact eq_lyapunovPerronSolution hs hu hα hN hsmall fun t ↦ by
    rw [← lyapunovPerronMap_apply hs hu hα hN, ← hfix]

include hsmall in
/-- *The implicit function argument.* Let the solutions $`S(q)` of a family of equations
$`\gamma = H q + I (\Theta (q, \gamma))`, indexed by a normed space of parameters, be unique. If
{lean}`H` and {lean}`Θ` are $`C^n` ($`n \ge 1`) and $`\gamma \mapsto \Theta (q_0, \gamma)` is
{lean}`ε`-Lipschitz, then {lean}`S` is $`C^n` at {lean}`q₀`: the partial derivative in $`\gamma` of
$`\gamma - (H q + I (\Theta (q, \gamma)))` is the identity minus an operator of norm at most
$`2 K \varepsilon / \alpha < 1`. -/
private theorem contDiffAt_of_eq_add_lyapunovPerronIntegralCLM {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] {n : ℕ} (hn : 1 ≤ n)
    {H : Q → ℝ≥0 →ᵇ X} (hH : ContDiff ℝ n H) {Θ : Q × (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X} {q₀ : Q}
    {γ₀ : ℝ≥0 →ᵇ X}
    (hΘ : ContDiffAt ℝ n Θ (q₀, γ₀)) (hΘε : LipschitzWith ε fun γ ↦ Θ (q₀, γ))
    (hγ₀ : γ₀ = H q₀ + lyapunovPerronIntegralCLM A P hs hu hα (Θ (q₀, γ₀)))
    {S : Q → ℝ≥0 →ᵇ X}
    (hS : ∀ q γ, γ = H q + lyapunovPerronIntegralCLM A P hs hu hα (Θ (q, γ)) → γ = S q) :
    ContDiffAt ℝ n S q₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn0 : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  set I := lyapunovPerronIntegralCLM A P hs hu hα
  -- The solutions are the fixed points of `Φ (q, ·)`, where `Φ (q, γ) = H q + I (Θ (q, γ))`.
  set Φ : Q × (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X := fun p ↦ H p.1 + I (Θ p)
  have hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ (q₀, γ₀) :=
    (hH.contDiffAt.comp (q₀, γ₀) contDiffAt_fst).add (I.contDiff.contDiffAt.comp (q₀, γ₀) hΘ)
  have hΘd : HasFDerivAt Θ (fderiv ℝ Θ (q₀, γ₀)) (q₀, γ₀) :=
    (hΘ.differentiableAt hn0).hasFDerivAt
  have hΦ' : HasFDerivAt Φ (fderiv ℝ H q₀ ∘L fst ℝ Q (ℝ≥0 →ᵇ X) + I ∘L fderiv ℝ Θ (q₀, γ₀))
      (q₀, γ₀) :=
    (((hH.differentiable hn0) q₀).hasFDerivAt.comp (q₀, γ₀) hasFDerivAt_fst).add
      (I.hasFDerivAt.comp (q₀, γ₀) hΘd)
  -- The partial derivative of `Θ` in `γ` has norm at most the Lipschitz constant `ε`.
  set D := fderiv ℝ Θ (q₀, γ₀) ∘L inr ℝ Q (ℝ≥0 →ᵇ X)
  have hD : ‖D‖ ≤ ε := (hΘd.comp γ₀ (hasFDerivAt_prodMk_right q₀ γ₀)).le_of_lipschitz hΘε
  have hpartial : fderiv ℝ Φ (q₀, γ₀) ∘L inr ℝ Q (ℝ≥0 →ᵇ X) = I ∘L D := by
    rw [hΦ'.fderiv]
    ext h : 1
    simp [D]
  refine hΦ.contDiffAt_of_isFixedPt_of_norm_lt_one hn0 hγ₀.symm
    (hpartial ▸ norm_lyapunovPerronIntegralCLM_comp_lt_one hs hu hα hsmall hD)
    (Filter.Eventually.of_forall fun p hp ↦ (hS p.1 p.2 hp.symm).symm)

variable {N' : X → X →L[ℝ] X} {s : Set X} {δ : ℝ} {ξ₀ : X}

/-- *The Lyapunov--Perron solution is $`C^n` in its parameter.* Suppose that the nonlinearity
{lean}`N` is uniformly $`C^n` on a set {lean}`s` ({name}`TauCeti.UniformContDiffOn`), and that the
values of the Lyapunov--Perron solution with parameter {lean}`ξ₀` stay a distance $`\delta > 0`
inside {lean}`s`. Then the solution, as a bounded continuous curve with the sup norm, is $`C^n` in
the parameter near {lean}`ξ₀`. -/
theorem contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn {n : ℕ}
    (hNn : TauCeti.UniformContDiffOn ℝ n N s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ n (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ := by
  cases n with
  | zero =>
    exact (contDiff_zero.2 (lipschitzWith_lyapunovPerronSolution hs hu hα hN hsmall).continuous
      ).contDiffAt
  | succ m =>
    exact contDiffAt_of_eq_add_lyapunovPerronIntegralCLM hs hu hα hsmall le_add_self
      (lyapunovPerronHomogeneousCLM hs).contDiff (Θ := fun p ↦ p.2.comp N hN)
      ((BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn hN hNn hδ hξ₀).comp
        (ξ₀, lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀) contDiffAt_snd)
      (BoundedContinuousFunction.lipschitz_comp hN)
      (lyapunovPerronSolution_eq_add hs hu hα hN hsmall ξ₀)
      fun _ _ hγ ↦ eq_lyapunovPerronSolution_of_eq_add hs hu hα hN hsmall hγ

/-- *The Lyapunov--Perron solution is $`C^1` in its parameter.* Suppose that the nonlinearity
{lean}`N` has derivative $`N'(x)` at every point $`x` of a set {lean}`s`, with {lean}`N'` uniformly
continuous on {lean}`s`, and that the values of the Lyapunov--Perron solution with parameter
{lean}`ξ₀` stay a distance $`\delta > 0` inside {lean}`s`. Then the solution, as a bounded
continuous curve with the sup norm, depends continuously differentiably on the parameter near
{lean}`ξ₀`. -/
theorem contDiffAt_lyapunovPerronSolution
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ 1 (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ :=
  contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn hs hu hα hN hsmall
    (hN.uniformContDiffOn_one hNs hN') hδ hξ₀

/-- *The derivative of the Lyapunov--Perron solution solves the variational equation.* Under the
hypotheses of {name}`ContinuousLinearMap.contDiffAt_lyapunovPerronSolution`, the derivative $`\eta`
of the solution $`\gamma_0` at {lean}`ξ₀` in the direction {lean}`v` satisfies the Lyapunov--Perron
equation of the linearization along $`\gamma_0`:

$`\eta(t) = \exp(t A)(P(v)) + \operatorname{lyapunovPerronIntegral}(A, P, s \mapsto N'(\gamma_0(s))(\eta(s)))(t)`.
-/
theorem fderiv_lyapunovPerronSolution_apply
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s)
    (v : X) (t : ℝ≥0) :
    fderiv ℝ (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ v t =
      exp ((t : ℝ) • A) (P v) + lyapunovPerronIntegral A P
        (fun s ↦ N' (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ s.toNNReal)
          (fderiv ℝ (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ v s.toNNReal)) t := by
  set S := lyapunovPerronSolution A P N hs hu hα hN hsmall
  set D := fderiv ℝ S ξ₀
  obtain ⟨Φ, hΦ⟩ := BoundedContinuousFunction.exists_eq_comp hN hNs hN'.continuousOn
    fun t ↦ hξ₀ t (mem_ball_self hδ)
  have hS : HasFDerivAt S D ξ₀ :=
    ((contDiffAt_lyapunovPerronSolution hs hu hα hN hsmall hNs hN' hδ hξ₀).differentiableAt
      one_ne_zero).hasFDerivAt
  -- Differentiate the fixed-point identity `S ξ = E ξ + I (N ∘ S ξ)` at `ξ₀`.
  have hrhs : HasFDerivAt S (lyapunovPerronHomogeneousCLM hs +
      lyapunovPerronIntegralCLM A P hs hu hα ∘L BoundedContinuousFunction.applyCLM Φ ∘L D) ξ₀ := by
    have h := (lyapunovPerronHomogeneousCLM hs).hasFDerivAt.add
      ((lyapunovPerronIntegralCLM A P hs hu hα).hasFDerivAt.comp ξ₀
        ((BoundedContinuousFunction.hasFDerivAt_comp hN hNs hN' hδ hξ₀ hΦ).comp ξ₀ hS))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦
      lyapunovPerronSolution_eq_add hs hu hα hN hsmall ξ)
  have hD := congrArg (fun L : X →L[ℝ] ℝ≥0 →ᵇ X ↦ L v t) (hS.unique hrhs)
  simpa [lyapunovPerronHomogeneousCLM_apply, hΦ] using hD

/-- *The Lyapunov--Perron graph map is $`C^n`* at every parameter whose solution stays
a positive distance inside the region where the nonlinearity is uniformly $`C^n`. -/
theorem contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn {n : ℕ}
    (hNn : TauCeti.UniformContDiffOn ℝ n N s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ n (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) ξ₀ := by
  rw [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact ((BoundedContinuousFunction.evalCLM ℝ 0).contDiff.contDiffAt.comp ξ₀
    (contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn hs hu hα hN hsmall hNn hδ hξ₀)).sub
    P.contDiff.contDiffAt

/-- *The Lyapunov--Perron graph map is $`C^1`* at every parameter whose solution stays a
positive distance inside the region where the nonlinearity is $`C^1` with uniformly continuous
derivative. -/
theorem contDiffAt_lyapunovPerronGraphMap
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ 1 (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) ξ₀ :=
  contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn hs hu hα hN hsmall
    (hN.uniformContDiffOn_one hNs hN') hδ hξ₀

/-- The derivative of a Lyapunov--Perron graph is evaluation at zero of the derivative of
its bounded forward solution, minus the fixed stable projection. -/
theorem fderiv_lyapunovPerronGraphMap
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    fderiv ℝ (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) ξ₀ =
      BoundedContinuousFunction.evalCLM ℝ 0 ∘L
        fderiv ℝ (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ - P := by
  have hS := ((contDiffAt_lyapunovPerronSolution hs hu hα hN hsmall
    hNs hN' hδ hξ₀).differentiableAt one_ne_zero).hasFDerivAt
  have h := ((BoundedContinuousFunction.evalCLM ℝ 0).hasFDerivAt.comp ξ₀ hS).sub
    P.hasFDerivAt
  rw [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact h.fderiv

section Parametric

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  {M : Λ → X → X} (hM : ∀ c, LipschitzWith ε (M c)) {u : Set (Λ × X)} {c₀ : Λ}

/-- *The Lyapunov--Perron solution depends smoothly on a parameter of the nonlinearity.* Let $`M(c)`
be {lean}`ε`-Lipschitz nonlinearities depending on a parameter $`c` in a Banach space, with
$`(c, x) \mapsto M c x` uniformly $`C^n` on a set {lean}`u` ({name}`TauCeti.UniformContDiffOn`), for
some $`n \ge 1`. If the points $`(c_0, \gamma_0 t)` of the Lyapunov--Perron solution $`\gamma_0`
with nonlinearity {lean}`M c₀` and parameter {lean}`ξ₀` stay a distance $`\delta > 0` inside
{lean}`u`, then the solution, as a bounded continuous curve with the sup norm, is jointly $`C^n` in
the parameter $`\xi` and the nonlinearity parameter $`c` near $`(\xi_0, c_0)`. -/
theorem contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn {n : ℕ} (hn : 1 ≤ n)
    (hMn : TauCeti.UniformContDiffOn ℝ n (fun p : Λ × X ↦ M p.1 p.2) u) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (c₀, lyapunovPerronSolution A P (M c₀) hs hu hα (hM c₀) hsmall ξ₀ t) δ ⊆ u) :
    ContDiffAt ℝ n
      (fun p : X × Λ ↦ lyapunovPerronSolution A P (M p.2) hs hu hα (hM p.2) hsmall p.1)
      (ξ₀, c₀) := by
  set γ₀ := lyapunovPerronSolution A P (M c₀) hs hu hα (hM c₀) hsmall ξ₀
  have hsup := BoundedContinuousFunction.contDiffAt_prod_comp_of_uniformContDiffOn hM hMn hδ hξ₀
  -- The superposition `((ξ, c), γ) ↦ M c ∘ γ`, read through `((ξ, c), γ) ↦ (c, γ)`.
  have hΘ : ContDiffAt ℝ n (fun p : (X × Λ) × (ℝ≥0 →ᵇ X) ↦ p.2.comp (M p.1.2) (hM p.1.2))
      ((ξ₀, c₀), γ₀) :=
    hsup.comp ((ξ₀, c₀), γ₀) ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact contDiffAt_of_eq_add_lyapunovPerronIntegralCLM hs hu hα hsmall hn
    ((lyapunovPerronHomogeneousCLM hs).contDiff.comp (fst ℝ X Λ).contDiff) hΘ
    (BoundedContinuousFunction.lipschitz_comp (hM c₀))
    (lyapunovPerronSolution_eq_add hs hu hα (hM c₀) hsmall ξ₀)
    fun q _ hγ ↦ eq_lyapunovPerronSolution_of_eq_add hs hu hα (hM q.2) hsmall hγ

/-- *The Lyapunov--Perron graph map depends smoothly on a parameter of the nonlinearity*, under the
hypotheses of
{name}`ContinuousLinearMap.contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn`:
$`(\xi, c) \mapsto \operatorname{lyapunovPerronGraphMap}(A, P, M(c), \ldots, \xi)` is $`C^n` at
$`(\xi_0, c_0)`. -/
theorem contDiffAt_lyapunovPerronGraphMap_prod_of_uniformContDiffOn {n : ℕ} (hn : 1 ≤ n)
    (hMn : TauCeti.UniformContDiffOn ℝ n (fun p : Λ × X ↦ M p.1 p.2) u) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (c₀, lyapunovPerronSolution A P (M c₀) hs hu hα (hM c₀) hsmall ξ₀ t) δ ⊆ u) :
    ContDiffAt ℝ n
      (fun p : X × Λ ↦ lyapunovPerronGraphMap A P (M p.2) hs hu hα (hM p.2) hsmall p.1)
      (ξ₀, c₀) := by
  simp only [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact ((BoundedContinuousFunction.evalCLM ℝ 0).contDiff.contDiffAt.comp (ξ₀, c₀)
    (contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn hs hu hα hsmall hM hn hMn hδ
      hξ₀)).sub (P.contDiff.comp contDiff_fst).contDiffAt

end Parametric

end ContinuousLinearMap

end
