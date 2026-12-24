/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Flow.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological pressure of continuous flows

For a continuous real flow $`\phi` on a uniform space and a continuous potential
$`F : C(X, \mathbb{R})`, the topological pressure of the flow is the pressure of its time-$`1` map
for the potential $`F_1(x) = \int_0^1 F(\phi(s, x))\, ds`, the integral of $`F` along the unit flow
segment from $`x`:

$$`\operatorname{flowTopologicalPressure}(\phi, F) = \operatorname{topologicalPressure}(\phi(1), F_1).`

The Birkhoff sums of $`F_1` under the time-$`1` map are the integrals of $`F` along flow segments of
integer length: $`\operatorname{birkhoffSum}(\phi(1), F_1, n, x) = \int_0^n F(\phi(s, x))\, ds`. For
the zero potential the flow pressure is the topological entropy of the time-$`1` map.

## Main definitions

* {forward}`TauCeti.flowTimeOnePotential` ϕ F: the potential
  $`F_1(x) = \int_0^1 F(\phi(s, x))\, ds`.
* {forward}`TauCeti.flowTopologicalPressure` ϕ F: the pressure
  $`\operatorname{topologicalPressure}(\phi(1), F_1)`.

## Main results

* {forward}`TauCeti.intervalIntegrable_comp_flow`: $`s \mapsto F(\phi(s, x))` is interval
  integrable.
* {forward}`TauCeti.intervalIntegral_comp_flow_add`: orbit integrals split at an intermediate time.
* {forward}`TauCeti.continuous_flowTimeOnePotential`: $`F_1` is continuous.
* {forward}`TauCeti.birkhoffSum_flowTimeOnePotential`:
  $`\operatorname{birkhoffSum}(\phi(1), F_1, n, x) = \int_0^n F(\phi(s, x))\, ds`.
* {forward}`TauCeti.flowTopologicalPressure_zero`:
  $`\operatorname{flowTopologicalPressure}(\phi, 0) = \operatorname{coverEntropy}(\phi(1), \operatorname{univ})`.
* {forward}`TauCeti.flowTopologicalPressure_mono`,
  {forward}`TauCeti.flowTopologicalPressure_add_const`: monotonicity in the potential and
  $`P(\phi, F + c) = P(\phi, F) + c`.
* {forward}`TauCeti.intervalIntegral_comp_timeChange`,
  {forward}`TauCeti.flowTimeOnePotential_timeChange`: orbit integrals of $`c \cdot F` for the time
  change $`t \mapsto \phi(c \cdot t)` are orbit integrals of $`F` for $`\phi` over segments $`c`
  times as long.
* {forward}`TauCeti.flowTopologicalPressure_id`: for the trivial flow, $`F_1 = F` and the flow
  pressure is the pressure of the identity map.

## References

* R. Bowen and D. Ruelle, _The ergodic theory of Axiom A flows_, Invent. Math. 29 (1975),
  181–202: the topological pressure of a flow, as the pressure of its time-$`1` map for the
  potential $`F_1`.
-/

public section

namespace TauCeti

open Dynamics Set intervalIntegral

section Potential

variable {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))

/-- The integral of a potential {lean}`F` along the unit flow segment starting at {lean}`x`:
$`F_1(x) = \int_0^1 F(\phi(s, x))\, ds`. -/
noncomputable def flowTimeOnePotential (x : X) : ℝ :=
  ∫ s in (0 : ℝ)..1, F (ϕ s x)

theorem flowTimeOnePotential_def (x : X) :
    flowTimeOnePotential ϕ F x = ∫ s in (0 : ℝ)..1, F (ϕ s x) :=
  (rfl)

/-- The time-$`1` potential $`F_1` of a continuous potential is continuous. -/
theorem continuous_flowTimeOnePotential : Continuous (flowTimeOnePotential ϕ F) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun x s ↦ F (ϕ s x))
    (F.continuous.comp (ϕ.continuous continuous_snd continuous_fst)) 0 1

/-- A continuous function composed with a flow line, $`s \mapsto F(\phi(s, x))`, is interval
integrable. -/
theorem intervalIntegrable_comp_flow {E : Type*} [NormedAddCommGroup E] (F : C(X, E)) (x : X)
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable (fun s ↦ F (ϕ s x)) μ a b :=
  (F.continuous.comp' (ϕ.continuous_eval_const x)).intervalIntegrable a b

/-- The integral of {lean}`F` along the flow line from {lean}`x` over $`[0, a + b]` splits at time
{lean}`a`, with the second integral taken along the flow line from {lean}`ϕ a x`. -/
theorem intervalIntegral_comp_flow_add (a b : ℝ) (x : X) :
    (∫ s in (0 : ℝ)..(a + b), F (ϕ s x)) =
      (∫ s in (0 : ℝ)..a, F (ϕ s x)) + ∫ s in (0 : ℝ)..b, F (ϕ s (ϕ a x)) := by
  have hshift : (∫ s in (0 : ℝ)..b, F (ϕ s (ϕ a x))) = ∫ s in a..(a + b), F (ϕ s x) := by
    simp_rw [← ϕ.map_add]
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ F (ϕ s x)), zero_add, add_comm b]
  rw [hshift, integral_add_adjacent_intervals
    (intervalIntegrable_comp_flow ϕ F x _ _) (intervalIntegrable_comp_flow ϕ F x _ _)]

/-- The Birkhoff sums of $`F_1` under the time-$`1` map are the integrals of {lean}`F` along flow
segments of integer length. -/
theorem birkhoffSum_flowTimeOnePotential (n : ℕ) (x : X) :
    birkhoffSum (ϕ 1) (flowTimeOnePotential ϕ F) n x = ∫ s in (0 : ℝ)..n, F (ϕ s x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hit : (ϕ 1)^[n] x = ϕ n x := by rw [← ϕ.map_nsmul, nsmul_one]
    rw [birkhoffSum_succ_apply, ih, hit, Nat.cast_succ, intervalIntegral_comp_flow_add,
      flowTimeOnePotential_def]

/-- The integral of $`c \cdot F` along the segment $`[0,t]` of the time change by {lean}`c` is the
integral of {lean}`F` along the segment $`[0,c \cdot t]` of the original flow. -/
theorem intervalIntegral_comp_timeChange (c t : ℝ) (x : X) :
    ∫ s in (0 : ℝ)..t, (c • F) (ϕ.timeChange c s x) = ∫ s in (0 : ℝ)..c * t, F (ϕ s x) := by
  simp only [Flow.timeChange_apply, smul_apply, intervalIntegral.integral_smul,
    smul_integral_comp_mul_left (fun s ↦ F (ϕ s x)), mul_zero]

/-- The time-$`1` potential of $`c \cdot F` for the time change by {lean}`c` is the integral of
{lean}`F` along the flow segment of length {lean}`c`. -/
@[simp]
theorem flowTimeOnePotential_timeChange (c : ℝ) (x : X) :
    flowTimeOnePotential (ϕ.timeChange c) (c • F) x = ∫ s in (0 : ℝ)..c, F (ϕ s x) := by
  rw [flowTimeOnePotential_def, intervalIntegral_comp_timeChange, mul_one]

end Potential

section Pressure

variable {X : Type*} [UniformSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))

/-- The topological pressure of a continuous real flow {lean}`ϕ` for a continuous potential
{lean}`F`: the pressure of the time-$`1` map for the potential
$`F_1(x) = \int_0^1 F(\phi(s, x))\, ds`. -/
noncomputable def flowTopologicalPressure : EReal :=
  topologicalPressure (ϕ 1) (flowTimeOnePotential ϕ F)

theorem flowTopologicalPressure_def :
    flowTopologicalPressure ϕ F = topologicalPressure (ϕ 1) (flowTimeOnePotential ϕ F) :=
  (rfl)

/-- The pressure of a flow for the zero potential is the topological entropy of its time-$`1`
map. -/
@[simp]
theorem flowTopologicalPressure_zero : flowTopologicalPressure ϕ 0 = coverEntropy (ϕ 1) univ := by
  have : flowTimeOnePotential ϕ 0 = 0 := by
    funext x
    simp [flowTimeOnePotential_def]
  rw [flowTopologicalPressure_def, this, topologicalPressure_zero]

variable {F} in
/-- The pressure of a flow is monotone in the potential. -/
theorem flowTopologicalPressure_mono {G : C(X, ℝ)} (h : ∀ x, F x ≤ G x) :
    flowTopologicalPressure ϕ F ≤ flowTopologicalPressure ϕ G :=
  topologicalPressure_mono fun x ↦ integral_mono_on zero_le_one
    (intervalIntegrable_comp_flow ϕ F x _ _) (intervalIntegrable_comp_flow ϕ G x _ _)
    fun _ _ ↦ h _

/-- Adding a constant {lean}`c` to the potential adds {lean}`c` to the pressure of a flow. -/
theorem flowTopologicalPressure_add_const (c : ℝ) :
    flowTopologicalPressure ϕ (F + ContinuousMap.const X c) = flowTopologicalPressure ϕ F + c := by
  have : flowTimeOnePotential ϕ (F + ContinuousMap.const X c) =
      fun x ↦ flowTimeOnePotential ϕ F x + c := by
    funext x
    simp only [flowTimeOnePotential_def, add_apply, ContinuousMap.const_apply]
    rw [integral_add (intervalIntegrable_comp_flow ϕ F x _ _) intervalIntegrable_const]
    simp
  rw [flowTopologicalPressure_def, this, topologicalPressure_add_const, flowTopologicalPressure_def]

/-- For the trivial flow the time-$`1` potential is {lean}`F` itself. -/
@[simp]
theorem flowTimeOnePotential_id : flowTimeOnePotential (Flow.id ℝ X) F = F := by
  funext x
  simp [flowTimeOnePotential_def]

/-- For the trivial flow the flow pressure is the pressure of the identity map. -/
@[simp]
theorem flowTopologicalPressure_id :
    flowTopologicalPressure (Flow.id ℝ X) F = topologicalPressure id F := by
  rw [flowTopologicalPressure_def, flowTimeOnePotential_id, Flow.id_apply]

end Pressure

end TauCeti
