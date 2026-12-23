/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Piecewise
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-horizon optimal control problems

A {forward_lean}`TauCeti.ControlProblem n m` is a set
{forward (full := TauCeti.ControlProblem.U)}`U` of control values in $`\mathbb{R}^m`, dynamics
$`f : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^n`, a running cost
$`L : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}`, a terminal cost
$`g : \mathbb{R}^n \to \mathbb{R}` and a terminal time
{forward (full := TauCeti.ControlProblem.T)}`T`, where $`\mathbb{R}^n` is
{forward_lean}`EuclideanSpace ℝ (Fin n)`. A control is a measurable function
$`\alpha : \mathbb{R} \to \mathbb{R}^m` with values in
{forward (full := TauCeti.ControlProblem.U)}`U`. Its trajectory from the initial time $`t` and the
initial state $`x` is a solution in Carathéodory's sense: a curve $`y`, continuous on $`[t, T]`,
with $`y(s) = x + \int_t^s f(y(r), \alpha(r))\,dr` for every $`s \in [t, T]`. Nothing is asked of
$`y` outside $`[t, T]`. An admissible pair also asks that $`s \mapsto f(y(s), \alpha(s))` and
$`s \mapsto L(y(s), \alpha(s))` be integrable on $`[t, T]`, since Mathlib's integral of a function
that is not integrable is $`0`. The cost of a pair is $`\int_t^T L(y(s), \alpha(s))\,ds + g(y(T))`.

## Main definitions

* {forward}`TauCeti.ControlProblem`: a finite-horizon optimal control problem.
* {forward}`TauCeti.ControlProblem.IsAdmissiblePair`: a control together with its trajectory.
* {forward}`TauCeti.ControlProblem.cost` and {forward}`TauCeti.ControlProblem.costs`: the cost of a
  pair, and the set of costs of the admissible pairs from $`(t, x)`.

## Main results

* {forward}`TauCeti.ControlProblem.IsAdmissiblePair.apply_initial`: a trajectory starts at its
  initial state, and {forward}`TauCeti.ControlProblem.IsAdmissiblePair.cost_terminal`: from the
  terminal time every admissible pair costs
  {forward_lean (ns := TauCeti.ControlProblem.IsAdmissiblePair)}`g x`.
* {forward}`TauCeti.ControlProblem.IsAdmissiblePair.restrict`: an admissible pair from $`(t, x)` is
  admissible from $`(\tau, y \tau)` for every $`\tau \ge t`, and
  {forward}`TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_integral_add_cost` splits its cost at
  $`\tau`.
* {forward}`TauCeti.ControlProblem.IsAdmissiblePair.piecewise`: following an admissible pair
  $`(\alpha, y)` from $`(t, x)` before $`\tau` and an admissible pair $`(\beta, z)` from
  $`(\tau, y \tau)` from $`\tau` on gives an admissible pair from $`(t, x)`;
  {forward}`TauCeti.ControlProblem.IsAdmissiblePair.cost_piecewise` computes its cost.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit [69b65dd][PDEAtlas-69b65dd], the files Response.lean and Restart.lean of
PDE/Hyperbolic/HamiltonJacobi/Control, Apache-2.0.

## References

* D. Liberzon, _Calculus of Variations and Optimal Control Theory: A Concise Introduction_,
  Princeton University Press, 2012, §3.3.1 and §5.1.

[PDEAtlas-69b65dd]: https://github.com/lean-dojo/PDEAtlas/tree/69b65dd04186182aa355898ce14a82f2ba3a8834
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- A finite-horizon optimal control problem: a set {forward (full := TauCeti.ControlProblem.U)}`U`
of control values in $`\mathbb{R}^m`, dynamics
$`f : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^n`, a running cost
{forward (full := TauCeti.ControlProblem.L)}`L`, a terminal cost
{forward (full := TauCeti.ControlProblem.g)}`g` and a terminal time
{forward (full := TauCeti.ControlProblem.T)}`T`. -/
structure ControlProblem (n m : ℕ) where
  /-- The set of control values. -/
  U : Set (EuclideanSpace ℝ (Fin m))
  /-- The dynamics $`y' = f(y, u)`. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- The running cost. -/
  L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- The terminal cost. -/
  g : EuclideanSpace ℝ (Fin n) → ℝ
  /-- The terminal time. -/
  T : ℝ

namespace ControlProblem

variable {n m : ℕ} (P : ControlProblem n m)

/-- An admissible pair from the initial time {lean}`t` and the initial state {lean}`x`: a measurable
control {lean}`α` with values in {name}`U` and a trajectory {lean}`y`, continuous on $`[t, T]`,
along which the velocity $`f(y, \alpha)` and the running cost $`L(y, \alpha)` are integrable on
$`[t, T]`, and which satisfies $`y(s) = x + \int_t^s f(y(r), \alpha(r))\,dr` for every
$`s \in [t, T]`. -/
structure IsAdmissiblePair (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (α : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  measurable : Measurable α
  mem : ∀ s, α s ∈ P.U
  continuousOn : ContinuousOn y (Icc t P.T)
  integrableOn_f : IntegrableOn (fun s ↦ P.f (y s) (α s)) (Icc t P.T)
  integrableOn_L : IntegrableOn (fun s ↦ P.L (y s) (α s)) (Icc t P.T)
  eq_integral : ∀ s ∈ Icc t P.T, y s = x + ∫ r in t..s, P.f (y r) (α r)

/-- The cost of a control {lean}`α` and a trajectory {lean}`y` from the initial time {lean}`t`:
$`\int_t^T L(y(s), \alpha(s))\,ds + g(y(T))`. -/
noncomputable def cost (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ s in t..P.T, P.L (y s) (α s)) + P.g (y P.T)

/-- The set of costs of the admissible pairs from $`(t, x)`. -/
def costs (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {c | ∃ α y, P.IsAdmissiblePair t x α y ∧ P.cost t α y = c}

variable {P} {t τ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {α β : ℝ → EuclideanSpace ℝ (Fin m)}
  {y z : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Unfold the cost into its running and terminal parts. -/
theorem cost_def : P.cost t α y = (∫ s in t..P.T, P.L (y s) (α s)) + P.g (y P.T) := (rfl)

/-- A cost is attainable exactly when an admissible pair has that cost. -/
theorem mem_costs {c : ℝ} : c ∈ P.costs t x ↔ ∃ α y, P.IsAdmissiblePair t x α y ∧
    P.cost t α y = c := Iff.rfl

@[simp] theorem cost_self (α : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    P.cost P.T α y = P.g (y P.T) := by
  simp [cost]

namespace IsAdmissiblePair

/-- The cost of an admissible pair belongs to the set of attainable costs. -/
theorem cost_mem_costs (h : P.IsAdmissiblePair t x α y) : P.cost t α y ∈ P.costs t x :=
  ⟨α, y, h, rfl⟩

/-- A trajectory starts at its initial state. -/
theorem apply_initial (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) : y t = x := by
  simpa using h.eq_integral t ⟨le_rfl, ht⟩

/-- From the terminal time, every admissible pair from {lean}`x` costs {forward_lean}`g x`. -/
theorem cost_terminal (h : P.IsAdmissiblePair P.T x α y) : P.cost P.T α y = P.g x := by
  rw [cost_self, h.apply_initial le_rfl]

/-- The velocity along an admissible pair is integrable on subintervals of $`[t, T]`. -/
theorem intervalIntegrable_f (h : P.IsAdmissiblePair t x α y) {a b : ℝ} (ha : a ∈ Icc t P.T)
    (hb : b ∈ Icc t P.T) : IntervalIntegrable (fun s ↦ P.f (y s) (α s)) volume a b :=
  (h.integrableOn_f.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The running cost along an admissible pair is integrable on subintervals of $`[t, T]`. -/
theorem intervalIntegrable_L (h : P.IsAdmissiblePair t x α y) {a b : ℝ} (ha : a ∈ Icc t P.T)
    (hb : b ∈ Icc t P.T) : IntervalIntegrable (fun s ↦ P.L (y s) (α s)) volume a b :=
  (h.integrableOn_L.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- An admissible pair from $`(t, x)` is admissible from {lean}`(τ, y τ)` for every $`\tau \ge t`.
-/
theorem restrict (h : P.IsAdmissiblePair t x α y) (htτ : t ≤ τ) :
    P.IsAdmissiblePair τ (y τ) α y where
  measurable := h.measurable
  mem := h.mem
  continuousOn := h.continuousOn.mono (Icc_subset_Icc_left htτ)
  integrableOn_f := h.integrableOn_f.mono_set (Icc_subset_Icc_left htτ)
  integrableOn_L := h.integrableOn_L.mono_set (Icc_subset_Icc_left htτ)
  eq_integral s hs := by
    have hτ : τ ∈ Icc t P.T := ⟨htτ, hs.1.trans hs.2⟩
    have hs' : s ∈ Icc t P.T := ⟨htτ.trans hs.1, hs.2⟩
    rw [h.eq_integral s hs', h.eq_integral τ hτ, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable_f ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ) (h.intervalIntegrable_f hτ hs')]

/-- The cost of an admissible pair from {lean}`t` is its running cost on $`[t, \tau]` plus its cost
from {lean}`τ`. -/
theorem cost_eq_integral_add_cost (h : P.IsAdmissiblePair t x α y) (htτ : t ≤ τ)
    (hτ : τ ≤ P.T) :
    P.cost t α y = (∫ s in t..τ, P.L (y s) (α s)) + P.cost τ α y := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, htτ.trans hτ⟩
  have hT : P.T ∈ Icc t P.T := ⟨htτ.trans hτ, le_rfl⟩
  rw [cost, cost, ← add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_L ht ⟨htτ, hτ⟩) (h.intervalIntegrable_L ⟨htτ, hτ⟩ hT)]

/-- Following an admissible pair $`(\alpha, y)` from $`(t, x)` before $`\tau \ge t` and an
admissible pair $`(\beta, z)` from {lean}`(τ, y τ)` from {lean}`τ` on gives an admissible pair from
$`(t, x)`. -/
theorem piecewise (h₁ : P.IsAdmissiblePair t x α y) (h₂ : P.IsAdmissiblePair τ (y τ) β z)
    (htτ : t ≤ τ) : P.IsAdmissiblePair t x ((Iio τ).piecewise α β) ((Iio τ).piecewise y z) := by
  have hf := integrableOn_piecewise_Iio h₁.integrableOn_f h₂.integrableOn_f
  have hL := integrableOn_piecewise_Iio h₁.integrableOn_L h₂.integrableOn_L
  have heq := (Iio τ).piecewise_op₂ y z α β (fun _ ↦ P.f)
  rw [heq] at hf
  rw [(Iio τ).piecewise_op₂ y z α β (fun _ ↦ P.L)] at hL
  refine ⟨Measurable.piecewise (measurableSet_Iio (a := τ)) h₁.measurable h₂.measurable,
    fun s ↦ ?_, ?_, hf, hL,
    fun s hs ↦ ?_⟩
  · by_cases hs : s ∈ Iio τ
    · simpa [piecewise_eq_of_mem _ _ _ hs] using h₁.mem s
    · simpa [piecewise_eq_of_notMem _ _ _ hs] using h₂.mem s
  · rcases le_or_gt τ P.T with hτ | hτ
    · rw [← Icc_union_Icc_eq_Icc htτ hτ]
      refine ContinuousOn.union_of_isClosed ((h₁.continuousOn.mono
        (Icc_subset_Icc_right hτ)).congr fun s hs ↦ ?_) (h₂.continuousOn.congr fun s hs ↦ ?_)
        isClosed_Icc isClosed_Icc
      · rcases hs.2.lt_or_eq with hs' | rfl
        · exact piecewise_eq_of_mem _ _ _ hs'
        · exact (piecewise_eq_of_notMem _ _ _ (lt_irrefl s)).trans (h₂.apply_initial hτ)
      · exact piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hs.1)
    · exact h₁.continuousOn.congr fun s hs ↦ piecewise_eq_of_mem _ _ _ (hs.2.trans_lt hτ)
  rcases lt_or_ge s τ with hsτ | hτs
  · rw [piecewise_eq_of_mem _ _ _ hsτ, h₁.eq_integral s hs]
    exact congrArg _ (intervalIntegral.integral_congr_Ioo_of_le hs.1 fun r hr ↦ by
      simp [piecewise_eq_of_mem (Iio τ) _ _ (hr.2.trans hsτ)])
  · have hτ' : τ ∈ Icc t P.T := ⟨htτ, hτs.trans hs.2⟩
    have hi {a b : ℝ} (ha : a ∈ Icc t P.T) (hb : b ∈ Icc t P.T) :=
      (hf.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable (μ := volume)
    rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hτs), h₂.eq_integral s ⟨hτs, hs.2⟩,
      h₁.eq_integral τ hτ', ← intervalIntegral.integral_add_adjacent_intervals
      (hi ⟨le_rfl, htτ.trans hτ'.2⟩ hτ') (hi hτ' hs), ← heq,
      integral_piecewise_Iio_left htτ, integral_piecewise_Iio_right hτs, add_assoc]

/-- The cost of the concatenation of $`(\alpha, y)` before {lean}`τ` and $`(\beta, z)` from
{lean}`τ` on is the running cost of $`(\alpha, y)` on $`[t, \tau]` plus the cost of $`(\beta, z)`
from {lean}`τ`. -/
theorem cost_piecewise (h₁ : P.IsAdmissiblePair t x α y) (h₂ : P.IsAdmissiblePair τ (y τ) β z)
    (htτ : t ≤ τ) (hτ : τ ≤ P.T) :
    P.cost t ((Iio τ).piecewise α β) ((Iio τ).piecewise y z) =
      (∫ s in t..τ, P.L (y s) (α s)) + P.cost τ β z := by
  rw [(h₁.piecewise h₂ htτ).cost_eq_integral_add_cost htτ hτ,
    cost_def, cost_def, ← (Iio τ).piecewise_op₂ y z α β (fun _ ↦ P.L),
    integral_piecewise_Iio_left htτ, integral_piecewise_Iio_right hτ,
    piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hτ)]

end IsAdmissiblePair

end ControlProblem

end TauCeti
