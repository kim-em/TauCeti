/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the trajectories of {forward_lean (ns := ProbabilityTheory.Kernel)}`partialTraj` at a
fixed time

For a chain with state space $`X(j)` at time $`j`, a trajectory up to time $`n` is a path
$`\prod_{j \in \operatorname{Iic}(n)} X(j)`, and {forward}`TauCeti.Probability.pathEval`
evaluates it at a time $`i \le n`. This file records how the law of the state at a fixed time
behaves under Mathlib's {name}`ProbabilityTheory.Kernel.partialTraj`. For a fixed state space,
{forward}`TauCeti.Probability.chainStep` lifts a family of state transition kernels to kernels on
prefixes by reading their last state; this is shared by homogeneous and time-dependent Markov
chains.

## Main definitions

* {forward}`TauCeti.Probability.pathEval`: evaluation of a path indexed by {name}`Finset.Iic` $`n`
  at a time $`i \le n`.
* {forward}`TauCeti.Probability.chainStep`: a state transition lifted to the last state of a prefix.

## Main results

* {forward}`ProbabilityTheory.Kernel.partialTraj_map_pathEval`: the state at time $`t \le b` of a
  trajectory up to time $`b` has the same law as the state at time $`t` of a trajectory up to time
  $`t`.
* {forward}`ProbabilityTheory.Kernel.partialTraj_map_pathEval_left`: started at a path $`y` up to
  time $`a \le b`, the state at time $`a` is $`y(a)`.
* {forward}`ProbabilityTheory.Kernel.partialTraj_succ_map_pathEval`: started at a path up to time
  $`n`, the state at time $`n + 1` has law $`\kappa n`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

/-- Evaluation at time $`i \le n` of a path indexed by the times {lean}`Finset.Iic n`. The state
spaces $`X(j)` may depend on the time $`j`. -/
def pathEval {n : ℕ} {X : Iic n → Type*} (i : ℕ) (hi : i ≤ n) (x : Π j, X j) :
    X ⟨i, mem_Iic.2 hi⟩ :=
  x ⟨i, mem_Iic.2 hi⟩

/-- Unfolding lemma for {name}`pathEval`. -/
@[simp]
theorem pathEval_apply {n : ℕ} {X : Iic n → Type*} (i : ℕ) (hi : i ≤ n) (x : Π j, X j) :
    pathEval i hi x = x ⟨i, mem_Iic.2 hi⟩ := (rfl)

/-- Evaluation of a path at a fixed time is measurable. -/
@[fun_prop]
theorem measurable_pathEval {n : ℕ} {X : Iic n → Type*} [∀ j, MeasurableSpace (X j)] (i : ℕ)
    (hi : i ≤ n) : Measurable (pathEval (X := X) i hi) :=
  measurable_pi_apply _

variable {E : Type*} [MeasurableSpace E]

/-- The transition out of a finite path uses its last state. -/
def chainStep (P : ℕ → Kernel E E) (n : ℕ) : Kernel (Iic n → E) E :=
  (P n).comap (pathEval n le_rfl) (measurable_pathEval n le_rfl)

/-- The path transition is the comap of the state transition along the last coordinate. -/
theorem chainStep_def (P : ℕ → Kernel E E) (n : ℕ) :
    chainStep P n = (P n).comap (pathEval n le_rfl) (measurable_pathEval n le_rfl) := (rfl)

/-- Evaluation of the transition kernel on a finite path. -/
@[simp]
theorem chainStep_apply (P : ℕ → Kernel E E) (n : ℕ) (x : Iic n → E) :
    chainStep P n x = P n (pathEval n le_rfl x) := (rfl)

instance (P : ℕ → Kernel E E) (n : ℕ) [IsMarkovKernel (P n)] :
    IsMarkovKernel (chainStep P n) := by
  rw [chainStep_def]
  infer_instance

instance (P : ℕ → Kernel E E) (n : ℕ) [IsFiniteKernel (P n)] :
    IsFiniteKernel (chainStep P n) := by
  rw [chainStep_def]
  infer_instance

instance (P : ℕ → Kernel E E) (n : ℕ) [IsSFiniteKernel (P n)] :
    IsSFiniteKernel (chainStep P n) := by
  rw [chainStep_def]
  infer_instance

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

open TauCeti.Probability

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))} [∀ n, IsMarkovKernel (κ n)]

/-- The state at time $`t \le b` of a trajectory up to time {lean}`b` only depends on the trajectory
up to time {lean}`t`. -/
theorem partialTraj_map_pathEval (a : ℕ) {b t : ℕ} (ht : t ≤ b) :
    (partialTraj κ a b).map (pathEval t ht) = (partialTraj κ a t).map (pathEval t le_rfl) := by
  rw [← partialTraj_map_frestrictLe₂ a ht]
  -- `pathEval t ht` is `pathEval t le_rfl ∘ frestrictLe₂ ht` by unfolding both sides.
  exact map_comp_right _ (Preorder.measurable_frestrictLe₂ ht) (measurable_pathEval t le_rfl)

/-- Started at a path $`y` up to time $`a \le b`, a trajectory up to time {lean}`b` is at time
{lean}`a` in the state $`y(a)`. -/
theorem partialTraj_map_pathEval_left {a b : ℕ} (hab : a ≤ b) :
    (partialTraj κ a b).map (pathEval a hab) =
      deterministic (pathEval a le_rfl) (measurable_pathEval a le_rfl) := by
  rw [partialTraj_map_pathEval, partialTraj_self, id_map]

/-- One step of the trajectory: started at a path up to time {lean}`n`, the state at time $`n + 1`
has law {lean}`κ n`. This is Mathlib's {name}`ProbabilityTheory.Kernel.map_partialTraj_succ_self`,
with its evaluation map written as {name}`pathEval`. -/
theorem partialTraj_succ_map_pathEval (n : ℕ) :
    (partialTraj κ n (n + 1)).map (pathEval (n + 1) le_rfl) = κ n :=
  map_partialTraj_succ_self n

end ProbabilityTheory.Kernel
