/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Dynamics.BirkhoffSum.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import Mathlib.Topology.ContinuousMap.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded perturbations of the potential

Topological pressure only sees the Birkhoff sums of a potential up to a bounded error: if
$`\operatorname{birkhoffSum}(T, \varphi, n, x) \le \operatorname{birkhoffSum}(T, \psi, n, x) + C`
for all $`n` and $`x`, then $`P(T, \varphi) \le P(T, \psi)`. This gives, for a map $`T` of a uniform
space:

* the Lipschitz bound: if $`|\varphi x - \psi x| \le c` for all $`x`, then
  $`P(T, \varphi) \le P(T, \psi) + c`; for continuous potentials on a compact space this is
  $`P(T, \varphi) \le P(T, \psi) + \|\varphi - \psi\|`;
* a bounded potential has infinite pressure exactly when
  $`\operatorname{coverEntropy}(T, \operatorname{univ}) = \top`;
* invariance under bounded coboundaries: $`P(T, \varphi + \psi \circ T - \psi) = P(T, \varphi)` for
  bounded $`\psi`, because the Birkhoff sums of $`\psi \circ T - \psi` telescope to
  $`\psi (T^n x) - \psi x`.

## Main results

* {forward}`TauCeti.topologicalPressure_le_of_birkhoffSum_le`: pressure is monotone under domination
  of the Birkhoff sums up to a constant.
* {forward}`TauCeti.topologicalPressure_le_add_of_le`: $`\varphi \le \psi + c` gives
  $`P(T, \varphi) \le P(T, \psi) + c`.
* {forward}`TauCeti.topologicalPressure_le_add_norm_sub`:
  $`P(T, \varphi) \le P(T, \psi) + \|\varphi - \psi\|` for $`\varphi \psi : C(X, \mathbb{R})` on a
  compact space.
* {forward}`TauCeti.topologicalPressure_eq_top_iff`: a bounded potential has pressure $`\top` iff
  the topological entropy is $`\top`.
* {forward}`TauCeti.topologicalPressure_add_coboundary`:
  $`P(T, \varphi + \psi \circ T - \psi) = P(T, \varphi)` for bounded $`\psi`.

## References

* Peter Walters, _An Introduction to Ergodic Theory_, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 9.7: the Lipschitz bound $`|P(T, \varphi) - P(T, \psi)| \le \|\varphi - \psi\|`, the
  equivalence $`P(T, \varphi) = \infty \leftrightarrow h(T) = \infty`, and invariance
  $`P(T, \varphi + \psi \circ T - \psi) = P(T, \varphi)`.
-/

public section

namespace TauCeti

open Dynamics Set Filter ExpGrowth
open scoped ENNReal Uniformity

variable {X : Type*} {T : X → X} {φ ψ : X → ℝ} {U : SetRel X X} {n : ℕ}

/-- If the Birkhoff sums of {lean}`φ` at time {lean}`n` are at most those of {lean}`ψ` plus
{lean}`C`, then the pressure sum of {lean}`φ` is at most $`\exp C` times that of {lean}`ψ`. -/
theorem pressureNetSum_le_exp_mul {C : ℝ}
    (h : ∀ x, birkhoffSum T φ n x ≤ birkhoffSum T ψ n x + C) :
    pressureNetSum T φ U n ≤ ENNReal.ofReal (Real.exp C) * pressureNetSum T ψ U n := by
  rw [pressureNetSum_le_iff]
  intro s hs
  refine le_trans ?_ (mul_le_mul_right hs.sum_le_pressureNetSum _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h x]))

/-- If the Birkhoff sums of {lean}`φ` are at most those of {lean}`ψ` plus a constant {lean}`C`,
uniformly in time and space, then the pressure of {lean}`φ` at every entourage is at most that of
{lean}`ψ`. -/
theorem netPressureEntourage_le_of_birkhoffSum_le {C : ℝ}
    (h : ∀ n x, birkhoffSum T φ n x ≤ birkhoffSum T ψ n x + C) (U : SetRel X X) :
    netPressureEntourage T φ U ≤ netPressureEntourage T ψ U := by
  rw [netPressureEntourage_def, netPressureEntourage_def]
  exact expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top
    (Eventually.of_forall fun n ↦ pressureNetSum_le_exp_mul (h n))

/-- If the Birkhoff sums of {lean}`φ` are at most those of {lean}`ψ` plus a constant {lean}`C`,
uniformly in time and space, then $`P(T, \varphi) \le P(T, \psi)`. -/
theorem topologicalPressure_le_of_birkhoffSum_le [UniformSpace X] {C : ℝ}
    (h : ∀ n x, birkhoffSum T φ n x ≤ birkhoffSum T ψ n x + C) :
    topologicalPressure T φ ≤ topologicalPressure T ψ := by
  rw [topologicalPressure_def, topologicalPressure_def]
  exact iSup₂_mono fun U _ ↦ netPressureEntourage_le_of_birkhoffSum_le h U

/-- Potentials whose Birkhoff sums differ by a bounded amount have the same pressure. -/
theorem topologicalPressure_eq_of_abs_birkhoffSum_sub_le [UniformSpace X] {C : ℝ}
    (h : ∀ n x, |birkhoffSum T φ n x - birkhoffSum T ψ n x| ≤ C) :
    topologicalPressure T φ = topologicalPressure T ψ := by
  refine le_antisymm (topologicalPressure_le_of_birkhoffSum_le (C := C) fun n x ↦ ?_)
    (topologicalPressure_le_of_birkhoffSum_le (C := C) fun n x ↦ ?_)
  · linarith [le_abs_self (birkhoffSum T φ n x - birkhoffSum T ψ n x), h n x]
  · linarith [neg_abs_le (birkhoffSum T φ n x - birkhoffSum T ψ n x), h n x]

/-- If $`\varphi \le \psi + c` pointwise, then $`P(T, \varphi) \le P(T, \psi) + c`. -/
theorem topologicalPressure_le_add_of_le [UniformSpace X] {c : ℝ} (h : ∀ x, φ x ≤ ψ x + c) :
    topologicalPressure T φ ≤ topologicalPressure T ψ + c :=
  (topologicalPressure_mono h).trans_eq (topologicalPressure_add_const T ψ c)

/-- The Lipschitz bound for pressure: if $`|\varphi x - \psi x| \le c` for every $`x`, then
$`P(T, \varphi) \le P(T, \psi) + c`. -/
theorem topologicalPressure_le_add_of_abs_sub_le [UniformSpace X] {c : ℝ}
    (h : ∀ x, |φ x - ψ x| ≤ c) :
    topologicalPressure T φ ≤ topologicalPressure T ψ + c :=
  topologicalPressure_le_add_of_le fun x ↦ by linarith [le_abs_self (φ x - ψ x), h x]

/-- If $`|\varphi x - \psi x| \le c` for every $`x` and $`P(T, \psi) \ne \top`, then
$`P(T, \varphi) \ne \top`. -/
theorem topologicalPressure_ne_top_of_abs_sub_le [UniformSpace X] {c : ℝ}
    (h : ∀ x, |φ x - ψ x| ≤ c) (hψ : topologicalPressure T ψ ≠ ⊤) :
    topologicalPressure T φ ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.add_ne_top hψ (EReal.coe_ne_top c))
    (topologicalPressure_le_add_of_abs_sub_le h)

/-- If $`|\varphi x - \psi x| \le c` for every $`x` and $`P(T, \psi) \ne \bot`, then
$`P(T, \varphi) \ne \bot`. -/
theorem topologicalPressure_ne_bot_of_abs_sub_le [UniformSpace X] {c : ℝ}
    (h : ∀ x, |φ x - ψ x| ≤ c) (hψ : topologicalPressure T ψ ≠ ⊥) :
    topologicalPressure T φ ≠ ⊥ := by
  rintro hp
  have h₂ := topologicalPressure_le_add_of_abs_sub_le (T := T) fun x ↦
    abs_sub_comm (ψ x) (φ x) ▸ h x
  rw [hp, EReal.bot_add, le_bot_iff] at h₂
  exact hψ h₂

/-- The Lipschitz bound for pressure, in real form: if $`|\varphi x - \psi x| \le c` for every $`x`
and the pressure of {lean}`ψ` is finite, then $`|P(T, \varphi) - P(T, \psi)| \le c`. -/
theorem abs_toReal_topologicalPressure_sub_le [UniformSpace X] {c : ℝ}
    (h : ∀ x, |φ x - ψ x| ≤ c) (hψ : topologicalPressure T ψ ≠ ⊤)
    (hψ' : topologicalPressure T ψ ≠ ⊥) :
    |(topologicalPressure T φ).toReal - (topologicalPressure T ψ).toReal| ≤ c := by
  have h' : ∀ x, |ψ x - φ x| ≤ c := fun x ↦ abs_sub_comm (ψ x) (φ x) ▸ h x
  have h₁ := topologicalPressure_le_add_of_abs_sub_le (T := T) h
  have h₂ := topologicalPressure_le_add_of_abs_sub_le (T := T) h'
  rw [← EReal.coe_toReal (topologicalPressure_ne_top_of_abs_sub_le h hψ)
    (topologicalPressure_ne_bot_of_abs_sub_le h hψ'), ← EReal.coe_toReal hψ hψ'] at h₁ h₂
  have h₁' := EReal.coe_le_coe_iff.mp (by simpa only [← EReal.coe_add] using h₁)
  have h₂' := EReal.coe_le_coe_iff.mp (by simpa only [← EReal.coe_add] using h₂)
  rw [abs_le]
  constructor <;> linarith

/-- A potential bounded by {lean}`c` in absolute value has pressure $`\top` iff the topological
entropy of {lean}`T` is $`\top`. -/
theorem topologicalPressure_eq_top_iff [UniformSpace X] {c : ℝ} (h : ∀ x, |φ x| ≤ c) :
    topologicalPressure T φ = ⊤ ↔ coverEntropy T univ = ⊤ := by
  rw [← topologicalPressure_zero]
  refine not_iff_not.mp ⟨topologicalPressure_ne_top_of_abs_sub_le (c := c) fun x ↦ ?_,
    topologicalPressure_ne_top_of_abs_sub_le (c := c) fun x ↦ ?_⟩ <;> simpa using h x

/-- Invariance of pressure under bounded coboundaries: if $`|\psi x| \le c` for every $`x`, then
$`P(T, \varphi + \psi \circ T - \psi) = P(T, \varphi)`. -/
theorem topologicalPressure_add_coboundary [UniformSpace X] {c : ℝ} (hψ : ∀ x, |ψ x| ≤ c) :
    topologicalPressure T (φ + (ψ ∘ T - ψ)) = topologicalPressure T φ := by
  refine topologicalPressure_eq_of_abs_birkhoffSum_sub_le (C := 2 * c) fun n x ↦ ?_
  rw [birkhoffSum_add_apply, add_sub_cancel_left, birkhoffSum_comp_sub_self_apply]
  exact (abs_sub _ _).trans (by linarith [hψ (T^[n] x), hψ x])

section Compact

variable [UniformSpace X] [CompactSpace X]

/-- The Lipschitz bound for continuous potentials on a compact space:
$`P(T, \varphi) \le P(T, \psi) + \|\varphi - \psi\|`. -/
theorem topologicalPressure_le_add_norm_sub (T : X → X) (φ ψ : C(X, ℝ)) :
    topologicalPressure T φ ≤ topologicalPressure T ψ + ‖φ - ψ‖ :=
  topologicalPressure_le_add_of_abs_sub_le fun x ↦ by
    simpa [Real.norm_eq_abs] using (φ - ψ).norm_coe_le_norm x

/-- On a compact space, a continuous potential has pressure $`\top` iff the topological entropy is
$`\top`. -/
theorem topologicalPressure_continuousMap_eq_top_iff (T : X → X) (φ : C(X, ℝ)) :
    topologicalPressure T φ = ⊤ ↔ coverEntropy T univ = ⊤ :=
  topologicalPressure_eq_top_iff (c := ‖φ‖) fun x ↦ by
    simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x

/-- A continuous potential on a nonempty compact space has pressure above $`\bot`. -/
theorem topologicalPressure_ne_bot_of_nonempty [Nonempty X] (T : X → X) (φ : C(X, ℝ)) :
    topologicalPressure T φ ≠ ⊥ := by
  apply topologicalPressure_ne_bot_of_abs_sub_le (ψ := (0 : X → ℝ)) (c := ‖φ‖)
  · intro x
    simpa only [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs] using φ.norm_coe_le_norm x
  · rw [topologicalPressure_zero]
    exact (EReal.bot_lt_zero.trans_le (coverEntropy_nonneg T univ_nonempty)).ne'

/-- Invariance of pressure under continuous coboundaries on a compact space:
$`P(T, \varphi + \psi \circ T - \psi) = P(T, \varphi)`. -/
theorem topologicalPressure_add_coboundary_continuousMap (T : X → X) (φ : X → ℝ)
    (ψ : C(X, ℝ)) :
    topologicalPressure T (φ + (ψ ∘ T - ψ)) = topologicalPressure T φ :=
  topologicalPressure_add_coboundary (c := ‖ψ‖) fun x ↦ by
    simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm x

end Compact

end TauCeti
