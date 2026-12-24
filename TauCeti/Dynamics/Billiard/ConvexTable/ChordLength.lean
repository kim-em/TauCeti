/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.Deriv.Norm.Sub
import TauCeti.Dynamics.Billiard.GeneratingFunction
import TauCeti.Topology.Order.OrderClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# The chord length of a convex table

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}` and billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`). The chord length
$`L(s, s_1) = |\gamma(s_1) - \gamma(s)|` ({forward}`TauCeti.ConvexTable.chordLength`) is minus the
generating function $`S` of the underlying strictly convex billiard table
({name}`TauCeti.StrictConvexBilliardTable.generatingFunction`), and on the open set
$`s < s_1 < s + \mathcal{l}`:

* it is positive ({forward}`TauCeti.ConvexTable.chordLength_pos`) and of class $`C^k`
  ({forward}`TauCeti.ConvexTable.contDiffOn_chordLength`), in particular differentiable
  ({forward}`TauCeti.ConvexTable.differentiableAt_chordLength`), and invariant under the diagonal
  translation ({forward}`TauCeti.ConvexTable.chordLength_add_period`) and under translating either
  argument alone ({forward}`TauCeti.ConvexTable.chordLength_add_period_left`,
  {forward}`TauCeti.ConvexTable.chordLength_add_period_right`);
* along the graph of the lift, $`\partial L/\partial s = -\cos \delta` and
  $`\partial L/\partial s_1 = \cos \delta_1`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_chordLength_left`,
  {forward}`TauCeti.ConvexTable.hasDerivAt_chordLength_right`), the identity
  $`\cos \delta_1 \, ds_1 - \cos \delta \, ds = dL`;
* the mixed derivative is $`\partial_{s_1}\partial_s L = \sin \delta \sin \delta_1 / L > 0`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_deriv_chordLength_left`,
  {forward}`TauCeti.ConvexTable.sin_mul_sin_div_chordLength_pos`); it exists for every table of
  class $`C^1`, since $`\partial_s L(s, s_1) = -\langle \tau(s), u \rangle` with $`u` the unit chord
  needs only one derivative of $`\gamma` at $`s_1`.

The chord length is continuous on all of $`\mathbb{R} \times \mathbb{R}`
({forward}`TauCeti.ConvexTable.continuous_chordLength`). At the boundary of the domain, $`L`
vanishes on the lines $`s_1 = s` and $`s_1 = s + \mathcal{l}`
({forward}`TauCeti.ConvexTable.chordLength_self`,
{forward}`TauCeti.ConvexTable.chordLength_self_add_period`), where it is not differentiable in
$`s_1` ({forward}`TauCeti.ConvexTable.not_differentiableAt_chordLength_self`,
{forward}`TauCeti.ConvexTable.not_differentiableAt_chordLength_self_add_period`): by unit speed, its
one-sided derivatives in $`s_1` there are $`+1` from the right and $`-1` from the left
({forward}`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Ici`,
{forward}`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Iic`,
{forward}`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Ici_add_period`,
{forward}`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Iic_add_period`).

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The *chord length* $`L(s, s_1) = |\gamma(s_1) - \gamma(s)|` of a convex table. -/
def chordLength (s s₁ : ℝ) : ℝ := ‖T s₁ - T s‖

theorem chordLength_def (s s₁ : ℝ) : T.chordLength s s₁ = ‖T s₁ - T s‖ :=
  (rfl)

/-- The chord length is minus the generating function of the underlying strictly convex billiard
table. -/
theorem chordLength_eq_neg_generatingFunction (s s₁ : ℝ) :
    T.chordLength s s₁ = -T.toStrictConvexBilliardTable.generatingFunction s s₁ := by
  rw [StrictConvexBilliardTable.generatingFunction_def, neg_neg, coe_toStrictConvexBilliardTable,
    chordLength_def]

theorem chordLength_nonneg (s s₁ : ℝ) : 0 ≤ T.chordLength s s₁ := norm_nonneg _

theorem chordLength_comm (s s₁ : ℝ) : T.chordLength s₁ s = T.chordLength s s₁ := by
  rw [chordLength_def, chordLength_def, ← neg_sub, norm_neg]

/-- The chord length is invariant under translating its first argument by the period. -/
@[simp]
theorem chordLength_add_period_left (s s₁ : ℝ) :
    T.chordLength (s + ℓ) s₁ = T.chordLength s s₁ := by
  rw [chordLength_def, chordLength_def, T.apply_add_period]

/-- The chord length is invariant under translating its second argument by the period. -/
@[simp]
theorem chordLength_add_period_right (s s₁ : ℝ) :
    T.chordLength s (s₁ + ℓ) = T.chordLength s s₁ := by
  rw [chordLength_def, chordLength_def, T.apply_add_period]

/-- The chord length is invariant under the diagonal translation by the period. -/
theorem chordLength_add_period (s s₁ : ℝ) :
    T.chordLength (s + ℓ) (s₁ + ℓ) = T.chordLength s s₁ := by
  rw [chordLength_add_period_left, chordLength_add_period_right]

@[simp]
theorem chordLength_self (s : ℝ) : T.chordLength s s = 0 := by
  simp [chordLength_def]

theorem chordLength_self_add_period (s : ℝ) : T.chordLength s (s + ℓ) = 0 := by
  rw [chordLength_add_period_right, chordLength_self]

/-- The chord length is continuous on all of $`\mathbb{R} \times \mathbb{R}`, including the lines
$`s_1 = s` and $`s_1 = s + \mathcal{l}` where it vanishes. -/
theorem continuous_chordLength : Continuous fun p : ℝ × ℝ => T.chordLength p.1 p.2 := by
  simp only [chordLength_def]
  have hT := T.contDiff.continuous
  fun_prop

/-- The chord length is positive on its domain $`s < s_1 < s + \mathcal{l}`. -/
theorem chordLength_pos {s s₁ : ℝ} (h : s₁ ∈ Ioo s (s + ℓ)) : 0 < T.chordLength s s₁ := by
  rw [← T.toStrictConvexBilliardTable_period] at h
  simpa [chordLength_def, sub_eq_zero] using T.toStrictConvexBilliardTable.apply_ne_of_mem_Ioo h

/-- *The chord length is of class $`C^k`* on its domain $`\{(s, s_1) : s < s_1 < s + \ell\}`. -/
theorem contDiffOn_chordLength :
    ContDiffOn ℝ k (fun p : ℝ × ℝ => T.chordLength p.1 p.2) {p | p.2 ∈ Ioo p.1 (p.1 + ℓ)} := by
  intro p hp
  have hne : T p.2 ≠ T p.1 := sub_ne_zero.1 (norm_pos_iff.1 (T.chordLength_pos hp))
  refine ((contDiffAt_billiardGeneratingFunction T.contDiff.contDiffAt T.contDiff.contDiffAt
    hne).neg.congr_of_eventuallyEq (.of_forall fun q => ?_)).contDiffWithinAt
  simp only [chordLength_def, billiardGeneratingFunction_def, neg_neg]

/-- The chord length is differentiable, as a function of both endpoints, at every chord
$`(s, s_1)` with $`s < s_1 < s + \mathcal{l}`. -/
theorem differentiableAt_chordLength {p : ℝ × ℝ} (hp : p.2 ∈ Ioo p.1 (p.1 + ℓ)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => T.chordLength q.1 q.2) p :=
  (T.contDiffOn_chordLength.contDiffAt ((isOpen_setOf_mem_Ioo_add ℓ).mem_nhds hp))
    |>.differentiableAt (by exact_mod_cast (zero_lt_one.trans_le T.one_le).ne')

/-! ### First and mixed derivatives along the graph of the lift -/

/-- *$`\partial L/\partial s = -\cos \delta`* along the graph of the lift: at
$`s_1 = F_1(s, \delta)`. -/
theorem hasDerivAt_chordLength_left {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => T.chordLength s' (T.billiardLift (s, δ)).1) (-Real.cos δ) s := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have h := (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_left
    (T.toStrictConvexBilliardTable.apply_nextParam_ne (s := s) hv)).neg
  rw [T.toStrictConvexBilliardTable.inner_deriv_chordDir_nextParam hv] at h
  rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  exact h.congr_of_eventuallyEq (.of_forall fun s' => T.chordLength_eq_neg_generatingFunction _ _)

/-- *$`\partial L/\partial s_1 = \cos \delta_1`* along the graph of the lift: at
$`s_1 = F_1(s, \delta)`, with $`\delta_1 = F_2(s, \delta)`. -/
theorem hasDerivAt_chordLength_right {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (T.chordLength s) (Real.cos (T.billiardLift (s, δ)).2)
      (T.billiardLift (s, δ)).1 := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have hd := T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_right
    (T.toStrictConvexBilliardTable.apply_nextParam_ne (s := s) hv)
  have h := hd.neg
  rw [hd.deriv.symm.trans
    (T.toStrictConvexBilliardTable.deriv_generatingFunction_right_nextParam hv), neg_neg] at h
  rw [T.cos_billiardLift_snd hδ, T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  have he : T.chordLength s = fun t => -T.toStrictConvexBilliardTable.generatingFunction s t :=
    funext (T.chordLength_eq_neg_generatingFunction s)
  rw [he]
  exact h

/-- *The mixed derivative of the chord length* along the graph of the lift:
$`\partial_{s_1}\partial_s L = \sin \delta \sin \delta_1 / L` at $`s_1 = F_1(s, \delta)`, with
$`\delta_1 = F_2(s, \delta)` and $`L = L(s, s_1)`. -/
theorem hasDerivAt_deriv_chordLength_left {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t => deriv (fun s' => T.chordLength s' t) s)
      (Real.sin δ * Real.sin (T.billiardLift (s, δ)).2 /
        T.chordLength s (T.billiardLift (s, δ)).1) (T.billiardLift (s, δ)).1 := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  have h := (T.toStrictConvexBilliardTable.hasDerivAt_deriv_generatingFunction_left_nextParam
    (s := s) hv).neg
  have he : (fun t => deriv (fun s' => T.chordLength s' t) s) =
      fun t => -deriv (fun s' => T.toStrictConvexBilliardTable.generatingFunction s' t) s := by
    funext t
    simp only [chordLength_eq_neg_generatingFunction, deriv.fun_neg]
  have hpt : (T.billiardLift (s, δ)).1 = T.toStrictConvexBilliardTable.nextParam s (Real.cos δ) :=
    by rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  rw [he, hpt]
  convert h using 1
  rw [neg_neg, Real.sin_eq_sqrt_one_sub_cos_sq hδ.1.le hδ.2.le,
    Real.sin_eq_sqrt_one_sub_cos_sq hδ₁.1.le hδ₁.2.le, T.cos_billiardLift_snd hδ, chordLength_def,
    coe_toStrictConvexBilliardTable, mul_div_assoc]

/-- The mixed derivative of the chord length is positive along the graph of the lift. -/
theorem sin_mul_sin_div_chordLength_pos {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    0 < Real.sin δ * Real.sin (T.billiardLift (s, δ)).2 /
      T.chordLength s (T.billiardLift (s, δ)).1 := by
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2)
    (Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2)) (T.chordLength_pos (T.billiardLift_fst_mem_Ioo hδ))

/-! ### Collapsed chords -/

/-- On the diagonal $`s_1 = s` the one-sided derivative of $`L(s, \cdot)` from the right is $`+1`.
-/
theorem hasDerivWithinAt_chordLength_Ici (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) 1 (Ici s) s := by
  have h := (T.hasDerivAt s).hasDerivWithinAt.hasDerivWithinAt_norm_sub_Ici
  rw [norm_deriv] at h
  exact h.congr (fun t _ => T.chordLength_def s t) (T.chordLength_def s s)

/-- On the diagonal $`s_1 = s` the one-sided derivative of $`L(s, \cdot)` from the left is $`-1`. -/
theorem hasDerivWithinAt_chordLength_Iic (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) (-1) (Iic s) s := by
  have h := (T.hasDerivAt s).hasDerivWithinAt.hasDerivWithinAt_norm_sub_Iic
  rw [norm_deriv] at h
  exact h.congr (fun t _ => T.chordLength_def s t) (T.chordLength_def s s)

/-- On the line $`s_1 = s + \mathcal{l}` the one-sided derivative of $`L(s, \cdot)` from the right
is $`+1`. -/
theorem hasDerivWithinAt_chordLength_Ici_add_period (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) 1 (Ici (s + ℓ)) (s + ℓ) := by
  rw [← funext (T.chordLength_add_period_left s)]
  exact T.hasDerivWithinAt_chordLength_Ici (s + ℓ)

/-- On the line $`s_1 = s + \mathcal{l}` the one-sided derivative of $`L(s, \cdot)` from the left is
$`-1`. -/
theorem hasDerivWithinAt_chordLength_Iic_add_period (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) (-1) (Iic (s + ℓ)) (s + ℓ) := by
  rw [← funext (T.chordLength_add_period_left s)]
  exact T.hasDerivWithinAt_chordLength_Iic (s + ℓ)

/-- *The chord length is not differentiable on the diagonal* $`s_1 = s`, where it behaves like
$`|s_1 - s|`. -/
theorem not_differentiableAt_chordLength_self (s : ℝ) :
    ¬DifferentiableAt ℝ (T.chordLength s) s := fun h => by
  have h₁ := (uniqueDiffWithinAt_Ici s).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (T.hasDerivWithinAt_chordLength_Ici s)
  have h₂ := (uniqueDiffWithinAt_Iic s).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (T.hasDerivWithinAt_chordLength_Iic s)
  linarith

/-- *The chord length is not differentiable on the line* $`s_1 = s + \mathcal{l}`, where it behaves
like $`|s_1 - s - \mathcal{l}|`. -/
theorem not_differentiableAt_chordLength_self_add_period (s : ℝ) :
    ¬DifferentiableAt ℝ (T.chordLength s) (s + ℓ) := by
  rw [← funext (T.chordLength_add_period_left s)]
  exact T.not_differentiableAt_chordLength_self (s + ℓ)

end ConvexTable

end TauCeti
