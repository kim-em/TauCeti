/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Classification calibration of convex surrogate losses

A margin-based surrogate loss $`\Phi : \mathbb{R} \to \mathbb{R}` charges $`\Phi(-y u)` for a real
score $`u` and a label $`y = \pm1`. When the label is $`+1` with probability $`\eta`, the expected
charge is the *conditional surrogate risk*
$`\operatorname{condSurrogateRisk}(\Phi, \eta, u) = \eta \Phi(-u) + (1 - \eta) \Phi(u)`.

The surrogate is _classification calibrated_ (Bartlett, Jordan and McAuliffe) if for every
$`\eta \ne 1/2` the infimum of the conditional surrogate risk over the scores of the wrong sign
(those $`u` with $`u (\eta - 1/2) \le 0`) is strictly larger than its unrestricted infimum. This
file proves the _attained-minimizer sign guarantee_, which does not assert that a minimum is
attained: for a convex $`\Phi` with $`\Phi'(0) > 0` and $`\eta \in [0, 1]`, every real minimizer
$`u` of {forward_lean (ns := ConvexOn)}`condSurrogateRisk Φ η` is positive when $`\eta > 1/2` and
negative when $`\eta < 1/2`; at the tie $`\eta = 1/2` no sign is asserted, and $`0` is a minimizer.
The proof: the conditional risk is convex in $`u` with derivative $`(1 - 2\eta) \Phi'(0)` at $`0`,
and a convex function with a minimizer $`u \le 0` has a nonnegative derivative at $`0`. Neither
monotonicity nor nonnegativity of $`\Phi` is needed. The restriction $`\eta \in [0, 1]` is needed:
for $`\eta > 1` the conditional risk need not be convex, and its minimizers can have the wrong sign.

The proof is adapted from the source's lemma that minimizers of a convex surrogate risk have the
sign of $`\eta - 1/2` in the file CKSD/Learning/Generalization/Classification.lean of the lean-CKSD
repository.

## Main definitions

* {forward_lean}`TauCeti.condSurrogateRisk Φ η u`: the conditional surrogate risk
  $`\eta \Phi(-u) + (1 - \eta) \Phi(u)`.

## Main results

* {forward}`ConvexOn.condSurrogateRisk`: for $`\eta \in [0, 1]` the conditional surrogate risk of a
  convex loss is convex.
* {forward}`TauCeti.hasDerivAt_condSurrogateRisk`: its derivative.
* {forward}`TauCeti.isMinOn_condSurrogateRisk_half`: for a convex loss, $`0` minimizes the
  conditional surrogate risk at $`\eta = 1/2`.
* {forward}`TauCeti.pos_of_isMinOn_condSurrogateRisk`,
  {forward}`TauCeti.neg_of_isMinOn_condSurrogateRisk`: for a convex $`\Phi` with $`\Phi'(0) > 0` and
  $`\eta \in [0, 1]`, $`\eta \ne 1/2`, the minimizers have the sign of $`\eta - 1/2`.
* {forward}`TauCeti.sign_of_isMinOn_condSurrogateRisk`: the attained-minimizer sign guarantee for
  convex surrogates: for a convex $`\Phi` with $`\Phi'(0) > 0` and $`\eta \in [0, 1]`,
  $`\eta \ne 1/2`, every minimizer has the sign of $`\eta - 1/2`, and at the tie $`\eta = 1/2` the
  score $`0` is a minimizer.

## References

* M. Mohri, A. Rostamizadeh, A. Talwalkar, _Foundations of Machine Learning_, 2nd ed., MIT Press,
  2018, Lemma 4.5, p. 74.
* P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, _Convexity, classification, and risk bounds_,
  J. Amer. Statist. Assoc. 101 (2006), 138–156, Theorem 6.
-/

public section

open Set

namespace TauCeti

/-- The *conditional surrogate risk* $`\eta \Phi(-u) + (1 - \eta) \Phi(u)` of the real score
{lean}`u` under the margin loss {lean}`Φ`, when the label is $`+1` with probability {lean}`η` and
$`-1` otherwise. -/
noncomputable def condSurrogateRisk (Φ : ℝ → ℝ) (η u : ℝ) : ℝ := η * Φ (-u) + (1 - η) * Φ u

variable {Φ : ℝ → ℝ} {η u : ℝ}

/-- The defining formula of the conditional surrogate risk. -/
theorem condSurrogateRisk_def (Φ : ℝ → ℝ) (η u : ℝ) :
    condSurrogateRisk Φ η u = η * Φ (-u) + (1 - η) * Φ u := (rfl)

/-- At the score $`0` the conditional surrogate risk is {lean}`Φ 0`, whatever {lean}`η`. -/
@[simp]
theorem condSurrogateRisk_apply_zero (Φ : ℝ → ℝ) (η : ℝ) : condSurrogateRisk Φ η 0 = Φ 0 := by
  rw [condSurrogateRisk_def, neg_zero]
  ring

/-- When the label is $`-1` almost surely, the conditional surrogate risk is {lean}`Φ u`. -/
@[simp]
theorem condSurrogateRisk_zero (Φ : ℝ → ℝ) (u : ℝ) : condSurrogateRisk Φ 0 u = Φ u := by
  simp [condSurrogateRisk_def]

/-- When the label is $`+1` almost surely, the conditional surrogate risk is {lean}`Φ (-u)`. -/
@[simp]
theorem condSurrogateRisk_one (Φ : ℝ → ℝ) (u : ℝ) : condSurrogateRisk Φ 1 u = Φ (-u) := by
  simp [condSurrogateRisk_def]

/-- Negating the score is the same as exchanging the labels: the conditional surrogate risk of
$`-u` under {lean}`η` is that of {lean}`u` under $`1 - \eta`. -/
@[simp]
theorem condSurrogateRisk_neg (Φ : ℝ → ℝ) (η u : ℝ) :
    condSurrogateRisk Φ η (-u) = condSurrogateRisk Φ (1 - η) u := by
  simp only [condSurrogateRisk_def, neg_neg, sub_sub_cancel]
  ring

/-- The derivative of the conditional surrogate risk at {lean}`u`, from the derivatives of the loss
at $`-u` and at {lean}`u`. -/
theorem hasDerivAt_condSurrogateRisk {d₁ d₂ : ℝ} (h₁ : HasDerivAt Φ d₁ (-u))
    (h₂ : HasDerivAt Φ d₂ u) :
    HasDerivAt (condSurrogateRisk Φ η) ((1 - η) * d₂ - η * d₁) u := by
  rw [show condSurrogateRisk Φ η = fun v ↦ η * Φ (-v) + (1 - η) * Φ v from
    funext (condSurrogateRisk_def Φ η)]
  exact (((HasDerivAt.comp u h₁ (hasDerivAt_neg u)).const_mul η).add
    (h₂.const_mul (1 - η))).congr_deriv (by ring)

/-- The derivative of the conditional surrogate risk at the score $`0` is $`(1 - 2\eta) \Phi'(0)`.
-/
theorem hasDerivAt_condSurrogateRisk_zero {d : ℝ} (h : HasDerivAt Φ d 0) :
    HasDerivAt (condSurrogateRisk Φ η) ((1 - 2 * η) * d) 0 :=
  (hasDerivAt_condSurrogateRisk (by rwa [neg_zero]) h).congr_deriv (by ring)

end TauCeti

open TauCeti in
/-- For $`\eta \in [0, 1]`, the conditional surrogate risk of a convex loss is convex in the score.
-/
theorem ConvexOn.condSurrogateRisk {Φ : ℝ → ℝ} {η : ℝ} (hΦ : ConvexOn ℝ univ Φ) (hη₀ : 0 ≤ η)
    (hη₁ : η ≤ 1) : ConvexOn ℝ univ (condSurrogateRisk Φ η) := by
  have h := ((hΦ.comp_linearMap (-LinearMap.id)).smul hη₀).add (hΦ.smul (sub_nonneg.2 hη₁))
  rw [preimage_univ] at h
  convert h using 1
  ext u
  simp [condSurrogateRisk_def]

namespace TauCeti

variable {Φ : ℝ → ℝ} {η u : ℝ}

/-- For a convex loss, the score $`0` minimizes the conditional surrogate risk when both labels
are equally likely. -/
theorem isMinOn_condSurrogateRisk_half (hΦ : ConvexOn ℝ univ Φ) :
    IsMinOn (condSurrogateRisk Φ (1 / 2)) univ 0 := by
  refine isMinOn_iff.2 fun v _ ↦ ?_
  -- Jensen's inequality for the two points `-v` and `v` with weights `1/2`.
  have h := hΦ.map_sum_le (t := Finset.univ) (w := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (p := ![-v, v])
    (fun _ _ ↦ by norm_num) (by norm_num) fun _ _ ↦ mem_univ _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h
  rw [condSurrogateRisk_apply_zero, condSurrogateRisk_def]
  convert h using 2 <;> ring

/-- *Attained-minimizer sign guarantee, positive case.* For a convex loss {lean}`Φ` with
$`\Phi'(0) > 0` and $`1/2 < \eta \le 1`, every minimizer of the conditional surrogate risk is
positive. -/
theorem pos_of_isMinOn_condSurrogateRisk (hΦ : ConvexOn ℝ univ Φ) (hd : 0 < deriv Φ 0)
    (hη₁ : η ≤ 1) (hη : 1 / 2 < η) (hu : IsMinOn (condSurrogateRisk Φ η) univ u) : 0 < u := by
  have hD := hasDerivAt_condSurrogateRisk_zero (η := η)
    (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
  by_contra! hu₀
  -- A convex function with a minimizer `u ≤ 0` has a nonnegative derivative at `0`.
  have hD₀ : 0 ≤ (1 - 2 * η) * deriv Φ 0 := by
    rcases hu₀.lt_or_eq with hlt | rfl
    · refine le_trans ?_ ((hΦ.condSurrogateRisk (by linarith) hη₁).slope_le_of_hasDerivAt
        (mem_univ u) (mem_univ 0) hlt hD)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (isMinOn_iff.1 hu 0 (mem_univ 0))) (by linarith)
    · exact ((hu.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hD).ge
  nlinarith

/-- *Attained-minimizer sign guarantee, negative case.* For a convex loss {lean}`Φ` with
$`\Phi'(0) > 0` and $`0 \le \eta < 1/2`, every minimizer of the conditional surrogate risk is
negative. -/
theorem neg_of_isMinOn_condSurrogateRisk (hΦ : ConvexOn ℝ univ Φ) (hd : 0 < deriv Φ 0)
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hu : IsMinOn (condSurrogateRisk Φ η) univ u) : u < 0 := by
  have hu' : IsMinOn (condSurrogateRisk Φ (1 - η)) univ (-u) := by
    refine isMinOn_iff.2 fun v _ ↦ ?_
    rw [condSurrogateRisk_neg, sub_sub_cancel, ← condSurrogateRisk_neg]
    exact isMinOn_iff.1 hu _ (mem_univ _)
  exact neg_pos.1 (pos_of_isMinOn_condSurrogateRisk hΦ hd (by linarith) (by linarith) hu')

/-- *Attained-minimizer sign guarantee for convex surrogates.* For a convex loss {lean}`Φ` with
$`\Phi'(0) > 0` and $`\eta \in [0, 1]` with $`\eta \ne 1/2`, every real minimizer of the conditional
surrogate risk has the sign of $`\eta - 1/2` (positive for $`\eta > 1/2`, negative for
$`\eta < 1/2`). At the tie $`\eta = 1/2` no sign is asserted, and the score $`0` is a minimizer. The
statement does not claim that a minimizer exists. -/
theorem sign_of_isMinOn_condSurrogateRisk (Φ : ℝ → ℝ) (hconv : ConvexOn ℝ univ Φ)
    (hd0 : 0 < deriv Φ 0) (η : ℝ) (hη : η ∈ Icc (0 : ℝ) 1) :
    (∀ u, IsMinOn (condSurrogateRisk Φ η) univ u → (1 / 2 < η → 0 < u) ∧ (η < 1 / 2 → u < 0)) ∧
      (η = 1 / 2 → IsMinOn (condSurrogateRisk Φ η) univ 0) :=
  ⟨fun _ hu ↦ ⟨fun h ↦ pos_of_isMinOn_condSurrogateRisk hconv hd0 hη.2 h hu,
    fun h ↦ neg_of_isMinOn_condSurrogateRisk hconv hd0 hη.1 h hu⟩,
    by rintro rfl; exact isMinOn_condSurrogateRisk_half hconv⟩

end TauCeti
