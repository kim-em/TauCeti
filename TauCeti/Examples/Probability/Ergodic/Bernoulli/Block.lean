/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.Bernoulli.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for block Bernoulli measures

The event $`\{\varepsilon(0) = \varepsilon(1) = 1\}` has mass $`s^2` under
$`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}` and $`(s + s^2)/2` under the phase-randomised block
measure $`\beta_s` ({name}`TauCeti.infinitePi_bernoulli_real_apply_zero_one`,
{name}`TauCeti.phaseBlockBernoulli_real_apply_zero_one`): at $`s = 1/2` these are $`1/4` and $`3/8`
({forward (full := TauCeti.Examples.BlockBernoulli.infinitePi_bernoulli_real_apply_zero_one_half)}`infinitePi_bernoulli_real_apply_zero_one_half`,
{forward (full := TauCeti.Examples.BlockBernoulli.phaseBlockBernoulli_real_apply_zero_one_half)}`phaseBlockBernoulli_real_apply_zero_one_half`),
and they agree only at $`s \in \{0, 1\}`
({forward (full := TauCeti.Examples.BlockBernoulli.sq_eq_add_sq_div_two_iff)}`sq_eq_add_sq_div_two_iff`),
so for $`0 < s < 1` the two ergodic shift-invariant measures of density $`s` are distinct
({name}`TauCeti.phaseBlockBernoulli_ne_infinitePi_bernoulli`). This is the edge-slope example of S.
Sheffield, _Random surfaces_ (2005), Theorem 9.5.1, and R. Kenyon, _Lectures on dimers_ (2009),
Exercise 13; see the references of {module}`TauCeti.Probability.Ergodic.Bernoulli.Block`.
-/

public section

open MeasureTheory Set ProbabilityTheory unitInterval

namespace TauCeti.Examples.BlockBernoulli

theorem infinitePi_bernoulli_real_apply_zero_one_half :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, ⟨1 / 2, by norm_num, by norm_num⟩)).real
      {ε | ε 0 = true ∧ ε 1 = true} = 1 / 4 := by
  rw [infinitePi_bernoulli_real_apply_zero_one]
  norm_num

theorem phaseBlockBernoulli_real_apply_zero_one_half :
    (phaseBlockBernoulli ⟨1 / 2, by norm_num, by norm_num⟩).real
      {ε | ε 0 = true ∧ ε 1 = true} = 3 / 8 := by
  rw [phaseBlockBernoulli_real_apply_zero_one]
  norm_num

/-- The two masses $`s^2` and $`(s + s^2)/2` agree only at $`s \in \{0, 1\}`. -/
theorem sq_eq_add_sq_div_two_iff (s : ℝ) : s ^ 2 = (s + s ^ 2) / 2 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have : s * (s - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

end TauCeti.Examples.BlockBernoulli
