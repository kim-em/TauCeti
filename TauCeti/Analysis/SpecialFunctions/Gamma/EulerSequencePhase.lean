/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Basic.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The phase of Euler's sequence on the line $`\operatorname{re} s = 1`

Euler's sequence {name}`Complex.GammaSeq` $`(s, n) = n^s n! / (s (s + 1) \cdots (s + n))` converges
to $`\Gamma(s)` ({name}`Complex.GammaSeq_tendsto_Gamma`). At $`s = 1 + i\eta` each factor
$`j + 1 + i\eta` of the denominator lies in the right half-plane, with phase
$`\operatorname{arctan}(\eta/(j + 1))`, and $`n^{1 + i\eta}` has phase $`\eta \log n`. This gives
the polar form of $`\operatorname{GammaSeq}(1 + i\eta, n)`.

## Main results

* {forward}`Real.GammaSeq_one_add_mul_I_eq_norm_mul_exp`: the polar form of Euler's sequence at
  $`1 + i\eta`, with phase $`\eta \log n - \sum_{j \le n} \operatorname{arctan}(\eta/(j + 1))`.

The proof is adapted from the file DLMF/Coulomb/RhoEtaEquation.lean (the source's polar-form lemma
for GammaSeq) in the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`).
-/

public section

open scoped Nat

noncomputable section

namespace TauCeti

open Complex

/-- The polar form of Euler's sequence at $`1 + i\eta`: $`\operatorname{GammaSeq}(1 + i\eta, n)` has
the phase $`\eta \log n - \sum_{j \le n} \operatorname{arctan}(\eta/(j + 1))` (at $`n = 0` the
sequence vanishes). -/
theorem _root_.Real.GammaSeq_one_add_mul_I_eq_norm_mul_exp (η : ℝ) (n : ℕ) :
    GammaSeq (1 + η * I) n = ‖GammaSeq (1 + η * I) n‖ * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [GammaSeq, zero_cpow (ne_zero_of_re_pos (by simp : (0 : ℝ) < (1 + η * I : ℂ).re))]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : (n : ℂ) ^ (1 + η * I) = n * exp ((η * Real.log n : ℝ) * I) := by
    rw [cpow_add _ _ hn0, cpow_one]
    rw [cpow_def_of_ne_zero hn0, ← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hP : (∏ j ∈ Finset.range (n + 1), (‖(j : ℂ) + 1 + η * I‖ : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ =>
      ofReal_ne_zero.2 <| norm_ne_zero_iff.2 <|
        ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos j η)
  set r : ℝ := n * n ! / ∏ j ∈ Finset.range (n + 1), ‖(j : ℂ) + 1 + η * I‖ with hr
  have hG : GammaSeq (1 + η * I) n = r * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I) := by
    have hfac (j : ℕ) : (1 + η * I + j : ℂ) =
        (‖(j : ℂ) + 1 + η * I‖ : ℂ) *
          exp ((Real.arctan (η / ((j : ℝ) + 1)) : ℂ) * I) := by
      -- Euler's product orders each factor as `1 + iη + j`; align it with `j + 1 + iη`.
      rw [show (1 + η * I + j : ℂ) = j + 1 + η * I by ring]
      exact (norm_mul_exp_arctan_natCast_add_one_add_mul_I j η).symm
    rw [GammaSeq, hpow, Finset.prod_congr rfl fun j _ => hfac j]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    simp only [ofReal_sub, sub_mul, ofReal_sum, Finset.sum_mul, exp_sub]
    rw [hr]
    push_cast
    field_simp
  rw [hG, norm_mul, norm_exp_ofReal_mul_I]
  simp [Real.norm_of_nonneg (by positivity : 0 ≤ r)]

end TauCeti
