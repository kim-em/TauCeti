/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Valuation.PValuation.Kochen
import TauCeti.NumberTheory.Padics.FermatLittle
import TauCeti.NumberTheory.Padics.PadicNumbers
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kochen operator on $`\mathbb{Q}_p`

The p-adic Kochen operator of type $`(1, 1)`,
$`\gamma(x) = p^{-1} \cdot ((x^p - x) - (x^p - x)^{-1})^{-1}`, has no pole on $`\mathbb{Q}_p` and
maps $`\mathbb{Q}_p` into $`\mathbb{Z}_p`. This is the integrality criterion
{name}`Valuation.forall_kochenOperator_le_one_iff` for the $`p`-adic valuation: every $`t` with
$`\|t\| < 1` has $`\|t\| \le \|p\|`, and every $`p`-adic integer $`x` satisfies $`x^p \equiv x`
modulo $`p`, by Fermat's little theorem {name}`Padic.norm_pow_sub_self_le`.

## Main results

* {forward}`Padic.pow_sub_self_sq_ne_one`: $`(x^p - x)^2 \ne 1` for every $`x : \mathbb{Q}_p`.
* {forward}`Padic.norm_kochenOperator_le_one`: $`\|\gamma(x)\| \le 1` for every $`x : \mathbb{Q}_p`.

## References

* A. Prestel and P. Roquette, _Formally p-adic Fields_, Lecture Notes in Mathematics 1050,
  Springer, 1984, §6 (Lemma 6.1 and Theorem 6.15).
-/

public section

namespace Padic

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Kochen operator of type $`(1, 1)` has no pole on $`\mathbb{Q}_p` and is integral. -/
private theorem pow_sub_self_sq_ne_one_and_mulValuation_kochenOperator_le_one (x : ℚ_[p]) :
    (x ^ p - x) ^ 2 ≠ 1 ∧ mulValuation (kochenOperator (p : ℚ_[p]) 1 p x) ≤ 1 := by
  have hlt_one : ∀ y : ℚ_[p], mulValuation y < 1 ↔ ‖y‖ < 1 := fun y ↦ by
    simpa using (norm_lt_norm_iff_mulValuation_lt (y := (1 : ℚ_[p]))).symm
  refine ((mulValuation.forall_kochenOperator_le_one_iff hp.out.one_lt.ne'
    (Nat.cast_ne_zero.2 hp.out.ne_zero) ?_).2 ⟨fun t ht ↦ ?_, fun y hy ↦ ?_⟩) x
  · exact (hlt_one _).2 norm_p_lt_one
  · -- A `p`-adic number of norm less than `1` has norm at most `‖p‖ = p⁻¹`.
    rw [pow_one, ← norm_le_norm_iff_mulValuation_le, norm_p, ← zpow_neg_one,
      norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using (hlt_one t).1 ht
  · -- Fermat's little theorem: a `p`-adic integer `y` has `‖y ^ p - y‖ ≤ p⁻¹ < 1`.
    rw [mulValuation_le_one_iff] at hy
    rw [hlt_one]
    exact (norm_pow_sub_self_le hy).trans_lt (by simpa only [norm_p] using norm_p_lt_one (p := p))

/-- The p-adic Kochen operator of type $`(1, 1)` has no pole on $`\mathbb{Q}_p`:
$`(x^p - x)^2 \ne 1` for every {lean}`x`. -/
theorem pow_sub_self_sq_ne_one (x : ℚ_[p]) : (x ^ p - x) ^ 2 ≠ 1 :=
  (pow_sub_self_sq_ne_one_and_mulValuation_kochenOperator_le_one x).1

/-- The p-adic Kochen operator of type $`(1, 1)` maps $`\mathbb{Q}_p` into $`\mathbb{Z}_p`:
$`\|p^{-1} \cdot ((x^p - x) - (x^p - x)^{-1})^{-1}\| \le 1` for every {lean}`x`. -/
theorem norm_kochenOperator_le_one (x : ℚ_[p]) : ‖kochenOperator (p : ℚ_[p]) 1 p x‖ ≤ 1 := by
  rw [← mulValuation_le_one_iff]
  exact (pow_sub_self_sq_ne_one_and_mulValuation_kochenOperator_le_one x).2

end Padic
