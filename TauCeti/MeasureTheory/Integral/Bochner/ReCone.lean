/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Measures of level sets of functions in a cone around the positive reals

Let $`\mathbb{k}` be an {name}`RCLike` field ($`\mathbb{R}` or $`\mathbb{C}`), let
$`f : \alpha \to \mathbb{k}` and $`G : \alpha \to \mathbb{R}` be integrable, and suppose that $`f`
lies in the cone $`\|f s\| \le k \operatorname{Re} (f s) + c G s` for a constant $`k \ge 0`, up to
the error $`c G`. Integrating gives $`\int \|f\| \le k \|\int f\| + c \int G`, and Markov's
inequality bounds the measure of a set $`A` on which $`a \le \|f\|` by $`a \nu(A) \le \int \|f\|`.
So the modulus of the integral of $`f` controls, up to the error, the measure of any set on which
$`f` is bounded away from $`0`.

## Main results

* {forward}`MeasureTheory.mul_measureReal_le_mul_norm_integral_add`: if $`0 \le k`,
  $`\|f\| \le k \operatorname{Re} f + c G` and $`a \le \|f\|` on $`A`, then
  $`a \nu(A) \le k \|\int f\| + c \int G`.

## Provenance

Adapted from the source's lemma on the measure of a set where the modulus is at least $`1 / 4` in
[src/New/Appendix/DiscreteSeries/Periods.lean][Periods] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0; descended from
https://github.com/lsernau/grh-lean), which takes $`k = 2`, $`a = 1 / 4` and a specific error term.

[Periods]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Appendix/DiscreteSeries/Periods.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace MeasureTheory

/-- Let $`f : \alpha \to \mathbb{k}` (for an {name}`RCLike` field {lean}`𝕜`) and
$`G : \alpha \to \mathbb{R}` be integrable with $`\|f s\| \le k \operatorname{Re} (f s) + c G s`
everywhere for some $`k \ge 0`, and let $`a \le \|f s\|` for $`s \in A`. Then
$`a \nu(A) \le k \|\int f\| + c \int G`. -/
theorem mul_measureReal_le_mul_norm_integral_add {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {ν : Measure α} {f : α → 𝕜} {G : α → ℝ} {a c k : ℝ} {A : Set α} (hf : Integrable f ν)
    (hG : Integrable G ν) (hk : 0 ≤ k) (h_le : ∀ s, ‖f s‖ ≤ k * RCLike.re (f s) + c * G s)
    (hA : ∀ s ∈ A, a ≤ ‖f s‖) :
    a * ν.real A ≤ k * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by
  have h_norm : ∫ s, ‖f s‖ ∂ν ≤ k * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν :=
    calc ∫ s, ‖f s‖ ∂ν ≤ ∫ s, k * RCLike.re (f s) + c * G s ∂ν :=
          integral_mono hf.norm ((hf.re.const_mul k).add (hG.const_mul c)) h_le
      _ = k * RCLike.re (∫ s, f s ∂ν) + c * ∫ s, G s ∂ν := by
          rw [integral_add (hf.re.const_mul k) (hG.const_mul c), integral_const_mul,
            integral_const_mul, integral_re hf]
      _ ≤ k * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by
          gcongr
          exact RCLike.re_le_norm _
  refine le_trans ?_ h_norm
  rcases le_or_gt a 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha measureReal_nonneg).trans
      (integral_nonneg fun s ↦ norm_nonneg _)
  calc a * ν.real A ≤ a * ν.real {s | a ≤ ‖f s‖} := by
        gcongr
        exacts [(hf.measure_norm_ge_lt_top ha).ne, hA]
    _ ≤ ∫ s, ‖f s‖ ∂ν :=
        mul_meas_ge_le_integral_of_nonneg (.of_forall fun s ↦ norm_nonneg _) hf.norm a

end MeasureTheory
