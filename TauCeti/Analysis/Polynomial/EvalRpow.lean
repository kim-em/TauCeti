/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Real polynomials evaluated at real powers

For a nonnegative real $`x`, a real polynomial $`p` evaluated at $`x^{\varepsilon}` and multiplied
by $`x^a` expands into real powers of $`x`, one per coefficient:
$`x^a \, p(x^{\varepsilon}) = \sum_i p_i x^{a + i \varepsilon}` for $`0 \le a` and
$`0 \le \varepsilon`. Applied termwise to a nonnegative family $`f`, the series
$`\sum_j f(j)^a \, p(f(j)^{\varepsilon})` therefore converges, and splits into the series
$`\sum_j f(j)^{a + i \varepsilon}`, as soon as each of these finitely many series converges. This is
how a polynomial test function $`p (\mu^{\varepsilon})` is evaluated against a zeta function
$`\sum_j \mu_j^{s}` in Karamata's proof of the Hardy–Littlewood Tauberian theorem.

## Main results

* {forward}`Polynomial.rpow_mul_eval_rpow_eq_sum`:
  $`x^a \, p(x^{\varepsilon}) = \sum_i p_i x^{a + i \varepsilon}`.
* {forward}`Polynomial.summable_rpow_mul_eval_rpow`: $`\sum_j f(j)^a \, p(f(j)^{\varepsilon})`
  converges when each $`\sum_j f(j)^{a + i \varepsilon}` with $`i \le \operatorname{natDegree}(p)`
  does.
* {forward}`Polynomial.tsum_rpow_mul_eval_rpow_eq_sum`: the series
  $`\sum_j f(j)^a \, p(f(j)^{\varepsilon})` in terms of the series
  $`\sum_j f(j)^{a + i \varepsilon}`.
-/

public section

open Finset Real

namespace Polynomial

/-- A real polynomial evaluated at $`x^{\varepsilon}` and multiplied by $`x^a` is a sum of real
powers of {lean}`x`, one for each coefficient. -/
theorem rpow_mul_eval_rpow_eq_sum {x a ε : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (p : ℝ[X]) :
    x ^ a * p.eval (x ^ ε) = ∑ i ∈ range (p.natDegree + 1), p.coeff i * x ^ (a + i * ε) := by
  rw [eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← rpow_mul_natCast hx, mul_left_comm, ← rpow_add_of_nonneg hx ha (by positivity),
    mul_comm ε]

/-- The series $`\sum_j f(j)^a \, p(f(j)^{\varepsilon})` over a nonnegative family converges when
each series $`\sum_j f(j)^{a + i \varepsilon}` with $`i \le \operatorname{natDegree}(p)` does. -/
theorem summable_rpow_mul_eval_rpow {ι : Type*} {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (p : ℝ[X])
    (hsum : ∀ i ≤ p.natDegree, Summable fun j ↦ f j ^ (a + i * ε)) :
    Summable fun j ↦ f j ^ a * p.eval (f j ^ ε) :=
  (summable_sum fun i hi ↦ (hsum i (Nat.lt_succ_iff.1 (mem_range.1 hi))).mul_left
    (p.coeff i)).congr fun j ↦ (rpow_mul_eval_rpow_eq_sum (hf j) ha hε p).symm

/-- The series $`\sum_j f(j)^a \, p(f(j)^{\varepsilon})` over a nonnegative family, in terms of the
series $`\sum_j f(j)^{a + i \varepsilon}`, provided these converge for
$`i \le \operatorname{natDegree}(p)`. -/
theorem tsum_rpow_mul_eval_rpow_eq_sum {ι : Type*} {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (p : ℝ[X])
    (hsum : ∀ i ≤ p.natDegree, Summable fun j ↦ f j ^ (a + i * ε)) :
    ∑' j, f j ^ a * p.eval (f j ^ ε) =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * ∑' j, f j ^ (a + i * ε) := by
  have hsum' : ∀ i ∈ range (p.natDegree + 1), Summable fun j ↦ f j ^ (a + i * ε) :=
    fun i hi ↦ hsum i (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [tsum_congr fun j ↦ rpow_mul_eval_rpow_eq_sum (hf j) ha hε p,
    Summable.tsum_finsetSum fun i hi ↦ (hsum' i hi).mul_left _]
  exact sum_congr rfl fun i hi ↦ (hsum' i hi).tsum_mul_left _

end Polynomial
