/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points of a congruence by a topologically nilpotent element

Let $`R` be a Hausdorff topological monoid with zero and a continuous star operation, and let
$`g : R` be topologically nilpotent. If $`\operatorname{star}(g) \cdot s \cdot g = s`, then
$`s = 0`: the equation iterates to $`\operatorname{star}(g^k) \cdot s \cdot g^k = s` for every $`k`,
and the left side tends to zero. For a square matrix $`g`, $`\operatorname{star}(g)` is the
conjugate transpose, so this is the uniqueness part of Stein's discrete Lyapunov equation
$`G^{H} S G = S`.

## Main results

* {forward}`IsTopologicallyNilpotent.eq_zero_of_star_mul_mul_eq`: if $`g^k \to 0` and
  $`\operatorname{star}(g) \cdot s \cdot g = s`, then $`s = 0`.

## References

* P. Stein, _Some general theorems on iterants_, J. Research Nat. Bur. Standards 48 (1952),
  82–83.
-/

public section

open Filter Topology

variable {R : Type*} [MonoidWithZero R] [StarMul R] [TopologicalSpace R] [ContinuousMul R]
  [ContinuousStar R] [T2Space R]

/-- If {lean}`g` is topologically nilpotent, then the only fixed point {lean}`s` of the congruence
{lean}`fun s : R => star g * s * g` is zero. -/
theorem IsTopologicallyNilpotent.eq_zero_of_star_mul_mul_eq {g s : R}
    (hg : IsTopologicallyNilpotent g) (hs : star g * s * g = s) : s = 0 := by
  -- `s = star (g ^ k) * s * g ^ k` for each `k`, and the right side tends to zero.
  unfold IsTopologicallyNilpotent at hg
  have hpow (k : ℕ) : star (g ^ k) * s * g ^ k = s := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc star (g ^ (k + 1)) * s * g ^ (k + 1) = star (g ^ k) * (star g * s * g) * g ^ k := by
            simp only [pow_succ', star_mul, mul_assoc]
        _ = s := by rw [hs, ih]
  have hlim := ((hg.star).mul_const s).mul hg
  rw [mul_zero] at hlim
  exact (tendsto_nhds_unique (hlim.congr hpow) tendsto_const_nhds).symm
