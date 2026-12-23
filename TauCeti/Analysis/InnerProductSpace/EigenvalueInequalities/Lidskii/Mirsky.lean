/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lidskii–Mirsky inequalities in unitarily invariant seminorms

For symmetric operators $`T` and $`S` on an $`n`-dimensional inner product space, with eigenvalues
$`\lambda^{\downarrow}(T)` and $`\lambda^{\downarrow}(S)` in decreasing order and
$`\lambda^{\uparrow}(S)` in increasing order, and for every unitarily invariant seminorm $`N` with
symmetric gauge $`g`, the {name}`TauCeti.UnitarilyInvariantSeminorm.gauge` of $`N`,
$`g(\lambda^{\downarrow}(T) - \lambda^{\downarrow}(S)) \le N(T - S) \le g(\lambda^{\downarrow}(T) - \lambda^{\uparrow}(S))`.

Both bounds come from majorization. A symmetric operator $`A` is the diagonal sum
$`\sum_i \lambda_i(A)\, e_i \otimes e_i` over an orthonormal eigenbasis, so $`N(A) = g(\lambda(A))`;
and a symmetric gauge, being convex and invariant under permutations, is bounded on the convex hull
of the permutations of a tuple by its value at the tuple. For the lower bound, Lidskii's theorem
places $`\lambda^{\downarrow}(T) - \lambda^{\downarrow}(S)` in the convex hull of the permutations
of $`\lambda(T - S)`. For the upper bound, Ky Fan's inequality
$`\sum_{i<k} \lambda_i(T + S') \le \sum_{i<k} \lambda_i(T) + \sum_{i<k} \lambda_i(S')` for
$`S' = -S`, whose decreasing eigenvalues are $`-\lambda^{\uparrow}(S)`, places $`\lambda(T - S)` in
the convex hull of the permutations of $`\lambda^{\downarrow}(T) - \lambda^{\uparrow}(S)`.

## Main result

* {forward}`LinearMap.IsSymmetric.gauge_eigenvalues_sub_le`: the two-sided Lidskii–Mirsky bound.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer, 1997, Theorem III.4.4
  and Theorem IV.3.4.
* L. Mirsky, _Symmetric gauge functions and unitarily invariant norms_, Quart. J. Math. Oxford
  Ser. (2) *11* (1960), 50–59.
-/

public section

open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ}

namespace LinearMap.IsSymmetric

variable {T S : E →ₗ[𝕜] E}

/-- *The Lidskii–Mirsky inequalities in unitarily invariant seminorms.* For symmetric {lean}`T` and
{lean}`S` and every unitarily invariant seminorm {lean}`N` with symmetric gauge
$`g = \operatorname{gauge}(N)`,
$`g(\lambda^{\downarrow}(T) - \lambda^{\downarrow}(S)) \le N(T - S) \le g(\lambda^{\downarrow}(T) - \lambda^{\uparrow}(S))`,
the gauge being indexed by $`\min(\dim E, \dim E) = n`. -/
theorem gauge_eigenvalues_sub_le (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 E E) :
    let e : Fin (min (finrank 𝕜 E) (finrank 𝕜 E)) ≃ Fin n := finCongr (by simp [hn])
    N.gauge (fun i ↦ hT.eigenvalues hn (e i) - hS.eigenvalues hn (e i)) ≤ N (T - S) ∧
      N (T - S) ≤ N.gauge (fun i ↦ hT.eigenvalues hn (e i) - hS.eigenvalues hn (e i).rev) := by
  intro e
  -- The gauge reindexed to `Fin n`.
  have hg := N.isSymmetricGauge_gauge.comp_funLeft e
  have hge (x : Fin n → ℝ) : N.gauge (fun i ↦ x (e i)) =
      (N.gauge.comp (LinearMap.funLeft ℝ ℝ e)) x := rfl
  rw [N.map_eq_gauge_eigenvalues (hT.sub hS) hn e, hge]
  exact ⟨(hge fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i).trans_le
      (hg.apply_le_of_mem_convexHull (hT.eigenvalues_sub_mem_convexHull hS hn)),
    (hg.apply_le_of_mem_convexHull (hT.eigenvalues_sub_mem_convexHull_sub_rev hS hn)).trans_eq
      (hge fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i.rev).symm⟩

end LinearMap.IsSymmetric
