/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
import scripts.DocRoles

set_option doc.verso true

/-!
# Persistence beyond the error scale

The bottleneck distance between two persistence diagrams with finitely many points is the cost of
some matching ({name}`TauCeti.exists_cost_eq_bottleneckDist`). A matching of cost at most $`\eta`
matches every point whose distance to the diagonal exceeds $`\eta`, since an unmatched point is
within the cost of the diagonal. For a bar with endpoints $`b < d` this distance is $`(d - b) / 2`,
so these are the bars of length greater than $`2 \eta`, together with the bars with an infinite
endpoint if $`\eta` is finite. When a diagram is known only up to a bottleneck error $`\eta`, its
bars longer than $`2 \eta` therefore correspond to bars of the true diagram, with both endpoints
within $`\eta`.

## Main results

* {forward}`TauCeti.exists_matching_of_bottleneckDist_le`: finite diagrams at bottleneck distance at
  most $`\eta` have a matching of cost at most $`\eta`, which matches every point farther than
  $`\eta` from the diagonal to a point at distance at most $`\eta`.

## References

* H. Edelsbrunner and J. Harer, _Computational Topology: An Introduction_, AMS 2010, §VIII.2,
  p. 216 (matchings and the bottleneck distance).
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

variable {D E : Diagram}

/-- *Persistence beyond the error scale.* If two diagrams with finitely many points are at
bottleneck distance at most {lean}`η`, then some matching has cost at most {lean}`η`. It matches
every point whose distance to the diagonal exceeds {lean}`η`, that is every bar of length greater
than $`2 \eta`, to a point of the other diagram at distance at most {lean}`η`. -/
theorem exists_matching_of_bottleneckDist_le [Finite D.Pt] [Finite E.Pt] {η : ℝ≥0∞}
    (h : bottleneckDist D E ≤ η) :
    ∃ M : Matching D E, M.cost ≤ η ∧
      (∀ y : E.Pt, η < diagDist y.point → ∃ x, M x = some y ∧ pointDist x.point y.point ≤ η) ∧
      ∀ x : D.Pt, η < diagDist x.point → ∃ y, M x = some y ∧ pointDist x.point y.point ≤ η := by
  obtain ⟨M, hM⟩ := exists_cost_eq_bottleneckDist D E
  have hη : M.cost ≤ η := hM.trans_le h
  refine ⟨M, hη, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Matching.exists_eq_some_of_cost_lt_diagDist_right (hη.trans_lt hy)
    exact ⟨x, hx, (Matching.pointDist_le_cost hx).trans hη⟩
  · obtain ⟨y, hy⟩ := Matching.exists_eq_some_of_cost_lt_diagDist_left (hη.trans_lt hx)
    exact ⟨y, hy, (Matching.pointDist_le_cost hy).trans hη⟩

end TauCeti
