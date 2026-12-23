/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.FilledIn
import TauCeti.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier
import scripts.DocRoles

set_option doc.verso true

/-!
# Filled compact exhaustions of open sets

Every open subset $`\Omega` of a proper real seminormed space has an exhaustion by compact sets
$`K(n) \subseteq \operatorname{interior}(K(n + 1))`, each of which is filled in $`\Omega` in the
sense of {name}`TauCeti.IsFilledIn`: no connected component of $`\Omega \setminus K(n)` is
relatively compact in $`\Omega` ({forward}`IsOpen.exists_isFilledIn_compact_exhaustion`). Such an
exhaustion is the device which turns Runge-type approximation on compact sets into global
constructions and solutions of equations on all of $`\Omega`: successive local solutions are
corrected by global approximants with summable errors on the stages $`K(n)`.

For any subset $`\Omega` of a seminormed group $`E`, $`\operatorname{filledExhaustion}(\Omega, n)`
is the explicit stage

$`K(n) = \operatorname{closedBall}(0, n + 1) \setminus \operatorname{thickening}((n + 1)^{-1}, \Omega^c)`,

consisting of the points of norm at most $`n + 1` at extended distance at least $`(n + 1)^{-1}` from
$`\Omega^c`. Each stage is closed and bounded, lies in $`\Omega`, and satisfies
$`K(n) \subseteq \operatorname{interior}(K(n + 1))`, with union
$`\bigcup_n K(n) = \operatorname{interior}(\Omega)` ($`= \Omega` when $`\Omega` is open).
Consequently every compact subset of an open set $`\Omega` lies in $`\operatorname{interior}(K(n))`
for some $`n` ({forward}`IsOpen.exists_subset_interior_filledExhaustion`).

In a proper space each stage is compact ({forward}`TauCeti.isCompact_filledExhaustion`). In a real
seminormed space, {forward}`IsOpen.isFilledIn_closedBall_sdiff_thickening` shows without properness
that removing any thickening of $`\Omega^c` from a closed ball of nonnegative radius produces a set
filled in an open set $`\Omega`: a point outside the stage either lies outside the ball, hence
outside the filled hull of the ball and so of the stage, or is joined to a point of $`\Omega^c` by a
short segment avoiding the stage. Combining both properties yields
{forward}`IsOpen.exists_isFilledIn_compact_exhaustion` on proper real seminormed spaces.

## Main declarations

* {forward}`TauCeti.filledExhaustion`: the explicit exhaustion stages
  $`\operatorname{closedBall}(0, n + 1) \setminus \operatorname{thickening}((n + 1)^{-1}, \Omega^c)`.
* {forward}`TauCeti.mem_filledExhaustion_iff`, {forward}`TauCeti.norm_le_of_mem_filledExhaustion`,
  {forward}`TauCeti.le_edist_of_mem_filledExhaustion`, and
  {forward}`TauCeti.le_dist_of_mem_filledExhaustion`: membership and norm/complement-distance bounds
  on each stage.
* {forward}`TauCeti.filledExhaustion_subset_interior_succ`,
  {forward}`TauCeti.filledExhaustion_subset_interior`, {forward}`TauCeti.filledExhaustion_monotone`,
  {forward}`TauCeti.filledExhaustion_mono`, {forward}`TauCeti.iUnion_filledExhaustion`,
  {forward}`IsOpen.iUnion_filledExhaustion`,
  {forward}`IsOpen.exists_subset_interior_filledExhaustion`, and
  {forward}`IsOpen.exists_subset_filledExhaustion`: monotonicity, interior nesting, union, and
  compact cofinality.
* {forward}`TauCeti.summable_of_forall_norm_le_filledExhaustion`: pointwise convergence of a series
  whose $`k`-th term is bounded on the $`k`-th stage by a summable sequence.
* {forward}`TauCeti.isCompact_filledExhaustion`: compactness of each stage in a proper space.
* {forward}`IsOpen.isFilledIn_closedBall_sdiff_thickening` and
  {forward}`IsOpen.isFilledIn_filledExhaustion`: filledness of
  $`\operatorname{closedBall}(a, r) \setminus \operatorname{thickening}(\delta, \Omega^c)` and of
  each exhaustion stage in an open $`\Omega`.
* {forward}`IsOpen.filledCompactExhaustion`: the stages of an open set $`\Omega` in a proper space,
  as a Mathlib {name}`CompactExhaustion` of the subtype $`\Omega`.
* {forward}`IsOpen.exists_isFilledIn_compact_exhaustion`: an open set in a proper real seminormed
  space has a compact exhaustion by sets filled in it.

## References

* W. Rudin, _Real and Complex Analysis_, 3rd ed., Theorem 13.3.
* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed., Theorem 1.3.9.
* A. Rainer, _Advanced Complex Analysis_, Theorem 12.1.
-/

public section

open Bornology Metric Set

namespace TauCeti

section Stages

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The {lean}`n`th canonical filled-exhaustion stage of {lean}`Ω`:
{lean}`closedBall 0 (n + 1) \ thickening (n + 1 : ℝ)⁻¹ Ωᶜ`, consisting of the points of norm at most
$`n + 1` at extended distance at least $`(n + 1)^{-1}` from $`\Omega^c`. -/
noncomputable def filledExhaustion (Ω : Set E) (n : ℕ) : Set E :=
  closedBall 0 (n + 1) \ thickening (n + 1 : ℝ)⁻¹ Ωᶜ

theorem filledExhaustion_def (Ω : Set E) (n : ℕ) :
    filledExhaustion Ω n = closedBall 0 (n + 1) \ thickening (n + 1 : ℝ)⁻¹ Ωᶜ :=
  (rfl)

/-- Membership in {lean}`filledExhaustion Ω n` in terms of norm and extended distance to
$`\Omega^c`. -/
@[grind =]
theorem mem_filledExhaustion_iff {Ω : Set E} {n : ℕ} {x : E} :
    x ∈ filledExhaustion Ω n ↔
      ‖x‖ ≤ n + 1 ∧ ENNReal.ofReal (n + 1 : ℝ)⁻¹ ≤ infEDist x Ωᶜ := by
  rw [filledExhaustion_def, mem_sdiff, mem_closedBall_zero_iff, mem_thickening_iff_infEDist_lt,
    not_lt]

/-- Every point of {lean}`filledExhaustion Ω n` has norm at most $`n + 1`. -/
theorem norm_le_of_mem_filledExhaustion {Ω : Set E} {n : ℕ} {x : E}
    (hx : x ∈ filledExhaustion Ω n) : ‖x‖ ≤ n + 1 :=
  (mem_filledExhaustion_iff.mp hx).1

/-- Every point of {lean}`filledExhaustion Ω n` is at extended distance at least
{lean}`ENNReal.ofReal (n + 1 : ℝ)⁻¹` from any point outside {lean}`Ω`. -/
theorem le_edist_of_mem_filledExhaustion {Ω : Set E} {n : ℕ} {x y : E}
    (hx : x ∈ filledExhaustion Ω n) (hy : y ∉ Ω) :
    ENNReal.ofReal (n + 1 : ℝ)⁻¹ ≤ edist x y :=
  (mem_filledExhaustion_iff.mp hx).2.trans (infEDist_le_edist_of_mem hy)

/-- Every point of {lean}`filledExhaustion Ω n` is at distance at least $`(n + 1 : \mathbb{R})^{-1}`
from any point outside {lean}`Ω`. -/
theorem le_dist_of_mem_filledExhaustion {Ω : Set E} {n : ℕ} {x y : E}
    (hx : x ∈ filledExhaustion Ω n) (hy : y ∉ Ω) :
    (n + 1 : ℝ)⁻¹ ≤ dist x y := by
  have h := le_edist_of_mem_filledExhaustion hx hy
  rw [edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h

/-- Every stage {lean}`filledExhaustion Ω n` lies in {lean}`Ω`. -/
theorem filledExhaustion_subset (Ω : Set E) (n : ℕ) : filledExhaustion Ω n ⊆ Ω := fun x hx ↦ by
  by_contra hxΩ
  have h := le_dist_of_mem_filledExhaustion hx hxΩ
  rw [dist_self] at h
  exact h.not_gt (by positivity)

@[simp]
theorem filledExhaustion_empty (n : ℕ) : filledExhaustion (∅ : Set E) n = ∅ :=
  subset_empty_iff.mp (filledExhaustion_subset ∅ n)

@[simp]
theorem filledExhaustion_univ (n : ℕ) :
    filledExhaustion (univ : Set E) n = closedBall 0 (n + 1) := by
  rw [filledExhaustion_def, compl_univ, thickening_empty, sdiff_empty]

/-- For $`1 \le n`, {lean}`filledExhaustion Ω (n - 1)` is
{lean}`closedBall 0 n \ thickening n⁻¹ Ωᶜ`. -/
theorem filledExhaustion_sub_one (Ω : Set E) {n : ℕ} (hn : 1 ≤ n) :
    filledExhaustion Ω (n - 1) = closedBall 0 n \ thickening (n : ℝ)⁻¹ Ωᶜ := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  rw [filledExhaustion_def, hcast]

/-- Every stage {lean}`filledExhaustion Ω n` lies in {lean}`closedBall 0 (n + 1)`. -/
theorem filledExhaustion_subset_closedBall (Ω : Set E) (n : ℕ) :
    filledExhaustion Ω n ⊆ closedBall 0 (n + 1) := fun _ hx ↦
  mem_closedBall_zero_iff.mpr (norm_le_of_mem_filledExhaustion hx)

/-- Every stage {lean}`filledExhaustion Ω n` is closed. -/
theorem isClosed_filledExhaustion (Ω : Set E) (n : ℕ) : IsClosed (filledExhaustion Ω n) := by
  rw [filledExhaustion_def]
  exact isClosed_closedBall.sdiff isOpen_thickening

/-- Every stage {lean}`filledExhaustion Ω n` is bounded. -/
theorem isBounded_filledExhaustion (Ω : Set E) (n : ℕ) : IsBounded (filledExhaustion Ω n) :=
  isBounded_closedBall.subset (filledExhaustion_subset_closedBall Ω n)

/-- Each stage {lean}`filledExhaustion Ω n` lies in the interior of the next stage
{lean}`filledExhaustion Ω (n + 1)`. -/
theorem filledExhaustion_subset_interior_succ (Ω : Set E) (n : ℕ) :
    filledExhaustion Ω n ⊆ interior (filledExhaustion Ω (n + 1)) := by
  -- `K n` lies in the open set `ball 0 (n + 2) \ cthickening (n + 2)⁻¹ Ωᶜ ⊆ K (n + 1)`.
  have hopen : IsOpen (ball (0 : E) (n + 1 + 1) \ cthickening (n + 1 + 1 : ℝ)⁻¹ Ωᶜ) :=
    isOpen_ball.sdiff isClosed_cthickening
  refine Subset.trans ?_ (hopen.subset_interior_iff.mpr ?_)
  · intro x hx
    rw [filledExhaustion_def] at hx
    refine ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans_lt (by linarith)),
      fun h ↦ hx.2 (cthickening_subset_thickening' (by positivity) ?_ _ h)⟩
    gcongr
    linarith
  · simp only [filledExhaustion_def, Nat.cast_add, Nat.cast_one]
    exact sdiff_subset_sdiff ball_subset_closedBall (thickening_subset_cthickening _ _)

/-- The stages $`\operatorname{filledExhaustion}(\Omega, n)` increase with $`n`. -/
theorem filledExhaustion_monotone (Ω : Set E) : Monotone (filledExhaustion Ω) :=
  monotone_nat_of_le_succ fun n ↦
    (filledExhaustion_subset_interior_succ Ω n).trans interior_subset

/-- Enlarging the stage index {lean}`n` enlarges {lean}`filledExhaustion Ω n`. -/
@[gcongr]
theorem filledExhaustion_mono {Ω : Set E} {m n : ℕ} (h : m ≤ n) :
    filledExhaustion Ω m ⊆ filledExhaustion Ω n :=
  filledExhaustion_monotone Ω h

/-- For $`m < n`, {lean}`filledExhaustion Ω m` lies in {lean}`interior (filledExhaustion Ω n)`. -/
theorem filledExhaustion_subset_interior {Ω : Set E} {m n : ℕ} (h : m < n) :
    filledExhaustion Ω m ⊆ interior (filledExhaustion Ω n) :=
  (filledExhaustion_subset_interior_succ Ω m).trans (interior_mono (filledExhaustion_mono h))

/-- Enlarging the ambient set $`\Omega` enlarges each stage
$`\operatorname{filledExhaustion}(\Omega, n)`. -/
@[gcongr]
theorem filledExhaustion_mono_left {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) (n : ℕ) :
    filledExhaustion Ω₁ n ⊆ filledExhaustion Ω₂ n := by
  rw [filledExhaustion_def, filledExhaustion_def]
  exact sdiff_subset_sdiff Subset.rfl (thickening_subset_of_subset _ (compl_subset_compl.mpr h))

/-- For any set {lean}`Ω`, the union of the stages $`\operatorname{filledExhaustion}(\Omega, n)` is
{lean}`interior Ω`. -/
theorem iUnion_filledExhaustion (Ω : Set E) : ⋃ n, filledExhaustion Ω n = interior Ω := by
  refine Subset.antisymm (iUnion_subset fun n ↦ (filledExhaustion_subset_interior_succ Ω n).trans
    (interior_mono (filledExhaustion_subset Ω (n + 1)))) fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ε⁻¹)
  have hn₁ : ‖x‖ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : ε⁻¹ < n + 1 := ((le_max_right _ _).trans hn).trans_lt (by linarith)
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [filledExhaustion_def]
  refine ⟨mem_closedBall_zero_iff.mpr (by linarith), fun h ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp h
  refine hy (hball ?_)
  rw [mem_ball, dist_comm]
  exact hxy.trans (inv_lt_of_inv_lt₀ hε hn₂)

/-- For an open set {lean}`Ω`, the stages $`\operatorname{filledExhaustion}(\Omega, n)` have union
{lean}`Ω`. -/
theorem _root_.IsOpen.iUnion_filledExhaustion {Ω : Set E} (hΩ : IsOpen Ω) :
    ⋃ n, filledExhaustion Ω n = Ω := by
  rw [TauCeti.iUnion_filledExhaustion, hΩ.interior_eq]

/-- *Compact cofinality in the interior.* Every compact subset {lean}`K ⊆ interior Ω` lies inside
$`\operatorname{interior}(\operatorname{filledExhaustion}(\Omega, n))` for some $`n`. -/
theorem _root_.IsCompact.exists_subset_interior_filledExhaustion {Ω K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ interior Ω) :
    ∃ n, K ⊆ interior (filledExhaustion Ω n) := by
  refine hK.elim_directed_cover (fun n ↦ interior (filledExhaustion Ω n))
    (fun _ ↦ isOpen_interior) ?_
    (Monotone.directed_le fun _ _ h ↦ interior_mono (filledExhaustion_monotone Ω h))
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_filledExhaustion Ω).symm ▸ hKΩ hx)
  exact mem_iUnion.mpr ⟨n + 1, filledExhaustion_subset_interior_succ Ω n hn⟩

/-- *Compact cofinality (strict).* Every compact subset {lean}`K` of an open set {lean}`Ω` lies
inside $`\operatorname{interior}(\operatorname{filledExhaustion}(\Omega, n))` for some $`n`. -/
theorem _root_.IsOpen.exists_subset_interior_filledExhaustion {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ n, K ⊆ interior (filledExhaustion Ω n) :=
  hK.exists_subset_interior_filledExhaustion (by rwa [hΩ.interior_eq])

/-- *Compact cofinality.* Every compact subset {lean}`K` of an open set {lean}`Ω` lies inside
$`\operatorname{filledExhaustion}(\Omega, n)` for some $`n`. -/
theorem _root_.IsOpen.exists_subset_filledExhaustion {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ n, K ⊆ filledExhaustion Ω n :=
  (hΩ.exists_subset_interior_filledExhaustion hK hKΩ).imp fun _ h ↦ h.trans interior_subset

/-- A series whose $`k`-th term is bounded by $`u(k)` on the stage
$`\operatorname{filledExhaustion}(\Omega, k)`, for a summable {lean}`u`, converges at every point of
{lean}`interior Ω`: such a point lies in every stage from some index on. -/
theorem summable_of_forall_norm_le_filledExhaustion {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {Ω : Set E} {t : ℕ → E → F} {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ k, ∀ x ∈ filledExhaustion Ω k, ‖t k x‖ ≤ u k) {x : E} (hx : x ∈ interior Ω) :
    Summable fun k ↦ t k x := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_filledExhaustion Ω).symm ▸ hx)
  exact .of_norm_bounded_eventually_nat hu <|
    Filter.eventually_atTop.2 ⟨j, fun k hk ↦ hb k x (filledExhaustion_mono hk hj)⟩

end Stages

section Compact

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]

/-- In a proper space, each stage {lean}`filledExhaustion Ω n` is compact. -/
theorem isCompact_filledExhaustion (Ω : Set E) (n : ℕ) : IsCompact (filledExhaustion Ω n) := by
  rw [filledExhaustion_def]
  exact (isCompact_closedBall _ _).diff isOpen_thickening

end Compact

end TauCeti

section CompactExhaustion

open TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] {Ω : Set E}

/-- The stages $`\operatorname{filledExhaustion}(\Omega, n)` of an open set {lean}`Ω` in a proper
space, as a compact exhaustion of the subtype {lean}`Ω`. -/
noncomputable def IsOpen.filledCompactExhaustion (hΩ : IsOpen Ω) : CompactExhaustion Ω :=
  CompactExhaustion.subtype Ω (filledExhaustion Ω) (isCompact_filledExhaustion Ω)
    (filledExhaustion_subset Ω) (filledExhaustion_subset_interior_succ Ω)
    hΩ.iUnion_filledExhaustion.superset

/-- A point of {lean}`Ω` lies in the {lean}`n`-th stage of {lean}`hΩ.filledCompactExhaustion`
exactly when it lies in {lean}`filledExhaustion Ω n`. -/
@[simp]
theorem IsOpen.mem_filledCompactExhaustion_iff (hΩ : IsOpen Ω) {n : ℕ} {x : Ω} :
    x ∈ hΩ.filledCompactExhaustion n ↔ (x : E) ∈ filledExhaustion Ω n := by
  rw [IsOpen.filledCompactExhaustion, CompactExhaustion.subtype_apply, mem_preimage]

end CompactExhaustion

section Filled

open TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- *A closed ball minus a thickening of $`\Omega^c` is filled in {lean}`Ω`.* In a real seminormed
space, for any open set {lean}`Ω`, radius $`0 \le r`, and $`\delta : \mathbb{R}`, no connected
component of {lean}`Ω \ (closedBall a r \ thickening δ Ωᶜ)` has compact closure contained in
{lean}`Ω`. -/
theorem IsOpen.isFilledIn_closedBall_sdiff_thickening {Ω : Set E} (hΩ : IsOpen Ω) (a : E)
    {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) :
    IsFilledIn (closedBall a r \ thickening δ Ωᶜ) Ω := by
  set K := closedBall a r \ thickening δ Ωᶜ
  have hKclosed : IsClosed K := isClosed_closedBall.sdiff isOpen_thickening
  rw [isFilledIn_iff]
  rintro x hx ⟨hcpt, hcl⟩
  set C := connectedComponentIn (Ω \ K) x
  have hfrK : frontier C ⊆ K :=
    (hΩ.frontier_connectedComponentIn_sdiff_subset_closure hcl).trans hKclosed.closure_subset
  by_cases hxb : x ∈ closedBall a r
  · have hxt : x ∈ thickening δ Ωᶜ := by_contra fun hxt ↦ hx.2 ⟨hxb, hxt⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hxt
    have hseg : segment ℝ x y ⊆ C :=
      (convex_segment x y).isPreconnected.subset_of_disjoint_frontier
        (disjoint_left.mpr fun z hzS hzfr ↦ (hfrK hzfr).2 <| mem_thickening_iff.mpr
          ⟨y, hy, (mem_closedBall.mp (segment_subset_closedBall_right x y hzS)).trans_lt hxy⟩)
        ⟨x, left_mem_segment ℝ x y, mem_connectedComponentIn hx⟩
    exact hy (hcl (subset_closure (hseg (right_mem_segment ℝ x y))))
  · exact hxb (closedConvexHull_min subset_rfl (convex_closedBall a r) isClosed_closedBall
      (filledHull_subset_closedConvexHull (nonempty_closedBall.mpr hr)
        (filledHull_mono sdiff_subset
          (subset_filledHull_of_frontier_subset (hcpt.isBounded.subset subset_closure) hfrK
            (mem_connectedComponentIn hx)))))

/-- Every stage {lean}`filledExhaustion Ω n` of an open set {lean}`Ω` in a real seminormed space is
filled in {lean}`Ω`. -/
theorem IsOpen.isFilledIn_filledExhaustion {Ω : Set E} (hΩ : IsOpen Ω) (n : ℕ) :
    IsFilledIn (filledExhaustion Ω n) Ω := by
  rw [filledExhaustion_def]
  exact hΩ.isFilledIn_closedBall_sdiff_thickening 0 (by positivity) _

end Filled

section Exhaustion

open TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- *Filled compact exhaustion.* Every open set {lean}`Ω` of a proper real seminormed space is the
union of compact sets $`K(n)` with $`K(n) \subseteq \operatorname{interior}(K(n + 1))`, each of
which is filled in {lean}`Ω`: no connected component of $`\Omega \setminus K(n)` is relatively
compact in {lean}`Ω`. -/
theorem IsOpen.exists_isFilledIn_compact_exhaustion {Ω : Set E} (hΩ : IsOpen Ω) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
      ⋃ n, K n = Ω ∧ ∀ n, IsFilledIn (K n) Ω :=
  ⟨filledExhaustion Ω, isCompact_filledExhaustion Ω, filledExhaustion_subset_interior_succ Ω,
    hΩ.iUnion_filledExhaustion, hΩ.isFilledIn_filledExhaustion⟩

end Exhaustion
