/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cerf.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
-- Private: used only inside proofs.
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Calculus.Morse.Cerf.Persistence
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import scripts.DocRoles

set_option doc.verso true

/-!
# Birth–death points of a family on a manifold are isolated degeneracies

Let $`f t : M \to \mathbb{R}` be a one-parameter family of functions on a boundaryless
finite-dimensional manifold, jointly $`C^3`, with only birth–death degeneracies
({name}`TauCeti.HasManifoldBirthDeathCriticalPointsOn`): at each of its critical points the family
is transverse, and the third derivative does not vanish along the kernel of the Hessian. This file
shows that the degenerate critical points of such a family are *isolated*: near a point $`(t, x)` at
which the family has only birth–death degeneracies, every critical point $`y` of a nearby $`f(s)`,
with $`(s, y) \ne (t, x)`, is nondegenerate
({forward}`TauCeti.HasManifoldBirthDeathCriticalPointsOn.eventually_isManifoldNondegenerateCriticalPoint`).
Consequently, a family with only birth–death degeneracies on a compact set
$`K \subseteq \mathbb{R} \times M` has only finitely many degenerate critical points in $`K`
({forward (full := TauCeti.HasManifoldBirthDeathCriticalPointsOn.finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint)}`finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint`
in the namespace {name}`TauCeti.HasManifoldBirthDeathCriticalPointsOn`), and hence only finitely
many parameters $`t` at which $`f(t)` has one there.

Together with the density of the families with only birth–death degeneracies on a compact set
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cerf.Generic")}`TauCeti.dense_setOf_hasManifoldBirthDeathCriticalPointsOn`),
this shows that for $`n \ge 4` the $`C^n` families whose degeneracies on a compact set are isolated
birth–death points are dense: the density and isolation halves of Cerf's theorem. Openness of this
set is not proved here.

The isolation is read off its Euclidean counterpart,
{name}`TauCeti.HasBirthDeathCriticalPointsOn.eventually_isNondegenerateCriticalPoint`, in the
preferred chart at $`x`. The map $`(s, y) \mapsto (s, \varphi y)`, with $`\varphi` the extended
chart at $`x`, sends punctured neighbourhoods of $`(t, x)` to punctured neighbourhoods of
$`(t, \varphi x)` ({name}`ModelWithCorners.tendsto_prodMk_extChartAt_nhdsNE`), and on the source of
the chart both criticality and nondegeneracy of $`y` may be read in $`\varphi`
({name}`TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source` and
{name}`TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas`). The finiteness
follows from the isolation by compactness ({name}`IsCompact.finite_sdiff_of_mem_codiscreteWithin`).

## Main results

* {forward}`TauCeti.HasManifoldBirthDeathCriticalPointsOn.eventually_isManifoldNondegenerateCriticalPoint`:
  near a point with only birth–death degeneracies, every other critical point of the family is
  nondegenerate.
* {name}`TauCeti.HasManifoldBirthDeathCriticalPointsOn` namespace,
  {forward (full := TauCeti.HasManifoldBirthDeathCriticalPointsOn.finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint)}`finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint`:
  a family with only birth–death degeneracies on a compact set has finitely many degenerate critical
  points there.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS *39* (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Function Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 3 M] {f : ℝ → M → ℝ} {t : ℝ} {x : M}

namespace HasManifoldBirthDeathCriticalPointsOn

/-- *Degeneracies are isolated at a point where only birth–death degeneracies occur.* Let
{lean}`f t` be a family of functions on a boundaryless finite-dimensional manifold, jointly $`C^3`
at $`(t, x)`, with only birth–death degeneracies at $`(t, x)`. Then near $`(t, x)`, every critical
point $`y` of $`f(s)`, with $`(s, y) \ne (t, x)`, is nondegenerate.

At a critical point {lean}`x` of {lean}`f t` the hypothesis says that {lean}`x` is either
nondegenerate or a birth–death point; at any other point there is no critical point of the family
nearby. -/
theorem eventually_isManifoldNondegenerateCriticalPoint
    (h : HasManifoldBirthDeathCriticalPointsOn I f {(t, x)})
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x)) :
    ∀ᶠ z in 𝓝[≠] (t, x), z.2 ∈ criticalPoints I (f z.1) →
      IsManifoldNondegenerateCriticalPoint I (f z.1) z.2 := by
  -- The Euclidean statement for the family read in the preferred chart at `x`.
  have hg : ContDiffAt ℝ 3 (uncurry fun s y ↦ f s ((extChartAt I x).symm y))
      (t, extChartAt I x x) :=
    hf.contDiffAt_comp_prodMap_extend_symm (IsManifold.chart_mem_maximalAtlas (n := 3) x)
      (mem_chart_source H x)
  have hE := HasBirthDeathCriticalPointsOn.eventually_isNondegenerateCriticalPoint
    (hasManifoldBirthDeathCriticalPointsOn_singleton_iff.1 h) hg
  filter_upwards [(I.tendsto_prodMk_extChartAt_nhdsNE t x).eventually hE,
    nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x))]
    with z hz hzs hzc
  -- Criticality and nondegeneracy of `z.2` are both read in the chart at `x`.
  exact (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x) (by rwa [← extChartAt_source (I := I)])).2
    (hz ((mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source hzs).1 hzc))

/-- *A family with only birth–death degeneracies has finitely many of them in a compact set.* Let
$`f(t)` be a family of functions on a boundaryless finite-dimensional manifold with only birth–death
degeneracies on a compact set $`K \subseteq \mathbb{R} \times M`, jointly $`C^3` at every point of
{lean}`K`. Then only finitely many points $`(t, x) \in K` are degenerate critical points of $`f(t)`,
so only finitely many parameters $`t` have one in {lean}`K`. -/
theorem finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint
    {K : Set (ℝ × M)} (h : HasManifoldBirthDeathCriticalPointsOn I f K) (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) z) :
    {z ∈ K | z.2 ∈ criticalPoints I (f z.1) ∧
      ¬ IsManifoldNondegenerateCriticalPoint I (f z.1) z.2}.Finite := by
  -- The degenerate critical points are the complement in `K` of a set codiscrete within `K`.
  have hcod : {z : ℝ × M | z.2 ∈ criticalPoints I (f z.1) →
      IsManifoldNondegenerateCriticalPoint I (f z.1) z.2} ∈ codiscreteWithin K := by
    refine mem_codiscreteWithin.2 fun z hz ↦ disjoint_principal_right.2 ?_
    filter_upwards [eventually_isManifoldNondegenerateCriticalPoint
      (h.mono (singleton_subset_iff.2 hz)) (hf z hz)] with w hw hwK
    exact hwK.2 hw
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hcod).subset ?_
  rintro z ⟨hzK, hzc, hzn⟩
  exact ⟨hzK, fun hz ↦ hzn (hz hzc)⟩

end HasManifoldBirthDeathCriticalPointsOn

end TauCeti
