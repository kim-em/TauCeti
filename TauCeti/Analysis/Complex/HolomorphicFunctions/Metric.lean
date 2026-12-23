/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic
public import TauCeti.Analysis.Normed.Module.Exhaustion
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# An explicit complete metric on holomorphic functions

For an open set $`U \subseteq \mathbb{C}`, the algebra
{forward_lean (ns := TauCeti.HolomorphicFunctions)}`holomorphicFunctions U` carries the uniformity
of compact convergence inherited from $`C(U, \mathbb{C})`. This file realizes that uniformity by an
explicit metric. The stages are the explicit filled exhaustion of $`U`,

$`K_n = \operatorname{closedBall}(0, n + 1) \setminus \operatorname{thickening}((n + 1)^{-1}, U^c)`

({name}`TauCeti.filledExhaustion`, viewed in the subtype $`U` through
{name}`IsOpen.filledCompactExhaustion`), and the distance of $`f` and $`g` is

$`d(f, g) = \sum_{n \ge 0} 2^{-(n+1)} s_n / (1 + s_n)`, where
$`s_n = \sup_{z \in K n} \|f z - g z\|`,

the comparison distance {name}`CompactExhaustion.compactConvergenceDist` of this exhaustion.
{forward_lean}`TauCeti.HolomorphicFunctions.metricSpace U` is the resulting metric space structure.
Its uniform structure is the native one
({forward}`TauCeti.HolomorphicFunctions.metricSpace_toUniformSpace`), so it is a complete metric
({forward}`TauCeti.HolomorphicFunctions.completeSpace_metricSpace`), and convergence in
{forward_lean (ns := TauCeti.HolomorphicFunctions)}`holomorphicFunctions U` is convergence to zero
of $`d`. The structure is a definition, not an instance, so the canonical uniformity of
{forward_lean (ns := TauCeti.HolomorphicFunctions)}`holomorphicFunctions U` stays the only one
installed. For $`U = \mathbb{C}` every stage is a closed disc, and two constants $`a`, $`b` are at
distance $`\|a - b\| / (1 + \|a - b\|)`; for instance constants differing by $`1` are at distance
$`1 / 2`.

## References

* A. Rainer, _Advanced Complex Analysis_, §11, equation (11.2).
* J. B. Conway, _Functions of One Complex Variable I_, 2nd ed., §VII.1.
-/

public section

namespace TauCeti

open Filter Set Topology TopologicalSpace

namespace HolomorphicFunctions

variable (U : Opens ℂ)

/-- The explicit metric on {lean}`holomorphicFunctions U`: the comparison distance
$`\sum_{n \ge 0} 2^{-(n+1)} s_n / (1 + s_n)` of the filled exhaustion stages
$`\operatorname{closedBall}(0, n + 1) \setminus \operatorname{thickening}((n + 1)^{-1}, U^c)`, where
$`s_n` is the sup-distance on the $`n`-th stage. Its uniform structure is the uniformity of compact
convergence. This is not an instance. -/
@[instance_reducible]
noncomputable def metricSpace : MetricSpace (holomorphicFunctions U) :=
  MetricSpace.induced Subtype.val Subtype.val_injective
    U.isOpen.filledCompactExhaustion.compactConvergenceMetricSpace

/-- The distance of {lean}`metricSpace U` is the comparison distance of the filled exhaustion of
{lean}`U`. -/
@[simp]
theorem metricSpace_dist (f g : holomorphicFunctions U) :
    @dist _ (metricSpace U).toDist f g =
      U.isOpen.filledCompactExhaustion.compactConvergenceDist f.val g.val := by
  rw [← CompactExhaustion.compactConvergencePseudoMetricSpace_dist,
    ← CompactExhaustion.compactConvergenceMetricSpace_toPseudoMetricSpace]
  -- Mathlib has no lemma for the distance of `MetricSpace.induced`: by definition it is the
  -- ambient distance of the images under `Subtype.val`.
  rfl

/-- The metric {lean}`metricSpace U` induces the uniformity of compact convergence of
{lean}`holomorphicFunctions U`. -/
theorem metricSpace_toUniformSpace :
    (metricSpace U).toUniformSpace = (inferInstance : UniformSpace (holomorphicFunctions U)) := by
  -- Mathlib has no lemma for the uniform structure of `MetricSpace.induced`: by definition it is
  -- the pullback of the ambient one along `Subtype.val`.
  have h : (metricSpace U).toUniformSpace = UniformSpace.comap Subtype.val
      U.isOpen.filledCompactExhaustion.compactConvergenceMetricSpace.toUniformSpace := (rfl)
  rw [h, CompactExhaustion.compactConvergenceMetricSpace_toPseudoMetricSpace,
    CompactExhaustion.compactConvergencePseudoMetricSpace_toUniformSpace]
  -- The subtype uniformity `instUniformSpaceSubtype` is defined as this pullback.
  rfl

/-- The metric {lean}`metricSpace U` is complete. -/
theorem completeSpace_metricSpace : @CompleteSpace _ (metricSpace U).toUniformSpace := by
  rw [metricSpace_toUniformSpace]
  infer_instance

variable {U}

/-- Convergence in {lean}`holomorphicFunctions U` is convergence to zero of the explicit distance.
-/
theorem tendsto_iff_compactConvergenceDist_tendsto_zero {ι : Type*} {p : Filter ι}
    {F : ι → holomorphicFunctions U} {f : holomorphicFunctions U} :
    Tendsto F p (𝓝 f) ↔
      Tendsto (fun i ↦ U.isOpen.filledCompactExhaustion.compactConvergenceDist (F i).val f.val)
        p (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact CompactExhaustion.tendsto_iff_compactConvergenceDist_tendsto_zero

/-- On $`U = \mathbb{C}` every stage is a closed disc, so two constants {lean}`a` and {lean}`b` are
at distance $`\|a - b\| / (1 + \|a - b\|)`. -/
theorem metricSpace_dist_algebraMap_top (a b : ℂ) :
    @dist _ (metricSpace ⊤).toDist (algebraMap ℂ (holomorphicFunctions ⊤) a)
        (algebraMap ℂ (holomorphicFunctions ⊤) b) = ‖a - b‖ / (1 + ‖a - b‖) := by
  have hK (n : ℕ) : ((⊤ : Opens ℂ).isOpen.filledCompactExhaustion n).Nonempty :=
    ⟨⟨0, trivial⟩, by
      simp only [Opens.coe_top, IsOpen.mem_filledCompactExhaustion_iff, filledExhaustion_univ,
        Metric.mem_closedBall, dist_self]
      positivity⟩
  have hconst (c : ℂ) : (algebraMap ℂ (holomorphicFunctions ⊤) c).val =
      ContinuousMap.const _ c := by
    ext
    simp
  rw [metricSpace_dist, hconst, hconst, ← dist_eq_norm]
  exact CompactExhaustion.compactConvergenceDist_const hK a b

end HolomorphicFunctions

end TauCeti
