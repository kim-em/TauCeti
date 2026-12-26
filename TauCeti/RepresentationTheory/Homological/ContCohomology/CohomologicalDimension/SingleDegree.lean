/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Torsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCoefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomological dimension is detected in a single degree

For a compact group $`G`, the vanishing predicate {name}`TauCeti.CohomologicalDimensionLE` with
arguments $`p`, $`G`, $`n`, which asks for $`H^i(G, M) = 0` in every degree $`i > n` and for every
discrete $`p`-primary torsion $`G`-module $`M`, holds as soon as the single degree $`n + 1` vanishes
for every such $`M`. Dimension shifting supplies the induction step:
$`H^{i+1}(G, M) \cong H^i(G, \operatorname{Coind}_1^G M / M)` for $`i \ge 1`
({name}`TauCeti.ContCohomology.dimensionShiftIso`), and the shifted module
$`\operatorname{Coind}_1^G M / M` is again a discrete $`p`-primary torsion module
({name}`TauCeti.ContCohomology.isAddPGroup_coindQuotient`), so vanishing in degree $`i` for every
module of the class gives vanishing in degree $`i + 1` for every module of the class. The shifted
module need not be finite even when $`M` is, which is why the statement quantifies over all discrete
$`p`-primary torsion modules; the single-degree test on the finite modules then follows because, in
each fixed degree, the vanishing of $`H^i(G, M)` for a discrete $`p`-primary torsion $`M` is
detected on the finite discrete $`p`-primary $`G`-modules
({name}`TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_forall_finite`).

The two tests are recorded for the predicate and for the invariant $`cd_p G`. They are the standard
reductions of Serre, _Galois Cohomology_, I §3.2, Prop. 11, and of Neukirch–Schmidt–Wingberg,
_Cohomology of Number Fields_, (3.3.2), before the passage to simple modules, which for a pro-$`p`
group is the further reduction to the single module $`\mathbb{F}_p`.

## Main results

* {forward}`TauCeti.cohomologicalDimensionLE_iff_forall_subsingleton_succ`:
  {name}`TauCeti.CohomologicalDimensionLE` with arguments $`p`, $`G`, $`n` holds exactly when
  $`H^{n+1}(G, M)` vanishes for every discrete $`p`-primary torsion $`G`-module $`M`.
* {forward}`TauCeti.cohomologicalDimensionLE_iff_forall_finite_subsingleton_succ`: the same test on
  the finite modules, for $`p \ne 0`.
* {forward}`TauCeti.cohomologicalDimensionAt_le_iff_forall_subsingleton_succ` and
  {forward}`TauCeti.cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ`: the two tests
  for $`cd_p G \le n`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §3.2, Prop. 11.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.3.2).
-/

public section

namespace TauCeti

open ContCohomology

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- *Vanishing in one degree gives vanishing above it.* For a compact group {lean}`G`, the predicate
{lean}`CohomologicalDimensionLE p G n` holds exactly when $`H^{n+1}(G, M)` vanishes for every
discrete {lean}`p`-primary torsion {lean}`G`-module $`M`: dimension shifting through
$`\operatorname{Coind}_1^G M` carries vanishing in degree $`n + 1` upward, one degree at a time. -/
theorem cohomologicalDimensionLE_iff_forall_subsingleton_succ (n : ℕ) :
    CohomologicalDimensionLE.{u} p G n ↔
      ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) := by
  refine ⟨fun h M _ _ _ _ _ hM ↦ cohomologicalDimensionLE_iff.mp h M hM (n + 1) n.lt_succ_self,
    fun h ↦ ?_⟩
  -- vanishing in degree `i` for every module of the class, by induction on `i ≥ n + 1`
  suffices H : ∀ i, n + 1 ≤ i →
      ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
        Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G M)) from
    cohomologicalDimensionLE_iff.mpr fun M _ _ _ _ _ hM i hi ↦ H i hi M hM
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    intro M _ _ _ _ _ hM
    have := ih (CoindQuotient G ⊥ M) (isAddPGroup_coindQuotient G ⊥ M hM)
    exact (dimensionShiftIso G M i (by omega)).toContinuousLinearEquiv.toEquiv.subsingleton

/-- *The finite single-degree test.* For a compact group {lean}`G` and $`p \ne 0`, the predicate
{lean}`CohomologicalDimensionLE p G n` holds exactly when $`H^{n+1}(G, M)` vanishes for every
*finite* discrete {lean}`p`-primary {lean}`G`-module $`M`. -/
theorem cohomologicalDimensionLE_iff_forall_finite_subsingleton_succ (hp : p ≠ 0) (n : ℕ) :
    CohomologicalDimensionLE.{u} p G n ↔
      ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M] [Finite M], IsAddPGroup p M →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) := by
  rw [cohomologicalDimensionLE_iff_forall_subsingleton_succ]
  exact ⟨fun h M _ _ _ _ _ _ hM ↦ h M hM, fun h M _ _ _ _ _ hM ↦
    ContinuousCohomology.subsingleton_continuousCohomology_of_forall_finite hp hM (n + 1) h⟩

variable (p G)

/-- *$`cd_p G \le n` is detected in degree $`n + 1`*: for a compact group {lean}`G`, $`cd_p G \le n`
exactly when $`H^{n+1}(G, M)` vanishes for every discrete {lean}`p`-primary torsion {lean}`G`-module
$`M`. -/
theorem cohomologicalDimensionAt_le_iff_forall_subsingleton_succ (n : ℕ) :
    cohomologicalDimensionAt.{u} p G ≤ n ↔
      ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) := by
  rw [cohomologicalDimensionAt_le_iff, cohomologicalDimensionLE_iff_forall_subsingleton_succ]

/-- *$`cd_p G \le n` is detected in degree $`n + 1` on finite coefficients*: for a compact group
{lean}`G` and $`p \ne 0`, $`cd_p G \le n` exactly when $`H^{n+1}(G, M)` vanishes for every finite
discrete {lean}`p`-primary {lean}`G`-module $`M`. -/
theorem cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ (hp : p ≠ 0) (n : ℕ) :
    cohomologicalDimensionAt.{u} p G ≤ n ↔
      ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M] [Finite M], IsAddPGroup p M →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) := by
  rw [cohomologicalDimensionAt_le_iff,
    cohomologicalDimensionLE_iff_forall_finite_subsingleton_succ hp]

end TauCeti
