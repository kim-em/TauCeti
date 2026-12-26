/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import scripts.DocRoles

set_option doc.verso true

/-!
# The derived action is closable

Let $`\pi` be a strongly continuous representation of a real Lie group $`G` on a Banach space $`V`.
For a left-invariant derivation $`Y`, the derived action $`d\pi(Y)` on smooth vectors is closable:
if smooth vectors $`v_n \to v` and $`d\pi(Y) v_n \to z` in $`V`, then
$`\operatorname{lieDerivative}(\pi, Y, v) = z`. In the proof, along the one-parameter subgroup
$`t \mapsto \exp(tY)` the derivatives $`\pi(\exp(tY))\, d\pi(Y) v_n` converge locally uniformly to
$`\pi(\exp(tY))\, z`, because the operators $`\pi g` are uniformly bounded on compact sets
({name}`ContRepresentation.exists_norm_apply_le_of_isCompact`), so the limit
$`t \mapsto \pi(\exp(tY))\, v` has derivative $`z` at $`0`; the statement records only the resulting
equation $`\operatorname{lieDerivative}(\pi, Y, v) = z`. This does not show that the limit $`v` is a
smooth vector.

## Main results

* {forward}`ContRepresentation.lieDerivative_eq_of_tendsto`: the derived action is closable, with
  the derivative of the limit given by the limit of the derivatives.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The derived action is closable.* If $`v_n \to v` and $`d\pi(Y) v_n \to z` in {lean}`V` for
smooth vectors $`v_n` of a strongly continuous representation on a Banach space, then
{lean}`lieDerivative π Y v = z`. The limit {lean}`v` itself is not shown to be a smooth vector. -/
theorem lieDerivative_eq_of_tendsto [CompleteSpace V]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (Y : LeftInvariantDerivation I G)
    {u : ℕ → V} (hu : ∀ n, IsLieSmoothVector I π (u n)) {v z : V}
    (hv : Tendsto u atTop (𝓝 v)) (hz : Tendsto (fun n ↦ lieDerivative π Y (u n)) atTop (𝓝 z)) :
    lieDerivative π Y v = z := by
  have hderiv (n : ℕ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ π (lieExp (s • Y)) (u n))
      (π (lieExp (t • Y)) (lieDerivative π Y (u n))) t := by
    have h := (hu n).hasDerivAt_apply_mul_lieExp_smul Y (lieExp (t • Y))
    rw [← (hu n).apply_lieDerivative] at h
    have h' := ((sub_self t).symm ▸ h :
      HasDerivAt _ (π (lieExp (t • Y)) (lieDerivative π Y (u n))) (t - t)).comp_sub_const t t
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp [← lieExp_add_smul]
  have hlim : HasDerivAt (fun s : ℝ ↦ π (lieExp (s • Y)) v) (π (lieExp ((0 : ℝ) • Y)) z) 0 := by
    refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s ↦ π (lieExp (s • Y)) (u n))
      (f' := fun n s ↦ π (lieExp (s • Y)) (lieDerivative π Y (u n)))
      (g' := fun s ↦ π (lieExp (s • Y)) z) isOpen_univ ?_
      (Eventually.of_forall fun n s _ ↦ hderiv n s)
      (fun s _ ↦ ((π (lieExp (s • Y))).continuous.tendsto v).comp hv) (Set.mem_univ 0)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨C, hC0, hC⟩ :=
      exists_norm_apply_le_of_isCompact hπ (hK.image (continuous_lieExp_smul Y))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hCδ⟩ := exists_pos_mul_lt hε C
    have hz' := (tendsto_iff_norm_sub_tendsto_zero.1 hz).eventually (gt_mem_nhds hδ)
    filter_upwards [hz'] with n hn s hs
    rw [dist_eq_norm, ← map_sub]
    calc ‖π (lieExp (s • Y)) (z - lieDerivative π Y (u n))‖
        ≤ C * ‖z - lieDerivative π Y (u n)‖ := hC _ ⟨s, hs, rfl⟩ _
      _ ≤ C * δ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hn.le hC0
      _ < ε := hCδ
  rw [lieDerivative_def, hlim.deriv, zero_smul, lieExp_zero, map_one, one_apply_eq_self]

end ContRepresentation
