/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Residual

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Normal
import TauCeti.Topology.Algebra.ProperAction.Quotient
import TauCeti.GroupTheory.GroupAction.Free
-- Elaboration performance: the statements below are about smooth forms on manifolds with long
-- instance-laden presentations, and checking that two such form types agree needs the bodies of
-- `smoothBundleForms` and `SmoothForm.mpullback`. Without them the proofs take many minutes.
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction in stages by a closed normal subgroup

Let a Lie group $`G` act properly on a symplectic manifold $`(M, \sigma)` with a
coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, and let $`N` be a closed normal
subgroup of $`G`, with its closed-subgroup Lie group structure
({name}`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`) and the restricted moment map
$`\mu_N = \mu \circ d\iota` of the inclusion $`\iota : N \to G`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype_ofIsClosed)}`IsEquivariantMomentMap.comp_subtype_ofIsClosed`).
Reduction in stages by $`N` first reduces by $`N` at $`0`, and then by the residual group $`G / N`.
This file constructs the first stage and its residual symmetry, the data that reduction in stages
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range)}`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`,
stated for arbitrary presentations of the reduced spaces) takes as input. Its application to the
actual reduced spaces, with the stage data bundled, is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.NormalSecondStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace`.

* *The first-stage level.* The level $`Z_1 = \mu_N^{-1}(0)` is invariant under all of $`G`, which
  acts on it by restriction
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.subtypeLevelMulAction)}`IsEquivariantMomentMap.subtypeLevelMulAction`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coe_smul_subtypeLevelMulAction)}`IsEquivariantMomentMap.coe_smul_subtypeLevelMulAction`):
  this is
  {name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.compMonoidHomLevelMulAction)}`IsEquivariantMomentMap.compMonoidHomLevelMulAction`
  for $`N \to\iota G \to\pi G / N`, whose Lie algebra hypotheses are the exactness of
  $`\mathfrak{n} \to \mathfrak{g} \to \operatorname{Lie}(G / N)`
  ({name}`Subgroup.ker_groupLieAlgebraMap_mk'`). For a regular level this action is smooth
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_subtypeLevelMulAction)}`IsEquivariantMomentMap.contMDiffSMul_subtypeLevelMulAction`),
  it is proper if the action on $`M` is
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_subtypeLevelMulAction)}`IsEquivariantMomentMap.properSMul_subtypeLevelMulAction`),
  and $`N` acts freely on $`Z_1` if it does at the points of $`Z_1` in $`M`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_subtypeLevelMulAction)}`IsEquivariantMomentMap.isCancelSMul_subtypeLevelMulAction`).
* *The first-stage reduced space.* If $`N` acts freely on $`Z_1`, then $`0` is a regular value of
  $`\mu_N`, the orbit space $`Z_1 / N` is a manifold
  ({name}`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`) and, for an $`N`-invariant symplectic
  form $`\sigma`, it carries a unique symplectic form $`\eta_1` with
  $`\pi_1^* \eta_1 = i_1^* \sigma` for the orbit projection $`\pi_1` and the inclusion
  $`i_1 : Z_1 \to M`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel)}`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel`).
  The fibres of $`\pi_1` are the $`N`-orbits
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_subtypeLevel)}`IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_subtypeLevel`),
  so its vertical directions are the orbit directions $`\mathfrak{n} \cdot z`, the kernel of
  $`d\pi_1` ({name}`Subgroup.ker_mfderiv_orbitRelQuotientMkOfIsClosed`), which is what the descent
  of $`i_1^* \sigma`
  ({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback)}`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback`)
  needs.
* *The residual moment map.* The quotient Lie group $`G / N` acts smoothly on $`Z_1 / N` by
  $`[g] \cdot [z] = [g \cdot z]` ({name}`Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed`), so
  $`\pi_1` is equivariant
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.quotientMk_eq_smul_quotientMk_subtypeLevel)}`IsEquivariantMomentMap.quotientMk_eq_smul_quotientMk_subtypeLevel`).
  For every form $`\eta_1` with $`\pi_1^* \eta_1 = i_1^* \sigma` there is a unique
  $`\mu_1 : Z_1 / N \to \operatorname{Lie}(G / N)^*` with $`\mu_1([z]) \circ d\pi = \mu(z)`, and it
  is a coadjoint-equivariant moment map of the residual action
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_mk'_eq_and_isEquivariantMomentMap)}`IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_mk'_eq_and_isEquivariantMomentMap`,
  from the abstract residual moment map
  {name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_eq_and_isEquivariantMomentMap)}`IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_eq_and_isEquivariantMomentMap`).
* *The residual action is proper, with stabilizers the images of stabilizers in $`G`.* These supply
  the properness and freeness hypotheses under which the second stage, the reduction of $`Z_1 / N`
  by $`G / N` at $`0`, is again a Marsden–Weinstein–Meyer reduction. If $`G` acts properly on $`M`,
  then $`G / N` acts properly on $`Z_1 / N`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_quotientGroup_subtypeLevel)}`IsEquivariantMomentMap.properSMul_quotientGroup_subtypeLevel`),
  because $`Z_1` is closed in the locally compact manifold $`M`
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.isClosed_preimage_singleton`) and properness descends to
  orbit spaces ({name}`MulAction.orbitRel.Quotient.properSMul_quotientGroup`). The stabilizer of
  $`[z]` in $`G / N` is the image of the stabilizer of $`z` in $`G`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_quotientGroup_quotientMk_subtypeLevel)}`IsEquivariantMomentMap.stabilizer_quotientGroup_quotientMk_subtypeLevel`),
  so $`G / N` acts freely at the classes of the points of $`\mu^{-1}(0)` at which $`G` acts freely.
* *Freeness in stages.* Let $`N` act freely on $`Z_1`, and let $`\mu_1` satisfy
  $`\mu_1([z]) \circ d\pi = \mu(z)`. Then $`G` acts freely on the level $`\mu^{-1}(0)` exactly when
  $`G / N` acts freely on the level $`\mu_1^{-1}(0)`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_eq_bot_of_stabilizer_quotient_eq_bot)}`IsEquivariantMomentMap.stabilizer_eq_bot_of_stabilizer_quotient_eq_bot`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot)}`IsEquivariantMomentMap.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot`;
  the second direction does not use the freeness of $`N`). These are the freeness hypotheses of the
  second-stage and of the direct Marsden–Weinstein–Meyer reduced spaces at $`0`.
* *Regularity in stages.* Let $`N` act freely on $`Z_1`, and let $`\mu_1` be a coadjoint-equivariant
  moment map of the residual action with $`\mu_1([z]) \circ d\pi = \mu(z)`. Then $`0` is a regular
  value of $`\mu` exactly when it is a regular value of $`\mu_1`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_iff_quotient_subtypeLevel)}`IsEquivariantMomentMap.forall_differential_surjective_iff_quotient_subtypeLevel`),
  by the regularity statements for an arbitrary first-stage presentation
  ({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range)}`IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range`,
  {name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one)}`IsEquivariantMomentMap.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one`)
  applied to the orbit projection $`\pi_1`. In particular, if $`G` acts freely on $`\mu^{-1}(0)`,
  then $`0` is a regular value of $`\mu` and hence of $`\mu_1`. So the second stage satisfies all
  three hypotheses of the Marsden–Weinstein–Meyer theorem: properness, freeness and regularity.

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by a normal
  subgroup: the first-stage reduced space and the induced moment map of the residual group).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {N : Subgroup G} [N.Normal] {n₁ : ℕ}

variable (hN : IsClosed (N : Set G))

/-! ### The first-stage level -/

omit [I'.Boundaryless] [N.Normal] in
/-- *The restricted moment map of a closed subgroup.* For a closed subgroup {lean}`N` of {lean}`G`
with its closed-subgroup Lie group structure, $`\mu_N = \mu \circ d\iota` is a coadjoint-equivariant
moment map of the action of {lean}`N`, where $`d\iota` is the differential at the identity of the
inclusion $`\iota : N \to G`. -/
theorem comp_subtype_ofIsClosed (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    σ.IsEquivariantMomentMap fun x ↦ (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
        (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
    (I'' := I') (M := M)
  hμ.comp_subtype
    ((Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiff_subtypeVal.mdifferentiableAt
      (by simp))

/-- *{lean}`G` acts on the first-stage level.* For a closed normal subgroup {lean}`N`, the level
$`\mu_N^{-1}(0)` of the restricted moment map is invariant under {lean}`G`, which acts on it by
restricting its action on {lean}`M`. -/
@[instance_reducible]
def subtypeLevelMulAction (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    MulAction G ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
    (I'' := I') (M := M)
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  hμ.compMonoidHomLevelMulAction
    ((Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiff_subtypeVal.mdifferentiableAt
      (by simp)) (fun _ _ ↦ rfl) (QuotientGroup.mk'_comp_subtype N)
    (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le


omit [I'.Boundaryless] in
/-- The action of {lean}`G` on the first-stage level is the restriction of its action on {lean}`M`.
-/
@[simp]
theorem coe_smul_subtypeLevelMulAction (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ∀ (g : G) (z : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0), ((g • z :
        (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) : M) = g • (z : M) :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
    (I'' := I') (M := M)
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  hμ.coe_smul_compMonoidHomLevelMulAction _ (fun _ _ ↦ rfl) (QuotientGroup.mk'_comp_subtype N)
    (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le

omit [I'.Boundaryless] in
/-- The action of {lean}`N` on the first-stage level, as a subgroup of {lean}`G`, is the restriction
of its action on {lean}`M`. -/
@[simp]
theorem coe_smul_subtypeLevelMulAction_subgroup (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ∀ (k : N) (z : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0), ((k • z :
        (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) : M) = k • (z : M) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := hμ.subtypeLevelMulAction hN
  intro k z
  rw [Subgroup.smul_def, Subgroup.smul_def, hμ.coe_smul_subtypeLevelMulAction hN]

/-- *{lean}`G` acts smoothly on the first-stage level*, for its regular-level manifold structure. -/
theorem contMDiffSMul_subtypeLevelMulAction (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    ∀ (hreg₁ : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 →
        Surjective ((hμ.comp_subtype_ofIsClosed hN).differential x))
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
      letI := hμ.subtypeLevelMulAction hN
      ContMDiffSMul I 𝓘(ℝ, Fin n₁ → ℝ) ∞ G ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
    (I'' := I') (M := M)
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  fun hreg₁ hn₁ ↦ hμ.contMDiffSMul_compMonoidHomLevelMulAction _ (fun _ _ ↦ rfl)
    (QuotientGroup.mk'_comp_subtype N) (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le hreg₁ hn₁

omit [I'.Boundaryless] in
/-- *{lean}`G` acts properly on the first-stage level* if it acts properly on {lean}`M`, the level
being a {lean}`G`-invariant subspace of {lean}`M`. -/
theorem properSMul_subtypeLevelMulAction [ProperSMul G M] (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ProperSMul G ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
    (I'' := I') (M := M)
  letI := hμ.subtypeLevelMulAction hN
  Topology.IsEmbedding.subtypeVal.properSMul_of_isEmbedding Topology.IsEmbedding.id
    (hμ.coe_smul_subtypeLevelMulAction hN) fun g _ _ _ ↦ ⟨g, rfl⟩

omit [I'.Boundaryless] in
/-- *{lean}`N` acts freely on the first-stage level* if it acts freely at every point of the level.
-/
theorem isCancelSMul_subtypeLevelMulAction (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    ∀ (_ : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
        N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥),
      letI := hμ.subtypeLevelMulAction hN
      IsCancelSMul N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
    (I'' := I') (M := M)
  fun hfree ↦
  letI := hμ.subtypeLevelMulAction hN
  isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦ by
    rw [eq_bot_iff, ← hfree z ((hμ.comp_subtype_ofIsClosed hN).mem_levelSubMulAction.1 z.property)]
    intro n hn
    rw [MulAction.mem_stabilizer_iff] at hn ⊢
    exact (hμ.coe_smul_subtypeLevelMulAction_subgroup hN n z).symm.trans (congrArg Subtype.val hn)

/-! ### The first-stage reduced space -/

omit [I'.Boundaryless] in
/-- *The fibres of the first-stage projection* $`\mu_N^{-1}(0) \to \mu_N^{-1}(0) / N` are the
{lean}`N`-orbits: two points of the level have the same image exactly when an element of {lean}`N`
carries the second to the first in {lean}`M`. -/
theorem quotientMk_eq_quotientMk_iff_subtypeLevel (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ∀ z z' : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0, (Quotient.mk (MulAction.orbitRel
        N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))) z = (Quotient.mk
            (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
                0))) z' ↔ ∃ k : N, k • (z' : M) = z := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := hμ.subtypeLevelMulAction hN
  intro z z'
  rw [eq_comm, MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  simp only [Subtype.ext_iff, hμ.coe_smul_subtypeLevelMulAction_subgroup hN]

/-- The vertical directions of the first-stage orbit projection
$`\mu_N^{-1}(0) \to \mu_N^{-1}(0) / N` are the vectors that the inclusion of the level carries into
the orbit directions $`\mathfrak{n} \cdot z` of {lean}`N`. -/
private theorem ker_mfderiv_quotientMk_subtypeLevel [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    ∀ (hfree : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      ∀ z : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0,
        (mfderiv 𝓘(ℝ, Fin n₁ → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
            (I := I) N).toSubmodule (Fin n₁ → ℝ)) (Quotient.mk (MulAction.orbitRel N
                ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))) z).ker =
          ((lieAnnihilator ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
              N).toSubmodule) N)
            (0 : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
                N).toSubmodule) N))).toSubmodule.map
            ((InfinitesimalAction.fundamental 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
                N).toSubmodule) N I' M).eval z)).comap
            (mfderiv 𝓘(ℝ, Fin n₁ → ℝ) I' (Subtype.val : (hμ.comp_subtype_ofIsClosed
                hN).levelSubMulAction 0 → M) z).toLinearMap := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  intro hfree hn₁
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := d.contMDiffSMul (I'' := 𝓘(ℝ, Fin n₁ → ℝ))
    (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
  have hsmul := hμ.coe_smul_subtypeLevelMulAction_subgroup hN
  intro z
  have hemb := (hμ.comp_subtype_ofIsClosed hN).isSmoothEmbedding_coe_levelSubMulAction hreg hn₁
  have hinj := hemb.isImmersion.mfderiv_injective (by simp) z
  -- The differential of the inclusion carries `ξ · z` in the level to `ξ · z` in `M`.
  have hξ (ξ : GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) N) :
      mfderiv 𝓘(ℝ, Fin n₁ → ℝ) I' (Subtype.val : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
          0 → M) z
          (fundamentalVectorField 𝓘(ℝ, Fin n₁ → ℝ) ξ z) =
        fundamentalVectorField I' ξ (z : M) :=
    mfderiv_fundamentalVectorField_of_map_smul (hemb.contMDiff.mdifferentiableAt (by simp))
      ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule)) (G := N) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
        (n := ∞) z).mdifferentiableAt (by simp))
      (fun n ↦ hsmul n z) ξ
  -- The kernel of `dπ₁` is the orbit tangent space `𝔫 · z` of `N` acting on the level.
  rw [Subgroup.ker_mfderiv_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ)) hN z,
    lieAnnihilator_zero, LieSubalgebra.top_toSubmodule, Submodule.map_top,
    ← InfinitesimalAction.orbitTangent_eq_range]
  ext v
  simp only [Submodule.mem_comap, InfinitesimalAction.mem_orbitTangent_iff,
    InfinitesimalAction.fundamental_apply]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨ξ, (hξ ξ).symm⟩
  · rintro ⟨ξ, hv⟩
    exact ⟨ξ, hinj ((hξ ξ).trans hv)⟩

/-- *The first-stage reduced space.* Let {lean}`G` act properly on $`(M, \sigma)` with
coadjoint-equivariant moment map {lean}`μ`, let the closed normal subgroup {lean}`N` act by
symplectomorphisms, and let it act freely on the level $`\mu_N^{-1}(0)` of the restricted moment map
$`\mu_N = \mu \circ d\iota`, which is then a regular level. Then the orbit space
$`\mu_N^{-1}(0) / N` carries a unique symplectic form $`\eta_1` with
$`\pi_1^* \eta_1 = i_1^* \sigma`, for the orbit projection $`\pi_1` and the inclusion
$`i_1 : \mu_N^{-1}(0) \to M`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσN : ∀ k : N, SmoothForm.mpullback (fun x : M ↦ (k : G) • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (k : G)) σ = σ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    ∀ (hfree : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
            hσ.isNondegenerate hfree) hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
            hσ.isNondegenerate hfree) hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
            hσ.isNondegenerate hfree) hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      ∃! η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := I) N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N
              ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)),
        η₁.IsSymplectic ∧
          SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed
              hN).levelSubMulAction 0))) (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed
                  (I := I)
            (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
                0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
                hN).isSmoothEmbedding_coe_levelSubMulAction
              ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
                  hσ.isNondegenerate hfree) hn₁).contMDiff σ := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  intro hfree hn₁
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ.isNondegenerate hfree
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := d.contMDiffSMul (I'' := 𝓘(ℝ, Fin n₁ → ℝ))
    (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
  have hfib := hμ.quotientMk_eq_quotientMk_iff_subtypeLevel hN
  have hsmul := hμ.coe_smul_subtypeLevelMulAction_subgroup hN
  -- `N` acts on the level through itself, so the abstract `φ : N → N` is the identity.
  exact (hμ.comp_subtype_ofIsClosed hN).existsUnique_isSymplectic_mpullback_eq_mpullback hσ hσN
    ((hμ.comp_subtype_ofIsClosed hN).isSmoothEmbedding_coe_levelSubMulAction hreg hn₁).contMDiff
    (fun z ↦ (hμ.comp_subtype_ofIsClosed hN).mem_levelSubMulAction.1 z.property)
    ((hμ.comp_subtype_ofIsClosed hN).range_mfderiv_coe_levelSubMulAction hreg hn₁)
    (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
      (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN)
    Quotient.mk_surjective
    (hμ.ker_mfderiv_quotientMk_subtypeLevel hN hσ.isNondegenerate hfree hn₁)
    (fun k : N ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule)) k)
    (fun k z ↦ (hfib (k • z) z).2 ⟨k, (hsmul k z).symm⟩)
    (fun z z' h ↦ (hfib z' z).1 h.symm |>.imp fun k hk ↦ Subtype.ext ((hsmul k z).trans hk))
    (id : N → N) hsmul

/-! ### The residual moment map -/

omit [I'.Boundaryless] in
/-- *The first-stage projection is equivariant* for the residual action: it intertwines the action
of {lean}`G` on the level $`\mu_N^{-1}(0)` with the action of $`G / N` on $`\mu_N^{-1}(0) / N`, so
$`[g \cdot z] = [g] \cdot [z]`. -/
theorem quotientMk_eq_smul_quotientMk_subtypeLevel (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ∀ (g : G) (z z' : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0), (z' : M) = g • (z : M) →
      (Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
          0))) z' = QuotientGroup.mk' N g • (Quotient.mk (MulAction.orbitRel N
              ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))) z := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := hμ.subtypeLevelMulAction hN
  intro g z z' h
  rw [show z' = g • z from Subtype.ext (h.trans (hμ.coe_smul_subtypeLevelMulAction hN g z).symm)]
  exact (MulAction.orbitRel.Quotient.mk_smul_mk N g z).symm

omit [I'.Boundaryless] in
/-- *The residual action is proper.* If {lean}`G` acts properly on {lean}`M`, then the quotient
group $`G / N` acts properly on the orbit space $`\mu_N^{-1}(0) / N` of the first-stage level, by
$`[g] \cdot [z] = [g \cdot z]`. The level is closed in the locally compact manifold {lean}`M`, so
this is an instance of {name}`MulAction.orbitRel.Quotient.properSMul_quotientGroup`; neither
regularity of the level nor freeness of any action is needed. -/
theorem properSMul_quotientGroup_subtypeLevel [ProperSMul G M] (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ProperSMul (G ⧸ N)
      (MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := hμ.subtypeLevelMulAction hN
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I'
  have hclosed : IsClosed ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0 : Set M) := by
    rw [coe_levelSubMulAction]
    exact (hμ.comp_subtype_ofIsClosed hN).isClosed_preimage_singleton 0
  have : WeaklyLocallyCompactSpace ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
    hclosed.weaklyLocallyCompactSpace
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (N : Set G) := hN
  infer_instance

omit [I'.Boundaryless] in
/-- *Stabilizers of the residual action.* An element of $`G / N` fixes the class $`[z]` of a point
{lean}`z` of the first-stage level $`\mu_N^{-1}(0)` exactly when it is the image of an element of
{lean}`G` fixing {lean}`z` in {lean}`M`. In particular $`G / N` acts freely at $`[z]` when {lean}`G`
acts freely at {lean}`z`. -/
theorem stabilizer_quotientGroup_quotientMk_subtypeLevel (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := hμ.subtypeLevelMulAction hN
    ∀ z : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0,
      MulAction.stabilizer (G ⧸ N) (Quotient.mk (MulAction.orbitRel N
          ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) z) =
        (MulAction.stabilizer G (z : M)).map (QuotientGroup.mk' N) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := hμ.subtypeLevelMulAction hN
  intro z
  rw [← Quotient.mk''_eq_mk, Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk]
  congr 1
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
    hμ.coe_smul_subtypeLevelMulAction hN]

/-- *The residual moment map.* In the setting of
{name}`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel`, the
quotient Lie group $`G / N` acts smoothly on the first-stage space $`\mu_N^{-1}(0) / N` by
$`[g] \cdot [z] = [g \cdot z]` ({name}`Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed`). For
every two-form {lean}`η₁` on $`\mu_N^{-1}(0) / N` with $`\pi_1^* \eta_1 = i_1^* \sigma`, such as the
first-stage reduced form, there is a unique map
$`\mu_1 : \mu_N^{-1}(0) / N \to \operatorname{Lie}(G / N)^*` with $`\mu_1([z]) \circ d\pi = \mu(z)`
for every $`z`, where $`d\pi` is the differential at the identity of the projection
$`\pi : G \to G / N`, and it is a coadjoint-equivariant moment map of the action of $`G / N` on
$`(\mu_N^{-1}(0) / N, \eta_1)`. -/
theorem existsUnique_comp_groupLieAlgebraMap_mk'_eq_and_isEquivariantMomentMap [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      ∀ η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed
              hN).levelSubMulAction 0)),
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed
            hN).levelSubMulAction 0))) (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
          (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
              0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
                hN).isSmoothEmbedding_coe_levelSubMulAction
              ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
                  hσ hfree) hn₁).contMDiff σ →
          ∃! μ₁ : (MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
              0)) → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)),
            (∀ z, (μ₁ ((Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed
                hN).levelSubMulAction 0))) z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
                    𝓘(ℝ, Subgroup.QuotientModelSpace I
                        N)).toLinearMap = μ z) ∧ η₁.IsEquivariantMomentMap μ₁ := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  intro hfree hn₁
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  intro η₁ hη₁
  exact hμ.existsUnique_comp_groupLieAlgebraMap_eq_and_isEquivariantMomentMap
    (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)
    (QuotientGroup.mk'_surjective N) (Subgroup.surjective_groupLieAlgebraMap_mk' hN)
    (QuotientGroup.mk'_comp_subtype N) (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le hreg hn₁
    Quotient.mk_surjective (fun z z' ↦ (hμ.quotientMk_eq_quotientMk_iff_subtypeLevel hN z z').1)
    (hμ.quotientMk_eq_smul_quotientMk_subtypeLevel hN)
    (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
      (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN) hη₁

/-! ### Freeness and regularity in stages -/

omit [I'.Boundaryless] in
/-- *Freeness in stages gives freeness at zero.* Let {lean}`N` act freely at the points of the level
$`\mu_N^{-1}(0)` of the restricted moment map, and let {lean}`μ₁` be a map on $`\mu_N^{-1}(0) / N`
with $`\mu_1([z]) \circ d\pi = \mu(z)`, such as the residual moment map, where $`d\pi` is the
differential at the identity of $`\pi : G \to G / N`. If $`G / N` acts freely at the points of
$`\mu_1^{-1}(0)`, then {lean}`G` acts freely at the points of $`\mu^{-1}(0)`. -/
theorem stabilizer_eq_bot_of_stabilizer_quotient_eq_bot (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    letI := hμ.subtypeLevelMulAction hN
    ∀ (_ : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      {μ₁ : MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) →
        Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N))},
      (∀ z, (μ₁ (Quotient.mk _ z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
          𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ z) →
      (∀ y, μ₁ y = 0 → MulAction.stabilizer (G ⧸ N) y = ⊥) →
      ∀ x, μ x = 0 → MulAction.stabilizer G x = ⊥ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  let _ := hμ.subtypeLevelMulAction hN
  intro hfree μ₁ hμ₁ hfree₂ x hx
  -- `x` lies in the first-stage level, where its class has `μ₁ [x] = 0`, as `dπ` is onto.
  let z : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0 :=
    ⟨x, (hμ.comp_subtype_ofIsClosed hN).mem_levelSubMulAction.2 (by rw [hx, LinearMap.zero_comp])⟩
  have hz : μ₁ (Quotient.mk _ z) = 0 := by
    refine LinearMap.ext fun ζ ↦ ?_
    obtain ⟨ξ, rfl⟩ := Subgroup.surjective_groupLieAlgebraMap_mk' (I := I) hN ζ
    have := LinearMap.congr_fun (hμ₁ z) ξ
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at this
    rw [this, hx, LinearMap.zero_apply, LinearMap.zero_apply]
  -- `N` acts freely at `z`, so `G` does by freeness in stages.
  have hNz : MulAction.stabilizer N z = ⊥ := by
    refine eq_bot_iff.2 fun k hk ↦ ?_
    rw [← hfree x ((hμ.comp_subtype_ofIsClosed hN).mem_levelSubMulAction.1 z.property),
      MulAction.mem_stabilizer_iff, Subgroup.smul_def]
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def] at hk
    exact (hμ.coe_smul_subtypeLevelMulAction hN k z).symm.trans (congrArg Subtype.val hk)
  have hGz := MulAction.orbitRel.Quotient.stabilizer_eq_bot_of_stabilizer_mk_eq_bot hNz
    (hfree₂ _ hz)
  refine eq_bot_iff.2 fun g hg ↦ ?_
  rw [← hGz, MulAction.mem_stabilizer_iff]
  exact Subtype.ext ((hμ.coe_smul_subtypeLevelMulAction hN g z).trans hg)

omit [I'.Boundaryless] in
/-- *Freeness at zero gives freeness of the residual action.* Let {lean}`μ₁` be a map on
$`\mu_N^{-1}(0) / N` with $`\mu_1([z]) \circ d\pi = \mu(z)`, such as the residual moment map, where
$`d\pi` is the differential at the identity of $`\pi : G \to G / N`. If {lean}`G` acts freely at the
points of $`\mu^{-1}(0)`, then $`G / N` acts freely at the points of $`\mu_1^{-1}(0)`. The freeness
of {lean}`N` is not needed. -/
theorem stabilizer_quotient_eq_bot_of_stabilizer_eq_bot (hμ : σ.IsEquivariantMomentMap μ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    letI := hμ.subtypeLevelMulAction hN
    ∀ {μ₁ : MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) →
        Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N))},
      (∀ z, (μ₁ (Quotient.mk _ z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
          𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ z) →
      (∀ x, μ x = 0 → MulAction.stabilizer G x = ⊥) →
      ∀ y, μ₁ y = 0 → MulAction.stabilizer (G ⧸ N) y = ⊥ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  let _ := hμ.subtypeLevelMulAction hN
  intro μ₁ hμ₁ hfree y hy
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
  have hz : μ z = 0 := by rw [← hμ₁ z, hy, LinearMap.zero_comp]
  -- `G` acts freely at `z`, so `G ⧸ N` acts freely at its orbit.
  refine MulAction.orbitRel.Quotient.stabilizer_mk_eq_bot_of_stabilizer_eq_bot
    (eq_bot_iff.2 fun g hg ↦ ?_)
  rw [← hfree z hz, MulAction.mem_stabilizer_iff, ← hμ.coe_smul_subtypeLevelMulAction hN,
    MulAction.mem_stabilizer_iff.1 hg]

/-- *Regularity in stages.* In the setting of
{name}`IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_mk'_eq_and_isEquivariantMomentMap`,
let {lean}`μ₁` be a coadjoint-equivariant moment map of the action of $`G / N` on the first-stage
space $`\mu_N^{-1}(0) / N` with $`\mu_1([z]) \circ d\pi = \mu(z)`, such as the residual moment map,
where $`d\pi` is the differential at the identity of $`\pi : G \to G / N`. Then $`0` is a regular
value of {lean}`μ` exactly when it is a regular value of {lean}`μ₁`. -/
theorem forall_differential_surjective_iff_quotient_subtypeLevel [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      ∀ {η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := I) N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N
              ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))}
        {μ₁ : MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) →
          Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N))}
        (h₁ : η₁.IsEquivariantMomentMap μ₁),
        (∀ z, (μ₁ (Quotient.mk _ z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
            𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ z) →
        ((∀ x, μ x = 0 → Surjective (hμ.differential x)) ↔
          ∀ y, μ₁ y = 0 → Surjective (h₁.differential y)) := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  intro hfree hn₁
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  intro η₁ μ₁ h₁ hμ₁
  -- The orbit projection `π₁` is a smooth submersion out of the first-stage level.
  have hπ₁ := Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have hι : MDifferentiableAt _ I (N.subtype : N → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  refine ⟨fun hreg ↦ hμ.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one hι
    (fun _ _ ↦ rfl) (QuotientGroup.mk'_comp_subtype N)
    (Subgroup.surjective_groupLieAlgebraMap_mk' hN) hreg₁ hn₁ hreg h₁ Quotient.mk_surjective hμ₁
    (hπ₁.contMDiff.mdifferentiable (by simp)),
    fun hreg₂ ↦ hμ.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι
      (fun _ _ ↦ rfl) (Subgroup.surjective_groupLieAlgebraMap_mk' hN)
      (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁⟩

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
