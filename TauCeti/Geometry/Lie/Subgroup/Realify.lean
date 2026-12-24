/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Subgroup.CompactSymplectic
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Analysis.Matrix.Exponential.Realify
import TauCeti.Geometry.Lie.Exponential.OneParameter
import scripts.DocRoles

set_option doc.verso true

/-!
# Realification as an embedding of Lie groups

Realification $`\operatorname{realify}(n, \mathbb{k})`, a monoid homomorphism from
$`\operatorname{GL} n \mathbb{k}` to $`\operatorname{GL} (n \oplus n) \mathbb{R}`, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, is a closed embedding of topological groups, so its
image $`C = \operatorname{range}(\operatorname{realify}(n, \mathbb{k}))` is a closed subgroup of the
real Lie group $`\operatorname{GL} (n \oplus n) \mathbb{R}`. By the closed-subgroup theorem it is an
embedded Lie subgroup, a real Lie group modelled on its Lie algebra. This file computes that Lie
algebra and identifies the resulting Lie group with $`\operatorname{GL} n \mathbb{k}`, and likewise
identifies $`U(n)` with the compact group $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)` of
orthogonal symplectic matrices.

* *The Lie algebra.* In the canonical matrix coordinates of the general linear Lie algebra, the Lie
  algebra of $`C` is the set of realified matrices {name}`Matrix.realify` of $`X`,
  $`X \in \operatorname{Matrix}(n, n, \mathbb{k})`
  ({forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff`).
  Realification commutes with the exponential ({name}`Matrix.exp_realify`), so the exponential line
  of $`\operatorname{realify}(X)` stays in $`C`; conversely the velocity at $`0` of an exponential
  line inside $`C` lies in the closed subspace of realified matrices. For $`\mathbb{k} = \mathbb{C}`
  the realified matrices are those commuting with the canonical complex structure $`J`
  ({name}`Matrix.commute_J_iff_exists_realify_eq`), so the Lie algebra of the realified
  $`\operatorname{GL}(n, \mathbb{C})` is the commutant of $`J`
  ({forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff_commute`).
* *The Lie groups.* {forward}`TauCeti.Lie.realifyRangeChartedSpace` and
  {forward}`TauCeti.Lie.realifyRangeLieGroup` are the closed-subgroup charts and Lie group structure
  of $`C`. Realification is then a diffeomorphism of Lie groups from
  $`\operatorname{GL} n \mathbb{k}` onto $`C`, for this or any other Lie group structure on $`C`
  with its subspace topology ({forward}`Matrix.GeneralLinearGroup.realifyDiffeomorph`): it is the
  topological group isomorphism {name}`Matrix.GeneralLinearGroup.realifyEquivRange`, which is smooth
  in both directions by automatic smoothness of continuous homomorphisms of Lie groups
  ({name}`ContinuousMulEquiv.toDiffeomorph`). In the same way the topological group isomorphism
  {name}`Matrix.unitarySubgroupEquivSymplecticInfOrthogonal` gives a diffeomorphism of Lie groups
  from the unitary subgroup of $`\operatorname{GL} n \mathbb{C}`, with its closed-subgroup
  structure, onto $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)` with any Lie group structure, such
  as its closed-subgroup one ({forward}`Matrix.unitarySubgroupDiffeomorphSymplecticInfOrthogonal`).

The general linear Lie groups carry the topology of the $`L^\infty` operator norm. To state or use
these results, {lit}`open scoped Matrix.Norms.Operator` and enable
{lit}`attribute [local instance] Matrix.linftyOpTopologicalSpace`; that topology is the entrywise
one ({name}`Matrix.linftyOpTopologicalSpace_eq`).

## Main declarations

* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff`:
  the Lie algebra of the realified $`\operatorname{GL} n \mathbb{k}` is the realified matrices.
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff_commute`:
  the Lie algebra of the realified $`\operatorname{GL}(n, \mathbb{C})` is the commutant of $`J`.
* {forward}`TauCeti.Lie.realifyRangeEmbeddedData`: the closed-subgroup data of the realified
  $`\operatorname{GL} n \mathbb{k}`, with
  {forward}`TauCeti.Lie.isEmbeddedLieSubgroup_range_realify`.
* {forward}`TauCeti.Lie.realifyRangeChartedSpace`, {forward}`TauCeti.Lie.realifyRangeLieGroup`: its
  charts and real Lie group structure.
* {forward}`Matrix.GeneralLinearGroup.realifyDiffeomorph`: realification as a diffeomorphism of Lie
  groups from $`\operatorname{GL} n \mathbb{k}` onto its image.
* {forward}`Matrix.unitarySubgroupDiffeomorphSymplecticInfOrthogonal`: realification as a
  diffeomorphism of Lie groups from $`U(n)` onto $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Section 3.3 (the Lie algebra of a matrix Lie group).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford University
  Press, 2017, Section 2.2 (complex linear maps as the real maps commuting with $`J`, and
  $`U(n) = \operatorname{Sp}(2n) \cap O(2n)`).
-/

public section

open Manifold Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

-- Select the matrix topology underlying the operator norm used for the general linear Lie group.
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- *The Lie algebra of the realified {lean}`GL n 𝕜` is the realified matrices.* In the canonical
matrix coordinates of the general linear Lie algebra of {lean}`GL (n ⊕ n) ℝ`, a matrix belongs to
the Lie algebra of the image of realification exactly when it is the realification of a matrix. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff
    (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (n ⊕ n) (n ⊕ n) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (GeneralLinearGroup.realify n 𝕜).range ↔
      ∃ B : Matrix n n 𝕜, B.realify = A := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (GeneralLinearGroup.isClosed_range_realify n 𝕜)]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The realified matrices form a closed subspace containing the whole exponential line.
    have hA : A ∈ LinearMap.range (realifyLinearMap n n 𝕜) :=
      TauCeti.mem_of_forall_exp_smul_mem (Submodule.isClosed_of_finiteDimensional _) fun t ↦ by
        obtain ⟨B, hB⟩ := h t
        exact ⟨B, by rw [realifyLinearMap_apply, ← GeneralLinearGroup.coe_realify, hB,
          TauCeti.expUnit_coe]⟩
    obtain ⟨B, rfl⟩ := hA
    exact ⟨B, (realifyLinearMap_apply B).symm⟩
  · rintro ⟨B, rfl⟩ t
    refine ⟨(Matrix.isUnit_exp (t • B)).unit, Units.ext ?_⟩
    rw [GeneralLinearGroup.coe_realify, IsUnit.unit_spec, TauCeti.expUnit_coe, ← realify_smul]
    exact (exp_realify (t • B)).symm

/-- *The Lie algebra of the realified $`\operatorname{GL}(n, \mathbb{C})` is the commutant of
{name}`J`.* In the canonical matrix coordinates of the general linear Lie algebra of
{lean}`GL (n ⊕ n) ℝ`, a matrix belongs to the Lie algebra of the realified
$`\operatorname{GL}(n, \mathbb{C})` exactly when it commutes with the canonical complex structure
{name}`J`. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff_commute
    (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (n ⊕ n) (n ⊕ n) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (GeneralLinearGroup.realify n ℂ).range ↔
      Commute (J n ℝ) A := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_realify_iff,
    commute_J_iff_exists_realify_eq]

variable (n 𝕜)

/-- The model of the realified {lean}`GL n 𝕜`: its Lie algebra as a closed subgroup of
{lean}`GL (n ⊕ n) ℝ`. -/
abbrev RealifyRangeModel :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ))
    (GeneralLinearGroup.realify n 𝕜).range).toSubmodule

/-- The closed-subgroup data of the realified {lean}`GL n 𝕜` inside {lean}`GL (n ⊕ n) ℝ`. -/
def realifyRangeEmbeddedData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ)
      (GeneralLinearGroup.realify n 𝕜).range (RealifyRangeModel n 𝕜) :=
  EmbeddedLieSubgroupData.ofIsClosed (GeneralLinearGroup.isClosed_range_realify n 𝕜)

/-- *The realified {lean}`GL n 𝕜` is an embedded Lie subgroup of {lean}`GL (n ⊕ n) ℝ`.* -/
theorem isEmbeddedLieSubgroup_range_realify :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ))
      (GeneralLinearGroup.realify n 𝕜).range :=
  isEmbeddedLieSubgroup_of_isClosed (GeneralLinearGroup.isClosed_range_realify n 𝕜)

/-- The closed-subgroup charts of the realified {lean}`GL n 𝕜`. -/
instance realifyRangeChartedSpace :
    ChartedSpace (RealifyRangeModel n 𝕜) (GeneralLinearGroup.realify n 𝕜).range :=
  (realifyRangeEmbeddedData n 𝕜).chartedSpace

/-- The real Lie group structure of the realified {lean}`GL n 𝕜` in its closed-subgroup charts. -/
instance realifyRangeLieGroup :
    LieGroup 𝓘(ℝ, RealifyRangeModel n 𝕜) ∞ (GeneralLinearGroup.realify n 𝕜).range :=
  (realifyRangeEmbeddedData n 𝕜).lieGroup

end TauCeti.Lie

namespace Matrix

open TauCeti TauCeti.Lie

-- Select the matrix topologies underlying the operator norms used for the general linear Lie
-- groups, which are definitionally the entrywise topologies (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace GeneralLinearGroup

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H (realify n 𝕜).range] [LieGroup I ∞ (realify n 𝕜).range]

/-- *Realification is a diffeomorphism of Lie groups* from {lean}`GL n 𝕜` onto its image in
{lean}`GL (n ⊕ n) ℝ`, for every Lie group structure on the image with its subspace topology, such as
the closed-subgroup structure {name}`TauCeti.Lie.realifyRangeLieGroup`. It is the topological group
isomorphism {name}`Matrix.GeneralLinearGroup.realifyEquivRange`, smooth in both directions because
continuous homomorphisms of Lie groups are smooth ({name}`ContinuousMulEquiv.toDiffeomorph`). -/
def realifyDiffeomorph : GL n 𝕜 ≃ₘ⟮𝓘(ℝ, Matrix n n 𝕜), I⟯ (realify n 𝕜).range :=
  -- The topologies of `realifyEquivRange` are the entrywise ones, which are definitionally the
  -- operator-norm topologies selected above (`Matrix.linftyOpTopologicalSpace_eq`).
  let e : GL n 𝕜 ≃ₜ* (realify n 𝕜).range := realifyEquivRange n 𝕜
  e.toDiffeomorph _ _

@[simp]
theorem realifyDiffeomorph_apply (A : GL n 𝕜) :
    realifyDiffeomorph n 𝕜 I A = realifyEquivRange n 𝕜 A :=
  congrFun (ContinuousMulEquiv.coe_toDiffeomorph _) A

@[simp]
theorem realifyDiffeomorph_symm_apply (M : (realify n 𝕜).range) :
    (realifyDiffeomorph n 𝕜 I).symm M = (realifyEquivRange n 𝕜).symm M :=
  congrFun (ContinuousMulEquiv.coe_toDiffeomorph_symm _) M

end GeneralLinearGroup

variable (n : Type*) [Fintype n] [DecidableEq n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ))]
  [LieGroup I ∞ ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ))]

/-- *Realification is a diffeomorphism of Lie groups from $`U(n)` onto
$`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`*, the unitary subgroup of {lean}`GL n ℂ` carrying
its closed-subgroup structure and the orthogonal symplectic matrices any Lie group structure with
their subspace topology, such as the closed-subgroup structure
{name}`TauCeti.Lie.compactSymplecticLieGroup`. It is the topological group isomorphism
{name}`Matrix.unitarySubgroupEquivSymplecticInfOrthogonal`, smooth in both directions because
continuous homomorphisms of Lie groups are smooth. -/
def unitarySubgroupDiffeomorphSymplecticInfOrthogonal :
    unitarySubgroup (GL n ℂ) ≃ₘ⟮𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℂ))
        (unitarySubgroup (GL n ℂ))).toSubmodule), I⟯
      ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ)) :=
  -- The topologies of `unitarySubgroupEquivSymplecticInfOrthogonal` are the entrywise ones.
  let e : unitarySubgroup (GL n ℂ) ≃ₜ* ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ)) :=
    unitarySubgroupEquivSymplecticInfOrthogonal
  e.toDiffeomorph _ _

/-- The diffeomorphism from $`U(n)` onto $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)` realifies
the unitary matrix. -/
@[simp]
theorem coe_unitarySubgroupDiffeomorphSymplecticInfOrthogonal_apply
    (U : unitarySubgroup (GL n ℂ)) :
    ((unitarySubgroupDiffeomorphSymplecticInfOrthogonal n I U : GL (n ⊕ n) ℝ) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) = ((U : GL n ℂ) : Matrix n n ℂ).realify := by
  have h : unitarySubgroupDiffeomorphSymplecticInfOrthogonal n I U =
      unitarySubgroupEquivSymplecticInfOrthogonal U :=
    congrFun (ContinuousMulEquiv.coe_toDiffeomorph _) U
  rw [h, unitarySubgroupEquivSymplecticInfOrthogonal_apply, GeneralLinearGroup.coe_realify]

/-- The inverse diffeomorphism from $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)` onto $`U(n)`
returns the unitary matrix whose realification is the given orthogonal symplectic matrix. -/
@[simp]
theorem realify_coe_unitarySubgroupDiffeomorphSymplecticInfOrthogonal_symm_apply
    (M : ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ))) :
    ((((unitarySubgroupDiffeomorphSymplecticInfOrthogonal n I).symm M :
        unitarySubgroup (GL n ℂ)) : GL n ℂ) : Matrix n n ℂ).realify =
      ((M : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  rw [← coe_unitarySubgroupDiffeomorphSymplecticInfOrthogonal_apply n I,
    Diffeomorph.apply_symm_apply]

end Matrix
