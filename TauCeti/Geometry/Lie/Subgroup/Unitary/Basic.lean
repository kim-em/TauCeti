/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Unitary
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Star.Unitary
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Topology.Algebra.Star.RealModule
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary group as an embedded Lie subgroup, and its Lie algebra

For a finite-dimensional real normed star algebra $`R`, the unitary elements of $`R^x` form a closed
subgroup $`\operatorname{unitarySubgroup}(R^x)` of the Lie group $`R^x`. This file computes the Lie
algebra that {name}`TauCeti.Lie.lieSubalgebraOfSubgroup` assigns to it: in the canonical algebra
coordinates of {name}`TauCeti.Lie.unitsLieAlgebraLieEquiv` it is $`\operatorname{skewAdjoint}(R)`,
the elements with {forward_lean}`star x = -x`. The same closedness makes the unitary group an
embedded Lie subgroup of $`R^x` by the closed-subgroup theorem, so it is a Lie group in its own
right; that is recorded here too.

Two inputs meet here: the characterization of the exponential lines that stay unitary,
{name}`TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint`, and the algebra-coordinate form of
the Lie algebra of a closed subgroup of units,
{name}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff`, whose closedness
hypothesis is supplied by {name}`TauCeti.isClosed_unitarySubgroup_units`.

Specialized to {forward_lean}`R = Matrix n n 𝕜` with $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`
this is the classical statement that the Lie algebra of the unitary matrix group is the
skew-Hermitian matrices, $`A^{\mathsf{H}} = -A`: over $`\mathbb{C}` the unitary Lie algebra
$`\mathfrak{u} n`, and over $`\mathbb{R}`, where the conjugate transpose is the transpose, the
orthogonal Lie algebra $`\mathfrak{so}(n, \mathbb{R})`. The subgroup appearing there,
$`\operatorname{unitarySubgroup}(\operatorname{Matrix}(n, n, \mathbb{k})^\times)`, is the preimage
of Mathlib's {name}`Matrix.unitaryGroup` (for index type $`n` and scalars $`\mathbb{k}`), which is
$`\operatorname{unitary}(\operatorname{Matrix}(n, n, \mathbb{k}))`, under the coercion
{name}`Units.val`; that is Mathlib's {name}`Units.unitary_eq`. Unlike the symplectic and special
orthogonal computations, which are matrix-level from the start, nothing here is special to matrices,
so the general algebra is the natural altitude and the matrix groups are read off from it.

Over $`\mathbb{R}` this meets {module -checked}`TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal`
without overlapping it: that file computes the Lie algebra of the _special_ orthogonal carrier cut
out by a quadratic form, this one the Lie algebra of the full orthogonal group
$`\operatorname{unitarySubgroup}(\operatorname{Matrix}(n, n, \mathbb{R})^\times)`. The two subgroups
differ, and their Lie algebras agree because the special orthogonal group is open in the orthogonal
one, so the two have the same exponential lines through $`1`.

The _special_ unitary group needs $`\det(\exp(A)) = \exp(\operatorname{trace}(A))` to cut it out of
the unitary group, and is not treated here.

## Main results

* {forward}`TauCeti.Lie.matrixUnitaryEmbeddedLieSubgroupData`: the native matrix unitary subgroup
  data.
* {forward}`TauCeti.Lie.matrixUnitaryChartedSpace`, {forward}`TauCeti.Lie.matrixUnitaryLieGroup`:
  its native closed-subgroup charts and real Lie-group structure for arbitrary finite matrix
  indices.

* {forward}`TauCeti.Lie.forall_lieExp_mem_unitarySubgroup_iff_mem_skewAdjoint`: in algebra
  coordinates, the abstract exponential line of $`x` stays unitary exactly when $`x` is
  skew-adjoint.
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint`:
  *the Lie algebra of the unitary group is the skew-adjoint elements.*
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg`:
  the matrix form, with the skew-adjointness spelled out as $`A^{\mathsf{H}} = -A`.
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_so`: over
  $`\mathbb{R}` the unitary matrix group is the orthogonal group, and its Lie algebra is Mathlib's
  {name (full := LieAlgebra.Orthogonal.so)}`so`.
* {forward}`TauCeti.Lie.isEmbeddedLieSubgroup_unitarySubgroup`: the unitary group is an embedded Lie
  subgroup of the units, so a Lie group in its own right.
-/

public section

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [StarRing R]
  [ContinuousStar R]

/-- In the canonical algebra coordinates of the Lie algebra of $`R^x`, an element generates a
one-parameter subgroup of unitaries exactly when it is skew-adjoint. -/
-- Normalize the whole exponential-line predicate before subgroup membership expands.
@[simp↓]
theorem forall_lieExp_mem_unitarySubgroup_iff_mem_skewAdjoint (x : R) :
    (∀ t : ℝ, lieExp ((unitsLieAlgebraLieEquiv (R := R)).symm (t • x)) ∈
        unitarySubgroup Rˣ) ↔ x ∈ skewAdjoint R := by
  -- A continuous additive involution is real-linear, so `star` is automatically `ℝ`-semilinear.
  have : StarModule ℝ R := ContinuousStar.starModule_real
  rw [forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff,
    ← forall_exp_smul_mem_unitary_iff_mem_skewAdjoint]
  simp only [mem_unitarySubgroup_iff, Units.unitary_eq, Submonoid.mem_comap,
    Units.coeHom_apply, TauCeti.expUnit_coe]

/-- *The Lie algebra of the unitary group is the skew-adjoint elements.*  An element of a
finite-dimensional real normed star algebra belongs to the Lie algebra of the closed subgroup of
unitary units exactly when {lean}`star x = -x`. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint (x : R) :
    (unitsLieAlgebraLieEquiv (R := R)).symm x ∈
        lieSubalgebraOfSubgroup (unitarySubgroup Rˣ) ↔ x ∈ skewAdjoint R :=
  -- Membership in the Lie algebra is the exponential line of `x` staying unitary, which is the
  -- previous theorem once the line is read in algebra coordinates.
  (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        (isClosed_unitarySubgroup_units R) x).trans
    ((forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff _ x).symm.trans
      (forall_lieExp_mem_unitarySubgroup_iff_mem_skewAdjoint x))

/-- *The unitary group is an embedded Lie subgroup of the units.* Being a closed subgroup of the Lie
group $`R^x`, it is a Lie group for its subspace topology. Specialized to
{forward_lean}`R = Matrix n n 𝕜` this is the unitary matrix group, and over $`\mathbb{R}` the
orthogonal matrix group. -/
theorem isEmbeddedLieSubgroup_unitarySubgroup :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, R)) (unitarySubgroup Rˣ) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_unitarySubgroup_units R)

end Algebra

section Matrix

-- Select the matrix topology underlying the operator norm used for the general linear Lie group,
-- together with continuity of the conjugate transpose for it.
-- Use the normed scalar instance's seminormed parent consistently in native matrix models.
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- *The Lie algebra of the unitary matrix group is the skew-Hermitian matrices.* Over $`\mathbb{C}`
this is $`\mathfrak{u} n`; over $`\mathbb{R}`, where the conjugate transpose is the transpose, it is
the orthogonal Lie algebra. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg
    (A : Matrix n n 𝕜) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm A ∈
        lieSubalgebraOfSubgroup (unitarySubgroup (Matrix n n 𝕜)ˣ) ↔ Aᴴ = -A := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint,
    skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]

/-- The real unitary matrix Lie algebra is Mathlib's orthogonal Lie algebra: over $`\mathbb{R}` the
conjugate transpose is the transpose, so skew-Hermitian is skew-symmetric. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_so (A : Matrix n n ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (unitarySubgroup (Matrix n n ℝ)ˣ) ↔
      A ∈ LieAlgebra.Orthogonal.so n ℝ :=
  (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint A).trans
    (Matrix.mem_so_iff_mem_skewAdjoint A).symm

/-- The native closed-subgroup data of the unitary matrix group. -/
def matrixUnitaryEmbeddedLieSubgroupData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix n n 𝕜) (unitarySubgroup (GL n 𝕜))
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
      (unitarySubgroup (GL n 𝕜))).toSubmodule :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix n n 𝕜))
    (TauCeti.isClosed_unitarySubgroup_units (Matrix n n 𝕜))

variable (n 𝕜) in
/-- The closed-subgroup charts on the unitary subgroup of {lean}`GL n 𝕜`, over $`\mathbb{R}`. -/
instance matrixUnitaryChartedSpace :
    ChartedSpace (lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n 𝕜)) (unitarySubgroup (GL n 𝕜))).toSubmodule
      (unitarySubgroup (GL n 𝕜)) :=
  (matrixUnitaryEmbeddedLieSubgroupData (n := n) (𝕜 := 𝕜)).chartedSpace

variable (n 𝕜) in
/-- The real Lie-group structure on the unitary subgroup of {lean}`GL n 𝕜`. -/
instance matrixUnitaryLieGroup :
    LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n 𝕜)) (unitarySubgroup (GL n 𝕜))).toSubmodule) ∞
      (unitarySubgroup (GL n 𝕜)) :=
  (matrixUnitaryEmbeddedLieSubgroupData (n := n) (𝕜 := 𝕜)).lieGroup

end Matrix

end TauCeti.Lie
