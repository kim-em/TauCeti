/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The special unitary group as a Lie group and its Lie algebra

The special unitary group sits inside the general linear group as {name}`TauCeti.GLSpecialUnitary`,
a subgroup of $`\operatorname{GL}(n, \Bbbk) = (\operatorname{Matrix}(n, n, \Bbbk))^\times`, which
over $`\mathbb{R}` or $`\mathbb{C}` (any {name}`RCLike` field) is a real Lie group. This file
computes the Lie algebra that {name}`TauCeti.Lie.lieSubalgebraOfSubgroup` assigns to it: in the
canonical matrix coordinates of the general linear Lie algebra it is $`\mathfrak{su}`, the
*skew-Hermitian matrices of trace zero*, $`A^{\mathsf{H}} = -A` and {tactic}`trace A = 0`.

Nothing analytic is new here. {name}`TauCeti.GLSpecialUnitary` is by construction the intersection
of the unitary subgroup with the kernel of the determinant, and the Lie algebra of an intersection
of closed subgroups is the intersection of the Lie algebras
({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_inf`), so the two conditions are read off one at a time
from statements already available: the unitary factor contributes $`A^{\mathsf{H}} = -A`
({name}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg`)
and the determinant factor contributes {tactic}`trace A = 0`
({name}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl`, the kernel
of the determinant being the image of the special linear group). Closedness of both factors is what
makes the decomposition an equality rather than only an inclusion.

Unlike the orthogonal, symplectic and special linear cases, the answer is *not* the membership
condition of a Mathlib Lie subalgebra: Mathlib has {name}`LieAlgebra.Orthogonal.so`,
{name}`LieAlgebra.Symplectic.sp` and {name}`LieAlgebra.SpecialLinear.sl`, but no special unitary
counterpart — $`\mathfrak{su}` is only a _real_ subalgebra of {forward_lean}`Matrix n n ℂ`, not a
complex one — so the statement is the explicit conjunction.

The trace condition is not redundant over $`\mathbb{C}`: a skew-Hermitian matrix has purely
imaginary trace, and for a nonempty index type $`i \cdot 1` is skew-Hermitian without being
trace-free. Over $`\mathbb{R}` it _is_ redundant, since a skew-symmetric matrix has trace equal to
its own negative, and there the special unitary group is Mathlib's special orthogonal group; that
degeneration is recorded below.

Being closed in $`\operatorname{GL} n \mathbb{k}`, the special unitary group is an embedded Lie
subgroup, and so a Lie group modelled on its Lie algebra; the last section records this structure.
As throughout this file, the Lie group $`\operatorname{GL} n \mathbb{k}` and the special unitary
group carry the topology of the operator norm on matrices, {name}`Matrix.linftyOpTopologicalSpace`,
which is not a global instance: the {name}`ChartedSpace`, {name}`LieGroup`, {name}`CompactSpace` and
{name}`SecondCountableTopology` instances below are only found where that topology is enabled as a
local instance, as in {module -checked}`TauCeti.RepresentationTheory.SU2.LieGroup`.

## Main results

* {forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_GLSpecialUnitary`: the Lie algebra of the special
  unitary group is the intersection of the Lie algebras of the unitary and special linear groups.
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff`: *the
  Lie algebra of the special unitary group is the trace-zero skew-Hermitian matrices.*
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff_mem_so`:
  over $`\mathbb{R}` it is Mathlib's orthogonal Lie algebra, the trace condition being automatic
  there.
* {forward}`TauCeti.Lie.isEmbeddedLieSubgroup_GLSpecialUnitary`: *the special unitary group is an
  embedded Lie subgroup* of the general linear group, hence a Lie group in its own right.

## Main definitions

* {forward}`TauCeti.GLSpecialUnitary.lieAlgebra`: the Lie algebra $`\mathfrak{su}(n)` of the special
  unitary group.
* {forward}`TauCeti.GLSpecialUnitary.embeddedLieSubgroupData`: the Lie group structure of the
  special unitary group, modelled on $`\mathfrak{su}(n)`, with its {name}`ChartedSpace` and
  {name}`LieGroup` instances, for the operator-norm topology
  {name}`Matrix.linftyOpTopologicalSpace`, enabled as a local instance.
-/

public section

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

-- Select the matrix topology underlying the operator norm used for the general linear Lie group,
-- together with continuity of the conjugate transpose for it.
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- *The Lie algebra of the special unitary group splits.*  It is the intersection of the Lie
algebra of the unitary group with the Lie algebra of the special linear group, because the special
unitary group is the intersection of those two subgroups and both of them are closed. -/
theorem lieSubalgebraOfSubgroup_GLSpecialUnitary :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
        (GLSpecialUnitary n 𝕜 : Subgroup (Matrix n n 𝕜)ˣ) =
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (unitarySubgroup (Matrix n n 𝕜)ˣ) ⊓
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
          ((Matrix.SpecialLinearGroup.toGL :
            Matrix.SpecialLinearGroup n 𝕜 →* GL n 𝕜).range : Subgroup (Matrix n n 𝕜)ˣ) := by
  rw [GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det,
    ← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  exact lieSubalgebraOfSubgroup_inf (isClosed_unitarySubgroup_units (Matrix n n 𝕜))
    isClosed_range_toGL

/-- *The Lie algebra of the special unitary group is $`\mathfrak{su}`.* A matrix is skew-Hermitian
with vanishing trace exactly when its inverse image under the canonical units Lie equivalence
belongs to the Lie subalgebra of the special unitary subgroup of the general linear group.

Over $`\mathbb{C}` both conditions are needed: for a nonempty index type $`i \cdot 1` is
skew-Hermitian, yet its exponential line consists of unitary matrices whose determinant is not
identically $`1`. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff (A : Matrix n n 𝕜) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm A ∈
        lieSubalgebraOfSubgroup (GLSpecialUnitary n 𝕜 : Subgroup (Matrix n n 𝕜)ˣ) ↔
      Aᴴ = -A ∧ A.trace = 0 := by
  rw [lieSubalgebraOfSubgroup_GLSpecialUnitary, LieSubalgebra.mem_inf,
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg,
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl,
    LieAlgebra.SpecialLinear.mem_sl_iff]

/-- The matrix coordinates of an element of the Lie algebra of the special unitary group are
trace-free, that is, they lie in the special linear Lie algebra {name}`LieAlgebra.SpecialLinear.sl`.
-/
theorem unitsLieAlgebraLieEquiv_coe_mem_sl
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
      (GLSpecialUnitary n 𝕜 : Subgroup (Matrix n n 𝕜)ˣ)) :
    unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜) (X : LeftInvariantDerivation _ _) ∈
      LieAlgebra.SpecialLinear.sl n 𝕜 := by
  have hX := X.property
  rw [← (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm_apply_apply X.val,
    unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff] at hX
  exact LieAlgebra.SpecialLinear.mem_sl_iff.2 hX.2

/-- Over $`\mathbb{R}` the special unitary group is Mathlib's special orthogonal group, and its Lie
algebra is the orthogonal Lie algebra {lean}`LieAlgebra.Orthogonal.so n ℝ`: the trace of a
skew-symmetric matrix is its own negative, so the determinant condition contributed nothing. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff_mem_so
    (A : Matrix n n ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (GLSpecialUnitary n ℝ : Subgroup (Matrix n n ℝ)ˣ) ↔
      A ∈ LieAlgebra.Orthogonal.so n ℝ := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff,
    LieAlgebra.Orthogonal.mem_so, Matrix.conjTranspose_eq_transpose_of_trivial,
    and_iff_left_iff_imp]
  intro hA
  -- Taking traces in `Aᵀ = -A` gives `trace A = -trace A`.
  have h := congrArg Matrix.trace hA
  rw [Matrix.trace_transpose, Matrix.trace_neg] at h
  linarith

/-- *The special unitary group is an embedded Lie subgroup of the general linear group.*  Being
a closed subgroup of the Lie group of units, the closed-subgroup theorem makes it a Lie group for
its subspace topology, with smooth inclusion of everywhere split differential. -/
theorem isEmbeddedLieSubgroup_GLSpecialUnitary :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
      (GLSpecialUnitary n 𝕜 : Subgroup (Matrix n n 𝕜)ˣ) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_GLSpecialUnitary n 𝕜)

end TauCeti.Lie

/-! ### The special unitary group as a Lie group -/

namespace TauCeti.GLSpecialUnitary

open Lie

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The Lie algebra $`\mathfrak{su}(n)` of the special unitary group: the Lie algebra of the special
unitary subgroup of the real Lie group {lean}`GL n 𝕜`. -/
abbrev lieAlgebra :
    LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix n n 𝕜) (Matrix n n 𝕜)ˣ) :=
  lieSubalgebraOfSubgroup (GLSpecialUnitary n 𝕜 : Subgroup (Matrix n n 𝕜)ˣ)

/-- *The special unitary group is a Lie group.* The structure of embedded Lie subgroup of
{lean}`GL n 𝕜` that the closed-subgroup theorem gives the closed subgroup
{lean}`TauCeti.GLSpecialUnitary n 𝕜`, with model space its Lie algebra. Here {lean}`GL n 𝕜` and its
subgroup carry the operator-norm topology {name}`Matrix.linftyOpTopologicalSpace`, which is not a
global instance: the {name}`ChartedSpace` and {name}`LieGroup` instances built from this structure
are only found where that topology is enabled as a local instance. -/
def embeddedLieSubgroupData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix n n 𝕜) (GLSpecialUnitary n 𝕜)
      (lieAlgebra n 𝕜).toSubmodule :=
  EmbeddedLieSubgroupData.ofIsClosed (isClosed_GLSpecialUnitary n 𝕜)

/-- The charts of the special unitary group from its embedded Lie subgroup structure. -/
instance instChartedSpace :
    ChartedSpace (lieAlgebra n 𝕜).toSubmodule (GLSpecialUnitary n 𝕜) :=
  (embeddedLieSubgroupData n 𝕜).chartedSpace

/-- The special unitary group is a Lie group, modelled on its Lie algebra. -/
instance instLieGroup :
    LieGroup 𝓘(ℝ, (lieAlgebra n 𝕜).toSubmodule) ∞ (GLSpecialUnitary n 𝕜) :=
  (embeddedLieSubgroupData n 𝕜).lieGroup

/-! The topological instances of {name}`TauCeti.GLSpecialUnitary`, stated for the entrywise topology
of matrices, restated for the operator-norm topology. The two topologies agree by definition
({name}`Matrix.linftyOpTopologicalSpace_eq`), but not up to instance reducibility, so instance
search does not transfer them. -/

/-- The special unitary group is compact, for the operator-norm topology. -/
instance instCompactSpaceOperatorNorm : CompactSpace (GLSpecialUnitary n 𝕜) :=
  GLSpecialUnitary.instCompactSpace

/-- The special unitary group is second countable, for the operator-norm topology. -/
instance instSecondCountableTopologyOperatorNorm :
    SecondCountableTopology (GLSpecialUnitary n 𝕜) :=
  GLSpecialUnitary.instSecondCountableTopology

end TauCeti.GLSpecialUnitary
