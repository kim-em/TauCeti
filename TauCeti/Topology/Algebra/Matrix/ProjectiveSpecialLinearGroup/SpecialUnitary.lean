/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Topology.Maps.Strict.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective special unitary group as a compact subgroup of $`\operatorname{PSL}(n, \mathbb{k})`

The inclusion {name}`Matrix.specialUnitaryGroup.toSL` of the special unitary group into the special
linear group is continuous, and so is its composite {name}`Matrix.specialUnitaryGroup.toPSL` with
the quotient map onto $`\operatorname{PSL}(n, \alpha)`, for the subspace topologies of the matrix
groups and the quotient topology of $`\operatorname{PSL}(n, \alpha)`.

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` the special unitary group is compact
({name}`TauCeti.Matrix.isCompact_specialUnitaryGroup`) and $`\operatorname{PSL}(n, \mathbb{k})` is
Hausdorff, since the center of $`\operatorname{SL}(n, \mathbb{k})` is closed. Hence the projective
special unitary group $`\operatorname{PSU}(n)`, the range of
{name (full := Matrix.specialUnitaryGroup.toPSL)}`toPSL`, is a compact and closed subgroup of
$`\operatorname{PSL}(n, \mathbb{k})`, and the continuous bijection from $`\operatorname{SU}(n)`
modulo the kernel of {name (full := Matrix.specialUnitaryGroup.toPSL)}`toPSL` onto
$`\operatorname{PSU}(n)` is a homeomorphism
({forward}`Matrix.specialUnitaryGroup.quotientKerToPSLContinuousMulEquiv`). For $`n = 2` that kernel
is $`\{1, -1\}` ({name}`Matrix.specialUnitaryGroup.mem_ker_toPSL_iff`), so
$`\operatorname{PSU}(2) \simeq_{t*} \operatorname{SU}(2) / \{\pm 1\}`; for
$`\mathbb{k} = \mathbb{C}` this is classically the group of rotations of the Riemann sphere, which
is not proved here.

## Main declarations

* {forward}`Matrix.specialUnitaryGroup.continuous_toSL`,
  {forward}`Matrix.specialUnitaryGroup.continuous_toPSL`: the maps
  $`\operatorname{SU}(n) \to \operatorname{SL}(n)` and
  $`\operatorname{SU}(n) \to \operatorname{PSL}(n)` are continuous.
* {forward}`Matrix.specialUnitaryGroup.isCompact_range_toPSL`,
  {forward}`Matrix.specialUnitaryGroup.isClosed_range_toPSL`: $`\operatorname{PSU}(n)` is compact
  and closed in $`\operatorname{PSL}(n, \mathbb{k})`.
* {forward}`Matrix.specialUnitaryGroup.quotientKerToPSLContinuousMulEquiv`: the isomorphism of
  topological groups
  $`\operatorname{SU}(n) / \ker(\operatorname{toPSL}) \simeq_{t*} \operatorname{PSU}(n)`.
* {forward}`Matrix.specialUnitaryGroup.isOpenQuotientMap_toPSL_rangeRestrict`:
  {name}`MonoidHom.rangeRestrict` of {name (full := Matrix.specialUnitaryGroup.toPSL)}`toPSL` is an
  open quotient map from $`\operatorname{SU}(n)` onto $`\operatorname{PSU}(n)`.
* {forward}`Matrix.specialUnitaryGroup.instContinuousSMulRangeToPSL`: the projective conjugation
  action of $`\operatorname{PSU}(n)` on $`\operatorname{SU}(n)` is jointly continuous.
-/

public section

open scoped MatrixGroups

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

section TopologicalRing

variable {α : Type*} [CommRing α] [StarRing α] [TopologicalSpace α]

/-- The inclusion $`\operatorname{SU}(n) \to \operatorname{SL}(n)` is continuous: both carry the
topology induced from the matrices. -/
@[fun_prop]
theorem continuous_toSL : Continuous (toSL : specialUnitaryGroup n α →* SpecialLinearGroup n α) :=
  (Topology.IsInducing.subtypeVal (t := {A : Matrix n n α | A.det = 1})).continuous_iff.mpr <| by
    exact (continuous_subtypeVal (p := (· ∈ specialUnitaryGroup n α))).congr fun A =>
      (coe_toSL A).symm

/-- The map $`\operatorname{SU}(n) \to \operatorname{PSL}(n)` is continuous for the quotient
topology on $`\operatorname{PSL}(n)`. -/
@[fun_prop]
theorem continuous_toPSL :
    Continuous (toPSL : specialUnitaryGroup n α →* ProjectiveSpecialLinearGroup n α) :=
  (QuotientGroup.continuous_mk.comp continuous_toSL).congr fun A => (toPSL_apply A).symm

end TopologicalRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, the projective special unitary group
$`\operatorname{PSU}(n)` is a compact subset of $`\operatorname{PSL}(n, \mathbb{k})`, as the
continuous image of the compact group $`\operatorname{SU}(n)`. -/
theorem isCompact_range_toPSL :
    IsCompact ((toPSL : specialUnitaryGroup n 𝕜 →* _).range :
      Set (ProjectiveSpecialLinearGroup n 𝕜)) := by
  rw [MonoidHom.coe_range]
  exact isCompact_range continuous_toPSL

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, the projective special unitary group
$`\operatorname{PSU}(n)` is a compact space. -/
instance :
    CompactSpace (toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range :=
  isCompact_iff_compactSpace.mp isCompact_range_toPSL

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, the projective special unitary group
$`\operatorname{PSU}(n)` is closed in the Hausdorff group $`\operatorname{PSL}(n, \mathbb{k})`. -/
theorem isClosed_range_toPSL :
    IsClosed ((toPSL : specialUnitaryGroup n 𝕜 →* _).range :
      Set (ProjectiveSpecialLinearGroup n 𝕜)) :=
  isCompact_range_toPSL.isClosed

/-- *$`\operatorname{PSU}(n)` as a quotient of $`\operatorname{SU}(n)`.* Over $`\mathbb{R}` or
$`\mathbb{C}`, $`\operatorname{SU}(n)` modulo the kernel of {name}`toPSL` is isomorphic as a
topological group to the projective special unitary group $`\operatorname{PSU}(n)`, the range of
{name}`toPSL` with the topology induced from $`\operatorname{PSL}(n, \mathbb{k})`: a continuous map
from a compact space to a Hausdorff space is closed, hence strict. For $`n = 2` the kernel is
$`\{1, -1\}` ({name}`Matrix.specialUnitaryGroup.mem_ker_toPSL_iff`). -/
noncomputable def quotientKerToPSLContinuousMulEquiv :
    specialUnitaryGroup n 𝕜 ⧸ (toPSL : specialUnitaryGroup n 𝕜 →* _).ker ≃ₜ*
      (toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range :=
  ContinuousMulEquiv.quotientKerEquivRange (f := toPSL)
    (continuous_toPSL.isClosedMap.isStrictMap continuous_toPSL)

@[simp]
theorem coe_quotientKerToPSLContinuousMulEquiv_mk (A : specialUnitaryGroup n 𝕜) :
    (quotientKerToPSLContinuousMulEquiv (A : specialUnitaryGroup n 𝕜 ⧸ _) :
      ProjectiveSpecialLinearGroup n 𝕜) = toPSL A := by
  rfl

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, the surjection {name}`MonoidHom.rangeRestrict` of
{name}`toPSL`, from $`\operatorname{SU}(n)` onto $`\operatorname{PSU}(n)`, is an open quotient map.
-/
theorem isOpenQuotientMap_toPSL_rangeRestrict :
    IsOpenQuotientMap
      ((toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).rangeRestrict :
        specialUnitaryGroup n 𝕜 → _) := by
  have heq : ((toPSL : specialUnitaryGroup n 𝕜 →*
        ProjectiveSpecialLinearGroup n 𝕜).rangeRestrict :
        specialUnitaryGroup n 𝕜 → _) =
      fun u => quotientKerToPSLContinuousMulEquiv (QuotientGroup.mk u) := by
    ext1 u
    exact Subtype.ext (coe_quotientKerToPSLContinuousMulEquiv_mk u).symm
  rw [heq]
  exact quotientKerToPSLContinuousMulEquiv.toHomeomorph.isOpenQuotientMap.comp
    QuotientGroup.isOpenQuotientMap_mk

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, the projective conjugation action of
$`\operatorname{PSU}(n)` on $`\operatorname{SU}(n)` is jointly continuous. -/
instance instContinuousSMulRangeToPSL :
    ContinuousSMul
      (toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range
      (specialUnitaryGroup n 𝕜) where
  continuous_smul := by
    rw [← (isOpenQuotientMap_toPSL_rangeRestrict.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    refine ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).congr ?_
    rintro ⟨u, A⟩
    simp [toPSL_rangeRestrict_smul, ConjAct.toConjAct_smul]

end RCLike

end Matrix.specialUnitaryGroup
