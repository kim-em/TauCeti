/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialUnitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Star.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary and special unitary matrix groups are compact

For a finite index type $`n` and $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` (any {name}`RCLike`
field), the unitary group {name}`Matrix.unitaryGroup` $`n` $`𝕜` and the special unitary group
{name}`Matrix.specialUnitaryGroup` $`n` $`𝕜` are compact subsets of {forward_lean}`Matrix n n 𝕜`
in the entrywise topology, hence compact topological groups.

The argument is the classical one. A unitary matrix has unit rows, so all its entries lie in the
closed unit ball (Mathlib's {name}`entry_norm_bound_of_unitary`); the unitary group is therefore
contained in the compact set of matrices with entries in that ball, and it is closed because it is
cut out by the equations {forward_lean}`star A * A = 1` and {forward_lean}`A * star A = 1`. The
special unitary group adds the closed condition $`\det A = 1`.

Mathlib already supplies the topological group structure on $`\operatorname{unitary}(R)` for a
topological star monoid $`R` ({name}`isClosed_unitary` and the {name}`IsTopologicalGroup`
({name}`unitary` $`R`) instance), so for the unitary group only compactness is new. The special
unitary group is a different submonoid, carrying its own {name}`Group` instance in
{module}`Mathlib.LinearAlgebra.UnitaryGroup`, so its {name}`ContinuousInv` and
{name}`IsTopologicalGroup` instances are recorded here too. Those instances and its closedness need
no {name}`RCLike` hypothesis, and are stated over a topological commutative star ring instead; only
compactness is {name}`RCLike`-specific. Hausdorffness is not proved here: it is inherited from the
ambient matrix topology whenever $`\mathbb{k}` is Hausdorff.

Closedness is also recorded one level up, for {name}`TauCeti.GLSpecialUnitary`, the same group seen
as a subgroup of the general linear group of units: its carrier is the preimage of the matrix
special unitary group under the continuous coercion {name}`Units.val`. That is the form in which the
closed-subgroup theorem consumes it. As a topological group it is the matrix special unitary group
({forward}`TauCeti.GLSpecialUnitary.continuousMulEquiv`), so over $`\mathbb{R}` or $`\mathbb{C}` it
is compact. Over $`\mathbb{R}` or $`\mathbb{C}`, compactness of the matrix unitary group likewise
passes to the unitary subgroup $`\operatorname{unitarySubgroup}(\operatorname{GL}(n, \mathbb{k}))`.

The file also packages closed subgroups directly inside {name}`Matrix.unitaryGroup` $`n` $`𝕜` as
{name}`ClosedSubgroup`: the full unitary group {forward}`ClosedSubgroup.unitaryGroup`, the special
unitary group {forward}`ClosedSubgroup.specialUnitary` (closed over any {name}`T1Space` topological
commutative star ring), composition laws for transporting closed subgroups via
{name}`ContinuousMulEquiv.closedSubgroupOrderIso` applied to
{name}`Matrix.unitaryReindexContinuousMulEquiv`, and, over $`\mathbb{R}` or $`\mathbb{C}`, the
block-diagonal product {forward}`ClosedSubgroup.fromBlocksProd` $`\{\operatorname{diag}(g_1, g_2)\}`
of two closed subgroups of $`U(n)` and $`U(m)`, closed by compactness.

This is the setup the compact-group representation theory of $`\operatorname{SU}(2)` runs on; see
{module -checked}`TauCeti.RepresentationTheory.SU2.Basic`.

## Main definitions

* {forward}`TauCeti.GLSpecialUnitary.continuousMulEquiv`: the special unitary subgroup of the
  general linear group is the matrix special unitary group, as a topological group.
* {forward}`TauCeti.GLSpecialUnitary.fromBlocksInl`: the block inclusion
  $`g \mapsto \operatorname{diag}(g, 1)` of special unitary groups, as a continuous homomorphism.
* {forward}`ClosedSubgroup.unitaryGroup`: the full unitary group $`U(n)` as a
  {name}`ClosedSubgroup`.
* {forward}`ClosedSubgroup.specialUnitary`: the special unitary group $`\operatorname{SU}(n)` as a
  {name}`ClosedSubgroup`.
* {forward}`ClosedSubgroup.fromBlocksProd`: the block-diagonal product
  $`\{\operatorname{diag}(g_1, g_2)\} \le U(n \oplus m)` of closed subgroups $`G_1 \le U(n)` and
  $`G_2 \le U(m)`, closed by compactness.

## Main results

* {forward}`TauCeti.Matrix.isClosed_specialUnitaryGroup`: the special unitary matrix group is
  closed.
* {forward}`TauCeti.Matrix.isCompact_unitaryGroup` and
  {forward}`TauCeti.Matrix.isCompact_specialUnitaryGroup`: the unitary and special unitary matrix
  groups over $`\mathbb{R}` or $`\mathbb{C}` are compact.
* {forward}`TauCeti.isClosed_GLSpecialUnitary`: the special unitary subgroup of the general linear
  group is closed.
* {forward}`Matrix.GeneralLinearGroup.isCompact_unitarySubgroup`: the unitary subgroup of the
  general linear group over $`\mathbb{R}` or $`\mathbb{C}` is compact.
* {forward}`Matrix.UnitaryGroup.continuous_toSpecialUnitaryAt`: rescaling a column of a unitary
  matrix to make it special unitary is continuous.
* {forward}`Matrix.UnitaryGroup.continuous_fromBlocksOne`,
  {forward}`Matrix.specialUnitaryGroup.continuous_fromBlocksOne`: the block embeddings
  $`B \mapsto \operatorname{diag}(1_r, B)` of $`U(m)` in $`U(r + m)` and of $`\operatorname{SU}(m)`
  in $`\operatorname{SU}(r + m)` are continuous.
* {forward}`ClosedSubgroup.closedSubgroupOrderIso_unitaryReindexContinuousMulEquiv_refl`,
  {forward}`ClosedSubgroup.closedSubgroupOrderIso_unitaryReindexContinuousMulEquiv_trans`: identity
  and composition laws for transporting closed subgroups along
  {name}`Matrix.unitaryReindexContinuousMulEquiv`.
-/

public section

open Metric Set

namespace TauCeti

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing 𝕜] [StarRing 𝕜]

variable [TopologicalSpace 𝕜] [ContinuousStar 𝕜]

instance : ContinuousInv (Matrix.specialUnitaryGroup n 𝕜) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtypeVal.star

section TopologicalSemiring

variable [IsTopologicalSemiring 𝕜]

instance : IsTopologicalGroup (Matrix.specialUnitaryGroup n 𝕜) where

end TopologicalSemiring

variable [IsTopologicalRing 𝕜]

/-- The special unitary group of $`n \times n` matrices is a closed subset of {lean}`Matrix n n 𝕜`:
it is cut out of the closed unitary group by the closed condition $`\det A = 1`. -/
theorem isClosed_specialUnitaryGroup [T1Space 𝕜] :
    IsClosed (Matrix.specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hinter : (Matrix.specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜))
      = (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) ∩ {A | A.det = 1} := by
    ext A
    simpa using Matrix.mem_specialUnitaryGroup_iff
  rw [hinter]
  exact isClosed_unitary.inter
    (isClosed_singleton.preimage (Continuous.matrix_det continuous_id))

end CommRing

section RCLike

variable [RCLike 𝕜]

/-- The unitary group of $`n \times n` matrices over $`\mathbb{R}` or $`\mathbb{C}` is a compact
subset of {lean}`Matrix n n 𝕜`. -/
theorem isCompact_unitaryGroup :
    IsCompact (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact ((isCompact_closedBall (0 : 𝕜) 1).matrix).of_isClosed_subset isClosed_unitary
    fun _ hA _ _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hA _ _)

instance : CompactSpace (Matrix.unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

/-- The special unitary group of $`n \times n` matrices over $`\mathbb{R}` or $`\mathbb{C}` is a
compact subset of {lean}`Matrix n n 𝕜`. -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (Matrix.specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  isCompact_unitaryGroup.of_isClosed_subset isClosed_specialUnitaryGroup
    fun _ hA => Matrix.specialUnitaryGroup_le_unitaryGroup hA

instance : CompactSpace (Matrix.specialUnitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_specialUnitaryGroup

end RCLike

end Matrix

section GeneralLinear

variable (n : Type*) [Fintype n] [DecidableEq n] (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜]
  [TopologicalSpace 𝕜] [ContinuousStar 𝕜] [IsTopologicalRing 𝕜] [T1Space 𝕜]

/-- *The special unitary subgroup of the general linear group is closed.*  Its carrier is the
preimage of the closed matrix special unitary group under the continuous coercion of units.  This
is the hypothesis the closed-subgroup theorem needs in order to promote it to an embedded Lie
subgroup. -/
theorem isClosed_GLSpecialUnitary :
    IsClosed ((GLSpecialUnitary n 𝕜 : Subgroup (GL n 𝕜)) : Set (GL n 𝕜)) := by
  rw [GLSpecialUnitary.coe_eq_preimage]
  exact (Matrix.isClosed_specialUnitaryGroup (n := n) (𝕜 := 𝕜)).preimage Units.continuous_val

end GeneralLinear

section GeneralLinearEquiv

variable (n : Type*) [Fintype n] [DecidableEq n] (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜]
  [TopologicalSpace 𝕜] [ContinuousStar 𝕜]

/-- *The special unitary subgroup of the general linear group is the matrix special unitary
group*, as a topological group: a unit goes to its underlying matrix, and a special unitary
matrix to the unit it defines, whose inverse is its conjugate transpose. -/
noncomputable def GLSpecialUnitary.continuousMulEquiv :
    GLSpecialUnitary n 𝕜 ≃ₜ* Matrix.specialUnitaryGroup n 𝕜 where
  toFun g := ⟨(g : GL n 𝕜), GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.property⟩
  invFun A := ⟨Unitary.toUnits (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A),
    GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr A.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_induced_rng.mpr (Units.continuous_val.comp continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.mpr
    (Unitary.continuous_toUnits.comp
      (continuous_inclusion Matrix.specialUnitaryGroup_le_unitaryGroup))

variable {n 𝕜}

/-- {name}`TauCeti.GLSpecialUnitary.continuousMulEquiv` sends a unit to its underlying matrix. -/
@[simp]
theorem GLSpecialUnitary.coe_continuousMulEquiv_apply (g : GLSpecialUnitary n 𝕜) :
    (GLSpecialUnitary.continuousMulEquiv n 𝕜 g : Matrix n n 𝕜) = ((g : GL n 𝕜) : Matrix n n 𝕜) := by
  rw [GLSpecialUnitary.continuousMulEquiv]
  rfl

/-- The inverse of {name}`TauCeti.GLSpecialUnitary.continuousMulEquiv` sends a special unitary
matrix to the unit with that underlying matrix. -/
@[simp]
theorem GLSpecialUnitary.coe_continuousMulEquiv_symm_apply (A : Matrix.specialUnitaryGroup n 𝕜) :
    (((GLSpecialUnitary.continuousMulEquiv n 𝕜).symm A : GL n 𝕜) : Matrix n n 𝕜) = A := by
  rw [GLSpecialUnitary.continuousMulEquiv]
  rfl

/-- The special unitary subgroup of the general linear group over a second-countable ring is second
countable. -/
instance GLSpecialUnitary.instSecondCountableTopology [SecondCountableTopology 𝕜] :
    SecondCountableTopology (GLSpecialUnitary n 𝕜) :=
  have : SecondCountableTopology (Matrix n n 𝕜) :=
    inferInstanceAs (SecondCountableTopology (n → n → 𝕜))
  (Topology.IsEmbedding.subtypeVal.comp
    (GLSpecialUnitary.continuousMulEquiv n 𝕜).toHomeomorph.isEmbedding).secondCountableTopology

/-- The special unitary subgroup of the general linear group over $`\mathbb{R}` or $`\mathbb{C}` is
compact. -/
instance GLSpecialUnitary.instCompactSpace {𝕜 : Type*} [RCLike 𝕜] :
    CompactSpace (GLSpecialUnitary n 𝕜) :=
  (GLSpecialUnitary.continuousMulEquiv n 𝕜).toHomeomorph.symm.compactSpace

end GeneralLinearEquiv

section GeneralLinearBlock

variable (n : Type*) [Fintype n] [DecidableEq n] (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜]
  [TopologicalSpace 𝕜] (m : Type*) [Fintype m] [DecidableEq m]

/-- *The block inclusion $`g \mapsto \operatorname{diag}(g, 1)`* of the special unitary group of
$`n \times n` matrices into that of $`(n \oplus m) \times (n \oplus m)` matrices, as a continuous
homomorphism. It is the restriction of the block-diagonal homomorphism {name}`TauCeti.fromBlocksGL`
to $`\operatorname{GL}(n, \mathbb{k}) \times \{1\}`. -/
noncomputable def GLSpecialUnitary.fromBlocksInl :
    GLSpecialUnitary n 𝕜 →ₜ* GLSpecialUnitary (n ⊕ m) 𝕜 where
  toMonoidHom :=
    ((fromBlocksGL.comp (MonoidHom.inl (GL n 𝕜) (GL m 𝕜))).comp
      (GLSpecialUnitary n 𝕜).subtype).codRestrict _ fun g ↦ by
        have hg := GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.property
        rw [GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup, Matrix.mem_specialUnitaryGroup_iff]
        rw [Matrix.mem_specialUnitaryGroup_iff] at hg
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.inl_apply,
          coe_fromBlocksGL, Units.val_one]
        exact ⟨Matrix.fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hg.1, one_mem _⟩,
          by simpa [Matrix.det_fromBlocks_zero₂₁] using hg.2⟩
  continuous_toFun :=
    (continuous_fromBlocksGL.comp (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _

variable {n 𝕜 m}

/-- The matrix of {lean}`TauCeti.GLSpecialUnitary.fromBlocksInl n 𝕜 m g` is
$`\operatorname{diag}(g, 1)`. -/
@[simp]
theorem GLSpecialUnitary.coe_fromBlocksInl_apply (g : GLSpecialUnitary n 𝕜) :
    (((GLSpecialUnitary.fromBlocksInl n 𝕜 m g : GL (n ⊕ m) 𝕜)) : Matrix (n ⊕ m) (n ⊕ m) 𝕜) =
      Matrix.fromBlocks ((g : GL n 𝕜) : Matrix n n 𝕜) 0 0 1 :=
  coe_fromBlocksGL _

end GeneralLinearBlock

end TauCeti

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- *The unitary subgroup of {lean}`GL n 𝕜` is compact* over $`\mathbb{R}` or $`\mathbb{C}`: the
matrix unitary group is compact. -/
theorem isCompact_unitarySubgroup :
    IsCompact ((unitarySubgroup (GL n 𝕜) : Subgroup (GL n 𝕜)) : Set (GL n 𝕜)) :=
  TauCeti.isCompact_unitarySubgroup_units_iff.mpr TauCeti.Matrix.isCompact_unitaryGroup

end Matrix.GeneralLinearGroup

namespace Matrix.UnitaryGroup

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] {r : ℕ}

/-- The block embedding $`B \mapsto \operatorname{diag}(1_r, B)` of $`U(m)` in $`U(r + m)` is
continuous. -/
theorem continuous_fromBlocksOne (m : ℕ) :
    Continuous (fromBlocksOne 𝕜 r m) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_fromBlocksOne]
  exact (continuous_const.matrix_fromBlocks continuous_const continuous_const
    continuous_subtypeVal).matrix_reindex _ _

/-- Multiplying the column {lean}`j` of a unitary matrix by the conjugate of its determinant,
{lean}`fun (A : unitaryGroup n 𝕜) => toSpecialUnitaryAt (R := 𝕜) j A`, is continuous. -/
theorem continuous_toSpecialUnitaryAt [IsTopologicalRing 𝕜] [ContinuousStar 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (j : n) :
    Continuous (toSpecialUnitaryAt (R := 𝕜) j : unitaryGroup n 𝕜 → specialUnitaryGroup n 𝕜) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_toSpecialUnitaryAt]
  exact continuous_subtypeVal.matrix_mul (Continuous.matrix_diagonal
    (continuous_const.update j (continuous_subtypeVal.matrix_det.star)))

end Matrix.UnitaryGroup

namespace Matrix.specialUnitaryGroup

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] {r : ℕ}

/-- The block embedding $`B \mapsto \operatorname{diag}(1_r, B)` of $`\operatorname{SU}(m)` in
$`\operatorname{SU}(r + m)` is continuous. -/
theorem continuous_fromBlocksOne (m : ℕ) :
    Continuous (fromBlocksOne 𝕜 r m) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_fromBlocksOne]
  exact (continuous_const.matrix_fromBlocks continuous_const continuous_const
    continuous_subtypeVal).matrix_reindex _ _

end Matrix.specialUnitaryGroup

namespace ClosedSubgroup

section Unitary

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]
  [TopologicalSpace 𝕜]

/-- The full unitary group $`U(n)` as a closed subgroup of {lean}`Matrix.unitaryGroup n 𝕜`. -/
def unitaryGroup : ClosedSubgroup (Matrix.unitaryGroup n 𝕜) where
  toSubgroup := ⊤
  isClosed' := isClosed_univ

/-- Every unitary matrix belongs to {lean}`ClosedSubgroup.unitaryGroup n 𝕜`. -/
@[simp] theorem mem_unitaryGroup (U : Matrix.unitaryGroup n 𝕜) : U ∈ unitaryGroup n 𝕜 := trivial

end Unitary

section SpecialUnitary

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]
  [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T1Space 𝕜]

/-- The special unitary group $`\operatorname{SU}(n)` as a closed subgroup of
{lean}`Matrix.unitaryGroup n 𝕜`. -/
def specialUnitary : ClosedSubgroup (Matrix.unitaryGroup n 𝕜) where
  toSubgroup := Matrix.UnitaryGroup.specialUnitarySubgroup n 𝕜
  isClosed' := by
    convert (isClosed_singleton (x := (1 : 𝕜))).preimage
      (continuous_subtypeVal : Continuous ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜)).matrix_det
    ext U; simp

/-- Membership in {lean}`ClosedSubgroup.specialUnitary n 𝕜` is having determinant $`1`. -/
@[simp] theorem mem_specialUnitary_iff {U : Matrix.unitaryGroup n 𝕜} :
    U ∈ specialUnitary n 𝕜 ↔ (U : Matrix n n 𝕜).det = 1 :=
  Matrix.UnitaryGroup.mem_specialUnitarySubgroup_iff

end SpecialUnitary

section Reindex

variable {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜]

/-- Reindexing a closed subgroup $`G \le U(n)` along the identity equivalence leaves {lean}`G`
unchanged. -/
theorem closedSubgroupOrderIso_unitaryReindexContinuousMulEquiv_refl
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    (Matrix.unitaryReindexContinuousMulEquiv 𝕜 (Equiv.refl n)).closedSubgroupOrderIso G = G := by
  apply ClosedSubgroup.toSubgroup_injective
  rw [ContinuousMulEquiv.closedSubgroupOrderIso_apply_toSubgroup,
    Matrix.unitaryReindexContinuousMulEquiv_refl]
  exact Subgroup.map_id _

/-- Reindexing a closed subgroup $`G \le U(n)` along a composite equivalence {lean}`e.trans f`
equals reindexing along {lean}`e` then {lean}`f`. -/
@[simp]
theorem closedSubgroupOrderIso_unitaryReindexContinuousMulEquiv_trans
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) (e : n ≃ m) (f : m ≃ p) :
    (Matrix.unitaryReindexContinuousMulEquiv 𝕜 (e.trans f)).closedSubgroupOrderIso G =
      (Matrix.unitaryReindexContinuousMulEquiv 𝕜 f).closedSubgroupOrderIso
        ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G) := by
  apply ClosedSubgroup.toSubgroup_injective
  rw [ContinuousMulEquiv.closedSubgroupOrderIso_apply_toSubgroup,
    ContinuousMulEquiv.closedSubgroupOrderIso_apply_toSubgroup,
    ContinuousMulEquiv.closedSubgroupOrderIso_apply_toSubgroup, Subgroup.map_map]
  congr 1
  exact congrArg
    (fun φ : Matrix.unitaryGroup n 𝕜 ≃ₜ* Matrix.unitaryGroup p 𝕜 ↦ φ.toMulEquiv.toMonoidHom)
    (Matrix.unitaryReindexContinuousMulEquiv_trans_unitaryReindexContinuousMulEquiv
      (α := 𝕜) e f).symm

end Reindex

section FromBlocksProd

variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- The block-diagonal product $`G_1 \times G_2 \le U(n \oplus m)` of closed subgroups
$`G_1 \le U(n)` and $`G_2 \le U(m)`: the matrices $`\operatorname{diag}(g_1, g_2)` with
$`g_1 \in G_1` and $`g_2 \in G_2`. It is closed, being the compact image of $`G_1 \times G_2` under
the block-diagonal sum. -/
def fromBlocksProd (G₁ : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (G₂ : ClosedSubgroup (Matrix.unitaryGroup m 𝕜)) :
    ClosedSubgroup (Matrix.unitaryGroup (n ⊕ m) 𝕜) where
  toSubgroup := ((G₁ : Subgroup _).prod G₂).map Matrix.UnitaryGroup.sum
  isClosed' := by
    convert ((G₁.isClosed'.isCompact.prod G₂.isClosed'.isCompact).image
      Matrix.UnitaryGroup.continuous_sum).isClosed using 1
    ext g
    simp only [Subgroup.mem_carrier, Subgroup.mem_map, Subgroup.mem_prod, Set.mem_image,
      Set.mem_prod]

variable {G₁ : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {G₂ : ClosedSubgroup (Matrix.unitaryGroup m 𝕜)}

/-- An element of $`U(n \oplus m)` lies in the block-diagonal product exactly when it is
$`\operatorname{diag}(g_1, g_2)` with $`g_1 \in G_1` and $`g_2 \in G_2`. -/
theorem mem_fromBlocksProd_iff {g : Matrix.unitaryGroup (n ⊕ m) 𝕜} :
    g ∈ G₁.fromBlocksProd G₂ ↔ ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂,
      (g : Matrix (n ⊕ m) (n ⊕ m) 𝕜) = Matrix.fromBlocks (g₁ : Matrix n n 𝕜) 0 0 g₂ := by
  -- The underlying subgroup of `fromBlocksProd` is, by definition, the image of `G₁ × G₂`.
  change g ∈ ((G₁ : Subgroup _).prod G₂).map Matrix.UnitaryGroup.sum ↔ _
  simp only [Subgroup.mem_map, Subgroup.mem_prod, Prod.exists]
  exact ⟨fun ⟨g₁, g₂, ⟨h₁, h₂⟩, hg⟩ ↦ ⟨g₁, h₁, g₂, h₂, hg ▸ Matrix.UnitaryGroup.coe_sum _⟩,
    fun ⟨g₁, h₁, g₂, h₂, hg⟩ ↦ ⟨g₁, g₂, ⟨h₁, h₂⟩,
      Subtype.ext ((Matrix.UnitaryGroup.coe_sum _).trans hg.symm)⟩⟩

/-- The block-diagonal sum $`\operatorname{diag}(g_1, g_2)` of $`g_1 \in G_1` and $`g_2 \in G_2`
lies in the product. -/
theorem sum_mem_fromBlocksProd {g₁ : Matrix.unitaryGroup n 𝕜}
    {g₂ : Matrix.unitaryGroup m 𝕜} (h₁ : g₁ ∈ G₁) (h₂ : g₂ ∈ G₂) :
    Matrix.UnitaryGroup.sum (g₁, g₂) ∈ G₁.fromBlocksProd G₂ :=
  mem_fromBlocksProd_iff.mpr ⟨g₁, h₁, g₂, h₂, Matrix.UnitaryGroup.coe_sum _⟩

end FromBlocksProd

end ClosedSubgroup
