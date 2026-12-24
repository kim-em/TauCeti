/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover
public import TauCeti.Geometry.Lie.UniversalCover.Semisimple
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SimplyConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite cover of $`\operatorname{SO}(3)` is the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`

Every compact connected Lie group $`G` is finitely covered by $`T \times K \to G`
({name}`TauCeti.UniversalCover.torusProdDerivedCover`), where $`T = \mathfrak{z} / \Lambda` is the
torus of the centre $`\mathfrak{z}` of the Lie algebra of the universal covering group $`U` of $`G`,
and $`K` is the subgroup of $`U` integrating the derived algebra. This file computes it for the
rotation group $`G = \operatorname{SO}(3)`, with its native Lie group structure
({name}`Matrix.specialUnitaryGroup.instLieGroup`).

The double cover $`\varphi` = {name}`TauCeti.SU2.toSO3`, a map
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` is a covering homomorphism
({name}`TauCeti.SU2.isCoveringMap_toSO3`) from a compact simply connected group
({name}`Matrix.instSimplyConnectedSpaceSpecialUnitaryGroupComplex`). So, by the general results of
{module}`TauCeti.Geometry.Lie.UniversalCover.Semisimple`:

* $`r = \dim \mathfrak{z} = 0`: there is no torus factor
  ({forward}`TauCeti.SU2.subsingleton_centerFactor_specialOrthogonalGroup`);
* $`K = \operatorname{SU}(2)`: there is a continuous group isomorphism
  $`K \simeq_{t*} \operatorname{SU}(2)` under which $`\varphi` is the map $`k \mapsto \pi(k)`
  ({forward}`TauCeti.SU2.derivedFactorContinuousMulEquiv`,
  {forward}`TauCeti.SU2.toSO3_derivedFactorContinuousMulEquiv`);
* the finite cover is the double cover: there is a continuous group isomorphism
  $`T \times K \simeq_{t*} \operatorname{SU}(2)` carrying $`T \times K \to \operatorname{SO}(3)` to
  $`\varphi` ({forward}`TauCeti.SU2.torusProdDerivedCoverContinuousMulEquiv`,
  {forward}`TauCeti.SU2.toSO3_torusProdDerivedCoverContinuousMulEquiv`), and its kernel has two
  elements ({forward}`TauCeti.SU2.natCard_ker_torusProdDerivedCover_specialOrthogonalGroup`), the
  kernel $`\{\pm 1\}` of $`\varphi` ({name}`TauCeti.SU2.ker_toSO3`).

## Main definitions

* {forward}`TauCeti.SU2.derivedFactorContinuousMulEquiv`: $`K \simeq_{t*} \operatorname{SU}(2)` for
  $`G = \operatorname{SO}(3)`.
* {forward}`TauCeti.SU2.torusProdDerivedCoverContinuousMulEquiv`:
  $`T \times K \simeq_{t*} \operatorname{SU}(2)` for $`G = \operatorname{SO}(3)`.

## Main results

* {forward}`TauCeti.SU2.subsingleton_centerFactor_specialOrthogonalGroup`: the torus factor of
  $`\operatorname{SO}(3)` is trivial.
* {forward}`TauCeti.SU2.toSO3_torusProdDerivedCoverContinuousMulEquiv`: the finite cover of
  $`\operatorname{SO}(3)` is the double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)`.
* {forward}`TauCeti.SU2.natCard_ker_torusProdDerivedCover_specialOrthogonalGroup`: it has two
  sheets.

## References

* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter I, (6.18), and Chapter V, Theorem 8.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Proposition 6.31).
-/

public section

open Function Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal

attribute [local instance] Lie.ImmersedLieSubgroupData.group
  Lie.ImmersedLieSubgroupData.topologicalSpace Lie.ImmersedLieSubgroupData.normedAddCommGroup
  Lie.ImmersedLieSubgroupData.normedSpace Lie.ImmersedLieSubgroupData.finiteDimensional
  Lie.ImmersedLieSubgroupData.modelTopology Lie.ImmersedLieSubgroupData.chartedSpace
  Lie.ImmersedLieSubgroupData.lieGroup Lie.ImmersedLieSubgroupData.connectedSpace

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- $`\operatorname{SO}(3)` is locally path-connected, as a manifold. -/
local instance : LocallyPathConnectedSpace (specialOrthogonalGroup (Fin 3) ℝ) :=
  ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I₃ _

/-- $`\operatorname{SO}(3)` is semilocally simply connected, as a manifold. -/
local instance : SemilocallySimplyConnectedSpace (specialOrthogonalGroup (Fin 3) ℝ) :=
  ModelWithCorners.semilocallySimplyConnectedSpace I₃ _

/-- $`\operatorname{SU}(2)` is locally path-connected, as a manifold. -/
local instance : LocallyPathConnectedSpace SU2 :=
  ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I₂ _

/-- *$`\operatorname{SO}(3)` has no torus factor*: the centre of the Lie algebra of its universal
covering group is zero, so $`r = 0`. -/
theorem subsingleton_centerFactor_specialOrthogonalGroup :
    Subsingleton (UniversalCover.centerFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) :=
  UniversalCover.subsingleton_centerFactor_of_isCoveringMap I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3

/-- *The factor $`K` of $`\operatorname{SO}(3)` is $`\operatorname{SU}(2)`*: the subgroup of the
universal covering group of $`\operatorname{SO}(3)` integrating the derived algebra is isomorphic to
$`\operatorname{SU}(2)`, over $`\operatorname{SO}(3)`
({forward}`TauCeti.SU2.toSO3_derivedFactorContinuousMulEquiv`). -/
noncomputable def derivedFactorContinuousMulEquiv :
    UniversalCover.derivedFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ) ≃ₜ* SU2 :=
  UniversalCover.derivedFactorContinuousMulEquivOfIsCoveringMap I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3

/-- Under $`K \simeq_{t*} \operatorname{SU}(2)`, the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` is the map $`k \mapsto \pi(k)`. -/
@[simp]
theorem toSO3_derivedFactorContinuousMulEquiv
    (k : UniversalCover.derivedFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) :
    toSO3 (derivedFactorContinuousMulEquiv k) =
      UniversalCover.derivedFactorMap I₃ (specialOrthogonalGroup (Fin 3) ℝ) k :=
  UniversalCover.apply_derivedFactorContinuousMulEquivOfIsCoveringMap I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3 k

/-- *The finite cover $`T \times K \to \operatorname{SO}(3)` is the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`*: $`T \times K` is isomorphic to
$`\operatorname{SU}(2)`, over $`\operatorname{SO}(3)`
({forward}`TauCeti.SU2.toSO3_torusProdDerivedCoverContinuousMulEquiv`). -/
noncomputable def torusProdDerivedCoverContinuousMulEquiv :
    (Multiplicative (UniversalCover.centerFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) ⧸
        UniversalCover.deckLattice I₃ (specialOrthogonalGroup (Fin 3) ℝ)) ×
      UniversalCover.derivedFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ) ≃ₜ* SU2 :=
  UniversalCover.torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3

/-- $`T \times K \simeq_{t*} \operatorname{SU}(2)` forgets the point of the torus $`T` and applies
$`K \simeq_{t*} \operatorname{SU}(2)`. -/
@[simp]
theorem torusProdDerivedCoverContinuousMulEquiv_apply
    (x : (Multiplicative (UniversalCover.centerFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) ⧸
        UniversalCover.deckLattice I₃ (specialOrthogonalGroup (Fin 3) ℝ)) ×
      UniversalCover.derivedFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) :
    torusProdDerivedCoverContinuousMulEquiv x = derivedFactorContinuousMulEquiv x.2 :=
  UniversalCover.torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap_apply I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3 x

/-- Under $`T \times K \simeq_{t*} \operatorname{SU}(2)`, the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` is the finite cover
$`T \times K \to \operatorname{SO}(3)`. -/
theorem toSO3_torusProdDerivedCoverContinuousMulEquiv
    (x : (Multiplicative (UniversalCover.centerFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) ⧸
        UniversalCover.deckLattice I₃ (specialOrthogonalGroup (Fin 3) ℝ)) ×
      UniversalCover.derivedFactor I₃ (specialOrthogonalGroup (Fin 3) ℝ)) :
    toSO3 (torusProdDerivedCoverContinuousMulEquiv x) =
      UniversalCover.torusProdDerivedCover I₃ (specialOrthogonalGroup (Fin 3) ℝ) x :=
  UniversalCover.apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3 x

/-- *The finite cover of $`\operatorname{SO}(3)` has two sheets*: the kernel of
$`T \times K \to \operatorname{SO}(3)` has two elements, as the kernel $`\{\pm 1\}` of the double
cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` does. -/
theorem natCard_ker_torusProdDerivedCover_specialOrthogonalGroup :
    Nat.card (UniversalCover.torusProdDerivedCover I₃ (specialOrthogonalGroup (Fin 3) ℝ)).ker =
      2 := by
  rw [UniversalCover.natCard_ker_torusProdDerivedCover_of_isCoveringMap I₃ _
    (p := ⟨toSO3, continuous_toSO3⟩) isCoveringMap_toSO3]
  exact (congrArg (fun H : Subgroup SU2 ↦ Nat.card H) ker_toSO3).trans natCard_center

end TauCeti.SU2
