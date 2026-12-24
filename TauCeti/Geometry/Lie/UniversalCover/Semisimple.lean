/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.Geometry.Lie.UniversalCover.HomotopyGroup
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite cover of a compact Lie group with a compact simply connected covering group

Let $`G` be a compact connected Lie group, $`U` its universal covering group, $`\mathfrak{z}` the
centre of the Lie algebra of $`U` and $`K` the subgroup of $`U` integrating the derived algebra, so
that $`(z, k) \mapsto \exp z \cdot k` identifies $`\mathfrak{z} \times K` with $`U`
({name}`TauCeti.Lie.lieExpCenterProdDerivedContinuousMulEquiv`) and $`G` is finitely covered by
$`T \times K \to G` with the torus $`T = \mathfrak{z} / \Lambda`
({name}`TauCeti.UniversalCover.torusProdDerivedCover`).

This file treats the case where $`G` has a compact simply connected covering group, such as
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`: then the torus factor is trivial and the finite
cover is that covering group.

* *No torus factor.* If $`U` is compact, then so is its factor $`\mathfrak{z}`, and a compact real
  vector space is zero ({forward}`TauCeti.UniversalCover.subsingleton_centerFactor`). This is the
  converse of Weyl's theorem ({name}`TauCeti.UniversalCover.compactSpace_of_center_eq_bot`).
* *$`K` is the universal covering group.* When $`\mathfrak{z} = 0` the splitting
  $`\mathfrak{z} \times K \simeq_{\mathrm{t}*} U` restricts to $`K \simeq_{\mathrm{t}*} U`
  ({forward}`TauCeti.UniversalCover.derivedFactorContinuousMulEquiv`), under which the covering
  projection $`U \to G` is the map $`k \mapsto \pi(k)` of
  {name}`TauCeti.UniversalCover.derivedFactorMap`. The torus $`\mathfrak{z} / \Lambda` is then a
  point, and the cover $`T \times K \to G` is $`(t, k) \mapsto \pi(k)`
  ({forward}`TauCeti.UniversalCover.torusProdDerivedCover_apply_of_subsingleton`).
* *The covering group is $`K`.* Let $`p : S \to G` be a covering homomorphism from a compact, simply
  connected, locally path-connected topological group $`S`. Then $`S` is the universal covering
  group of $`G` ({name}`IsCoveringMap.continuousMulEquivUniversalCover`), so $`U` is compact and
  $`\mathfrak{z} = 0`
  ({forward}`TauCeti.UniversalCover.subsingleton_centerFactor_of_isCoveringMap`), and
  $`K \simeq_{\mathrm{t}*} S` over $`G`
  ({forward}`TauCeti.UniversalCover.derivedFactorContinuousMulEquivOfIsCoveringMap`). The finite
  cover $`T \times K \to G` is $`p` itself, read through $`T \times K \simeq_{\mathrm{t}*} S`
  ({forward}`TauCeti.UniversalCover.torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap`), so its
  kernel has the cardinality of the kernel of $`p`
  ({forward}`TauCeti.UniversalCover.natCard_ker_torusProdDerivedCover_of_isCoveringMap`).

## Main definitions

* {forward}`TauCeti.UniversalCover.derivedFactorContinuousMulEquiv`: $`K \simeq_{\mathrm{t}*} U`
  when $`\mathfrak{z} = 0`.
* {forward}`TauCeti.UniversalCover.derivedFactorContinuousMulEquivOfIsCoveringMap`:
  $`K \simeq_{\mathrm{t}*} S` for a compact simply connected covering group $`S \to G`.
* {forward}`TauCeti.UniversalCover.torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap`:
  $`T \times K \simeq_{\mathrm{t}*} S`, carrying $`T \times K \to G` to $`S \to G`.

## Main results

* {forward}`TauCeti.UniversalCover.subsingleton_centerFactor`: $`\mathfrak{z} = 0` when $`U` is
  compact.
* {forward}`TauCeti.UniversalCover.subsingleton_centerFactor_of_isCoveringMap`: $`\mathfrak{z} = 0`
  when $`G` has a compact simply connected covering group.
* {forward}`TauCeti.UniversalCover.natCard_ker_torusProdDerivedCover_of_isCoveringMap`:
  $`T \times K \to G` has as many sheets as a compact simply connected covering group $`S \to G`.

## References

* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, Theorem 8.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Proposition 6.31).
-/

public section

open Function LieAlgebra
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.UniversalCover

attribute [local instance] Lie.ImmersedLieSubgroupData.group
  Lie.ImmersedLieSubgroupData.topologicalSpace Lie.ImmersedLieSubgroupData.normedAddCommGroup
  Lie.ImmersedLieSubgroupData.normedSpace Lie.ImmersedLieSubgroupData.finiteDimensional
  Lie.ImmersedLieSubgroupData.modelTopology Lie.ImmersedLieSubgroupData.chartedSpace
  Lie.ImmersedLieSubgroupData.lieGroup Lie.ImmersedLieSubgroupData.connectedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G]

/-- *A compact Lie group with compact universal covering group has no torus factor*: the centre
$`\mathfrak{z}` of the Lie algebra of its universal covering group $`U` is zero. The splitting
$`\mathfrak{z} \times K \simeq_{\mathrm{t}*} U` makes $`\mathfrak{z}` compact, and a nonzero real
vector space is not compact. This is the converse of Weyl's theorem
{name}`TauCeti.UniversalCover.compactSpace_of_center_eq_bot`. -/
theorem subsingleton_centerFactor [CompactSpace (UniversalCover (1 : G))] :
    Subsingleton (centerFactor I G) := by
  let e := Lie.lieExpCenterProdDerivedContinuousMulEquiv (I := I)
    (isCompl_center_derivedSeries_one (G := G))
  have : CompactSpace (Multiplicative (centerFactor I G) × derivedFactor I G) :=
    e.symm.toHomeomorph.compactSpace
  have : CompactSpace (centerFactor I G) :=
    (Prod.fst_surjective (β := derivedFactor I G)).compactSpace
      (X := Multiplicative (centerFactor I G) × derivedFactor I G) continuous_fst
  by_contra h
  have := not_subsingleton_iff_nontrivial.1 h
  exact not_compactSpace_iff.2 inferInstance ‹_›

/-- *The factor $`K` is the universal covering group when $`\mathfrak{z} = 0`.* The splitting
$`\mathfrak{z} \times K \simeq_{\mathrm{t}*} U` of the universal covering group restricted to
$`\{1\} \times K`. -/
noncomputable def derivedFactorContinuousMulEquiv [Subsingleton (centerFactor I G)] :
    derivedFactor I G ≃ₜ* UniversalCover (1 : G) :=
  letI : Unique (Multiplicative (centerFactor I G)) := uniqueOfSubsingleton 1
  (ContinuousMulEquiv.uniqueProd (Multiplicative (centerFactor I G)) (derivedFactor I G)).symm.trans
    (Lie.lieExpCenterProdDerivedContinuousMulEquiv (I := I) isCompl_center_derivedSeries_one)

/-- $`K \simeq_{\mathrm{t}*} U` is the inclusion of the subgroup $`K` integrating the derived
algebra. -/
@[simp]
theorem derivedFactorContinuousMulEquiv_apply [Subsingleton (centerFactor I G)]
    (k : derivedFactor I G) :
    derivedFactorContinuousMulEquiv I G k =
      ((derivedSeries ℝ (LeftInvariantDerivation I (UniversalCover (1 : G))) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I
          (UniversalCover (1 : G)))).integralLeafSubgroupData (I := I)).toHom k := by
  simp [derivedFactorContinuousMulEquiv, Lie.lieExpCenterProdDerivedContinuousMulEquiv_apply,
    Subsingleton.elim (default : Multiplicative (centerFactor I G)) 1]

/-- Under $`K \simeq_{\mathrm{t}*} U`, the covering projection $`U \to G` is the map
$`k \mapsto \pi(k)`. -/
theorem proj_derivedFactorContinuousMulEquiv [Subsingleton (centerFactor I G)]
    (k : derivedFactor I G) :
    (derivedFactorContinuousMulEquiv I G k).proj = derivedFactorMap I G k := by
  simp [derivedFactorMap_apply, centerProdDerivedProjHom_apply]

/-- When $`\mathfrak{z} = 0` the finite cover $`T \times K \to G` is $`(t, k) \mapsto \pi(k)`: the
torus $`T = \mathfrak{z} / \Lambda` is a point. -/
theorem torusProdDerivedCover_apply_of_subsingleton [Subsingleton (centerFactor I G)]
    (x : (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G) :
    torusProdDerivedCover I G x = derivedFactorMap I G x.2 := by
  obtain ⟨t, k⟩ := x
  induction t using QuotientGroup.induction_on with
  | H z =>
    rw [torusProdDerivedCover_mk, derivedFactorMap_apply, Subsingleton.elim z 1]

variable {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [SimplyConnectedSpace S]
  [LocallyPathConnectedSpace S] [CompactSpace S] {p : S →ₜ* G}

/-- *A compact Lie group with a compact simply connected covering group has no torus factor.*
The covering group is the universal covering group, so the latter is compact. -/
theorem subsingleton_centerFactor_of_isCoveringMap (hp : IsCoveringMap p) :
    Subsingleton (centerFactor I G) :=
  have : CompactSpace (UniversalCover (1 : G)) :=
    hp.continuousMulEquivUniversalCover.surjective.compactSpace
      hp.continuousMulEquivUniversalCover.continuous
  subsingleton_centerFactor I G

/-- *The factor $`K` is the compact simply connected covering group {lean}`S`.* For a covering
homomorphism $`p : S \to G` from a compact, simply connected, locally path-connected group, the
subgroup $`K` integrating the derived algebra is isomorphic to {lean}`S` over {lean}`G`
({forward}`TauCeti.UniversalCover.apply_derivedFactorContinuousMulEquivOfIsCoveringMap`). -/
noncomputable def derivedFactorContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p) :
    derivedFactor I G ≃ₜ* S :=
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  (derivedFactorContinuousMulEquiv I G).trans hp.continuousMulEquivUniversalCover.symm

/-- Under $`K \simeq_{\mathrm{t}*} S`, the covering homomorphism $`p : S \to G` is the map
$`k \mapsto \pi(k)`. -/
@[simp]
theorem apply_derivedFactorContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p)
    (k : derivedFactor I G) :
    p (derivedFactorContinuousMulEquivOfIsCoveringMap I G hp k) = derivedFactorMap I G k := by
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  rw [derivedFactorContinuousMulEquivOfIsCoveringMap, ContinuousMulEquiv.trans_apply,
    IsCoveringMap.continuousMulEquivUniversalCover_symm_apply_proj, coe_projHom,
    proj_derivedFactorContinuousMulEquiv]

/-- *The finite cover $`T \times K \to G` is the compact simply connected covering group
$`S \to G`.* For a covering homomorphism $`p : S \to G` from a compact, simply connected, locally
path-connected group, the torus $`T` is a point and $`T \times K` is isomorphic to {lean}`S` over
{lean}`G`
({forward}`TauCeti.UniversalCover.apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap`). -/
noncomputable def torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p) :
    (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G ≃ₜ* S :=
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  have := (QuotientGroup.mk_surjective (s := deckLattice I G)).subsingleton
  letI : Unique (Multiplicative (centerFactor I G) ⧸ deckLattice I G) := uniqueOfSubsingleton 1
  (ContinuousMulEquiv.uniqueProd (Multiplicative (centerFactor I G) ⧸ deckLattice I G)
    (derivedFactor I G)).trans (derivedFactorContinuousMulEquivOfIsCoveringMap I G hp)

/-- $`T \times K \simeq_{\mathrm{t}*} S` forgets the point of the torus $`T` and applies
$`K \simeq_{\mathrm{t}*} S`. -/
@[simp]
theorem torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap_apply (hp : IsCoveringMap p)
    (x : (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G) :
    torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp x =
      derivedFactorContinuousMulEquivOfIsCoveringMap I G hp x.2 := by
  rw [torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_uniqueProd]

/-- Under $`T \times K \simeq_{\mathrm{t}*} S`, the covering homomorphism $`p : S \to G` is the
finite cover $`T \times K \to G`. -/
theorem apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p)
    (x : (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G) :
    p (torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp x) =
      torusProdDerivedCover I G x := by
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  rw [torusProdDerivedCover_apply_of_subsingleton,
    torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap_apply,
    apply_derivedFactorContinuousMulEquivOfIsCoveringMap]

/-- *The finite cover $`T \times K \to G` has as many sheets as $`p : S \to G`*: its kernel has the
cardinality of the kernel of the compact simply connected covering group {lean}`p`, which it is
carried to by $`T \times K \simeq_{\mathrm{t}*} S`. -/
theorem natCard_ker_torusProdDerivedCover_of_isCoveringMap (hp : IsCoveringMap p) :
    Nat.card (torusProdDerivedCover I G).ker = Nat.card (p : S →* G).ker := by
  let e := (torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp).toMulEquiv
  have h : torusProdDerivedCover I G = (p : S →* G).comp e :=
    MonoidHom.ext fun x ↦
      (apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp x).symm
  rw [h, MonoidHom.ker_comp_mulEquiv, Subgroup.card_map_of_injective e.symm.injective]

end TauCeti.UniversalCover
