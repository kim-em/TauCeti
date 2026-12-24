/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Geometry.Lie.Covering
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.SimplyConnected
public import TauCeti.Geometry.Lie.Prod
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Existence
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Perfect
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a simply connected Lie group along complementary ideals

Let $`G` be a simply connected Lie group whose Lie algebra $`\mathfrak{g}` is the direct sum of two
ideals, $`\mathfrak{g} = \mathfrak{a} \oplus \mathfrak{k}`. Then $`G` is the direct product of the
connected Lie subgroups integrating $`\mathfrak{a}` and $`\mathfrak{k}`, as a topological group
({forward}`TauCeti.Lie.idealProdContinuousMulEquiv`). In particular, if the centre $`\mathfrak{z}`
and the derived algebra $`[\mathfrak{g}, \mathfrak{g}]` of $`\mathfrak{g}` are complementary, as
they are for the Lie algebra of a compact Lie group, then $`G` is the product of the commutative
subgroup integrating $`\mathfrak{z}` and the subgroup $`K` integrating
$`[\mathfrak{g}, \mathfrak{g}]` ({forward}`TauCeti.Lie.centerProdDerivedContinuousMulEquiv`).
Applied to the universal cover of a compact connected Lie group, this is a step towards the finite
cover $`T \times K \to G` by a torus times a simply connected semisimple group. The splitting takes
the complementarity of the two ideals as a hypothesis.

The commutative factor is simply connected, as a factor of $`G`, so its exponential identifies it
with its Lie algebra ({name}`TauCeti.lieExpContinuousAddEquiv`), which the inclusion carries onto
$`\mathfrak{z}`. So $`(z, k) \mapsto \exp z \cdot k` is an isomorphism of topological groups
$`\mathfrak{z} \times K \simeq_{t*} G` from the product of the vector group
$`\mathfrak{z} \cong \mathbb{R}^r` with $`K`
({forward}`TauCeti.Lie.lieExpCenterProdDerivedContinuousMulEquiv`). That $`K` is compact is not
shown here.

The splitting rests on a general criterion. Let $`\varphi : A \to G` and $`\psi : K \to G` be smooth
homomorphisms out of connected Lie groups.

* If the images of their Lie maps commute, so do their images
  ({name (scope := "TauCeti.Geometry.Lie.Exponential.Commute")}`ContMDiffMonoidMorphism.commute_of_lie_lieMap_eq_zero`,
  in {module}`TauCeti.Geometry.Lie.Exponential.Commute`).
* In that case $`(a, k) \mapsto \varphi(a) \cdot \psi(k)` is a smooth homomorphism
  $`A \times K \to G` ({name}`ContMDiffMonoidMorphism.noncommCoprod`), whose Lie map is
  $`(X, Y) \mapsto d\varphi(X) + d\psi(Y)` ({name}`TauCeti.Lie.lieMap_noncommCoprod`). It is
  bijective as soon as $`d\varphi` and $`d\psi` are injective with complementary ranges
  ({forward}`TauCeti.Lie.bijective_lieMap_noncommCoprod`).
* A smooth homomorphism with bijective Lie map from a connected group to a simply connected one is
  a covering map onto a simply connected space, hence bijective, and it is a local
  diffeomorphism, hence open. So $`A \times K \to G` is an isomorphism of topological groups
  ({forward}`ContMDiffMonoidMorphism.noncommCoprodContinuousMulEquiv`).

For the splitting along ideals, $`A` and $`K` are the integral leaf subgroups of $`\mathfrak{a}` and
$`\mathfrak{k}` with their intrinsic Lie group structures
({name}`LieSubalgebra.integralLeafSubgroupData`). The ideals bracket to zero against each other,
since $`[\mathfrak{a}, \mathfrak{k}] \subseteq \mathfrak{a} \sqcap \mathfrak{k} = 0`, so these
subgroups commute ({name}`LieIdeal.commute_integralLeafSubgroupData_of_disjoint`). The factors are
only required to be connected, not simply connected: the covering argument needs simple connectivity
of $`G` alone.

## Main definitions

* {forward}`ContMDiffMonoidMorphism.noncommCoprodContinuousMulEquiv`: the product of two commuting
  smooth homomorphisms with complementary Lie algebras, as an isomorphism of topological groups onto
  a simply connected Lie group.
* {forward}`TauCeti.Lie.idealProdContinuousMulEquiv`: a simply connected Lie group is the product of
  the integral leaf subgroups of two complementary ideals.
* {forward}`TauCeti.Lie.centerProdDerivedContinuousMulEquiv`: the case of the centre and the derived
  algebra.
* {forward}`TauCeti.Lie.lieExpCenterProdDerivedContinuousMulEquiv`: the same splitting with the
  centre factor replaced by the vector group $`\mathfrak{z}`, through the exponential.

## Main results

* {forward}`TauCeti.Lie.bijective_lieMap_noncommCoprod`: the Lie map of the product is bijective for
  complementary Lie algebras.
* {forward}`TauCeti.Lie.commute_integralLeafSubgroupData_center`: the integral leaf subgroup of the
  centre is commutative, by {name}`LieSubalgebra.commute_integralLeafSubgroupData_of_isLieAbelian`.
* {forward}`TauCeti.Lie.integralLeafSubgroupData_center_toHom_mem_center`: the subgroup integrating
  the centre of $`\mathfrak{g}` is central in $`G` when
  $`\mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}] = \mathfrak{g}`.
* {forward}`TauCeti.Lie.center_eq_bot_integralLeafSubgroupData_derivedSeries` and
  {forward}`TauCeti.Lie.derivedSeries_one_eq_top_integralLeafSubgroupData_derivedSeries`: the
  subgroup integrating $`[\mathfrak{g}, \mathfrak{g}]` has centreless, perfect Lie algebra when
  $`\mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}] = \mathfrak{g}`.
* {forward}`TauCeti.Lie.simplyConnectedSpace_integralLeafSubgroupData_derivedSeries`: it is simply
  connected.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter V, Theorem 8.1 and its proof (the finite cover $`T \times K \to G`).
* J. Hilgert and K.-H. Neeb, _Structure and Geometry of Lie Groups_, Springer (2012),
  Proposition 11.1.3 and Theorem 12.1.17.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [Group A] [LieGroup I ∞ A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K] [LieGroup I' ∞ K]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ F HF}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G] [Group G] [LieGroup J ∞ G]

/-- The Lie map of the product $`(a, k) \mapsto \varphi(a) \cdot \psi(k)` of two commuting smooth
homomorphisms is bijective when the Lie maps of {lean}`φ` and {lean}`ψ` are injective with
complementary ranges. -/
theorem bijective_lieMap_noncommCoprod
    (φ : ContMDiffMonoidMorphism I J ∞ A G) (ψ : ContMDiffMonoidMorphism I' J ∞ K G)
    (h : ∀ a k, Commute (φ a) (ψ k)) (hφ : Injective (lieMap φ)) (hψ : Injective (lieMap ψ))
    (hc : IsCompl (LinearMap.range (lieMap φ).toLinearMap)
      (LinearMap.range (lieMap ψ).toLinearMap)) :
    Bijective (lieMap (φ.noncommCoprod ψ h)) := by
  let s := (lieMap φ).toLinearMap.coprod (lieMap ψ).toLinearMap
  have hs : Bijective s := by
    refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.range_eq_top.mp ?_⟩
    · rw [LinearMap.ker_coprod_of_disjoint_range _ _ hc.disjoint, LinearMap.ker_eq_bot.mpr hφ,
        LinearMap.ker_eq_bot.mpr hψ, Submodule.prod_bot]
    · rw [LinearMap.range_coprod, hc.sup_eq_top]
  have heq : ⇑(lieMap (φ.noncommCoprod ψ h)) = s ∘ prodLieEquiv := by
    ext D
    simp only [comp_apply, prodLieEquiv_apply, s, LinearMap.coprod_apply, LieHom.coe_toLinearMap,
      lieMap_noncommCoprod]
  rw [heq]
  exact hs.comp prodLieEquiv.bijective

variable [PreconnectedSpace A] [PreconnectedSpace K] [SimplyConnectedSpace G]

/-- *Splitting a simply connected Lie group into two commuting subgroups.* Let $`\varphi : A \to G`
and $`\psi : K \to G` be smooth homomorphisms out of connected Lie groups into a simply connected
Lie group, with commuting images, whose Lie maps are injective with complementary ranges. Then
$`(a, k) \mapsto \varphi(a) \cdot \psi(k)` is an isomorphism of topological groups
{lean}`A × K ≃ₜ* G`. -/
def _root_.ContMDiffMonoidMorphism.noncommCoprodContinuousMulEquiv
    (φ : ContMDiffMonoidMorphism I J ∞ A G) (ψ : ContMDiffMonoidMorphism I' J ∞ K G)
    (h : ∀ a k, Commute (φ a) (ψ k)) (hφ : Injective (lieMap φ)) (hψ : Injective (lieMap ψ))
    (hc : IsCompl (LinearMap.range (lieMap φ).toLinearMap)
      (LinearMap.range (lieMap ψ).toLinearMap)) :
    A × K ≃ₜ* G :=
  have hL := bijective_lieMap_noncommCoprod φ ψ h hφ hψ hc
  let μ := φ.noncommCoprod ψ h
  ContinuousMulEquiv.mk'
    ((Equiv.ofBijective μ (μ.bijective_of_lieMap_bijective_of_simplyConnectedSpace hL)
      ).toHomeomorphOfContinuousOpen (map_continuous μ)
      (μ.isLocalDiffeomorph_of_lieMap_bijective hL).isLocalHomeomorph.isOpenMap)
    (map_mul μ)

@[simp]
theorem _root_.ContMDiffMonoidMorphism.noncommCoprodContinuousMulEquiv_apply
    (φ : ContMDiffMonoidMorphism I J ∞ A G) (ψ : ContMDiffMonoidMorphism I' J ∞ K G)
    (h : ∀ a k, Commute (φ a) (ψ k)) (hφ : Injective (lieMap φ)) (hψ : Injective (lieMap ψ))
    (hc : IsCompl (LinearMap.range (lieMap φ).toLinearMap)
      (LinearMap.range (lieMap ψ).toLinearMap)) (p : A × K) :
    φ.noncommCoprodContinuousMulEquiv ψ h hφ hψ hc p = φ p.1 * ψ p.2 :=
  φ.noncommCoprod_apply ψ h p

end Criterion

section Ideal

attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup ImmersedLieSubgroupData.connectedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]

variable [SimplyConnectedSpace G]

/-- *A simply connected Lie group is the product of the subgroups integrating two complementary
ideals.* If the Lie algebra $`\mathfrak{g}` of a simply connected Lie group {lean}`G` is the direct
sum of two ideals {lean}`𝔞` and {lean}`𝔨`, then $`(a, k) \mapsto a \cdot k` identifies the product
of their integral leaf subgroups, each with its intrinsic Lie group structure, with {lean}`G` as a
topological group. -/
def idealProdContinuousMulEquiv (𝔞 𝔨 : LieIdeal ℝ (LeftInvariantDerivation I G))
    (hc : IsCompl 𝔞 𝔨) :
    ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X ×
      ((𝔨 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X
      ≃ₜ* G :=
  ContMDiffMonoidMorphism.noncommCoprodContinuousMulEquiv
    ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
      (I := I)).toContMDiffMonoidMorphism
    ((𝔨 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
      (I := I)).toContMDiffMonoidMorphism
    (fun a k ↦ by
      simpa only [ImmersedLieSubgroupData.toContMDiffMonoidMorphism_apply] using
        LieIdeal.commute_integralLeafSubgroupData_of_disjoint 𝔞 𝔨 hc.disjoint a k)
    (ImmersedLieSubgroupData.injective_lieMap_toContMDiffMonoidMorphism _)
    (ImmersedLieSubgroupData.injective_lieMap_toContMDiffMonoidMorphism _)
    (by
      rw [LieSubalgebra.range_lieMap_integralLeafSubgroupData,
        LieSubalgebra.range_lieMap_integralLeafSubgroupData,
        LieIdeal.toLieSubalgebra_toSubmodule, LieIdeal.toLieSubalgebra_toSubmodule,
        LieSubmodule.isCompl_toSubmodule]
      exact hc)

@[simp]
theorem idealProdContinuousMulEquiv_apply (𝔞 𝔨 : LieIdeal ℝ (LeftInvariantDerivation I G))
    (hc : IsCompl 𝔞 𝔨)
    (p : ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
      (I := I)).X ×
      ((𝔨 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) :
    idealProdContinuousMulEquiv 𝔞 𝔨 hc p =
      ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
        (I := I)).toHom p.1 *
        ((𝔨 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
          (I := I)).toHom p.2 := by
  rw [idealProdContinuousMulEquiv, ContMDiffMonoidMorphism.noncommCoprodContinuousMulEquiv_apply,
    ImmersedLieSubgroupData.toContMDiffMonoidMorphism_apply,
    ImmersedLieSubgroupData.toContMDiffMonoidMorphism_apply]

/-- *A simply connected Lie group splits along its centre and derived algebra.* If the centre
$`\mathfrak{z}` and the derived algebra $`[\mathfrak{g}, \mathfrak{g}]` of the Lie algebra of a
simply connected Lie group {lean}`G` are complementary, as they are for the Lie algebra of a compact
Lie group
({name (scope := "TauCeti.Geometry.Lie.Adjoint.Compact")}`TauCeti.Lie.isCompl_center_derivedSeries_one_of_compactSpace`),
then {lean}`G` is, as a topological group, the product of the commutative subgroup integrating the
centre $`\mathfrak{z}` of the Lie algebra
({forward}`TauCeti.Lie.commute_integralLeafSubgroupData_center`) and the subgroup integrating
$`[\mathfrak{g}, \mathfrak{g}]`. -/
def centerProdDerivedContinuousMulEquiv
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X ×
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X
      ≃ₜ* G :=
  idealProdContinuousMulEquiv _ _ hc

@[simp]
theorem centerProdDerivedContinuousMulEquiv_apply
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1))
    (p : ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X ×
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) :
    centerProdDerivedContinuousMulEquiv hc p =
      ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
          (I := I)).toHom p.1 *
        ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
          LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
            (I := I)).toHom p.2 :=
  idealProdContinuousMulEquiv_apply _ _ hc p

omit [SimplyConnectedSpace G] in
/-- The integral leaf subgroup of the centre $`\mathfrak{z}` of the Lie algebra, the first factor of
{name}`TauCeti.Lie.centerProdDerivedContinuousMulEquiv`, is commutative. -/
theorem commute_integralLeafSubgroupData_center
    (x y : ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) :
    Commute x y :=
  -- The centre is a Lie ideal; coerced to a Lie subalgebra it has the same carrier and bracket by
  -- definition, so Mathlib's `IsLieAbelian` instance for the centre applies to it unchanged.
  have : IsLieAbelian ↥(LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)) :=
    inferInstanceAs (IsLieAbelian (LieAlgebra.center ℝ (LeftInvariantDerivation I G)))
  LieSubalgebra.commute_integralLeafSubgroupData_of_isLieAbelian _ x y

/-- *The subgroup integrating the centre is central.* If the centre $`\mathfrak{z}` and the derived
algebra $`[\mathfrak{g}, \mathfrak{g}]` of the Lie algebra of a simply connected Lie group {lean}`G`
are complementary, the integral leaf subgroup of $`\mathfrak{z}` lies in the centre of {lean}`G`. -/
theorem integralLeafSubgroupData_center_toHom_mem_center
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1))
    (a : ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) :
    ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).toHom a ∈
      Subgroup.center G := by
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  obtain ⟨p, rfl⟩ := (centerProdDerivedContinuousMulEquiv hc).surjective g
  rw [centerProdDerivedContinuousMulEquiv_apply]
  exact (((commute_integralLeafSubgroupData_center p.1 a).map _).mul_left
    (LieIdeal.commute_integralLeafSubgroupData_of_disjoint _ _ hc.disjoint a p.2).symm).eq

omit [SimplyConnectedSpace G] in
/-- The Lie map of the subgroup integrating $`[\mathfrak{g}, \mathfrak{g}]` has range
$`[\mathfrak{g}, \mathfrak{g}]`. -/
private theorem range_lieMap_integralLeafSubgroupData_derivedSeries :
    LinearMap.range (lieMap ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
        (I := I)).toContMDiffMonoidMorphism).toLinearMap =
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toSubmodule := by
  rw [LieSubalgebra.range_lieMap_integralLeafSubgroupData, LieIdeal.toLieSubalgebra_toSubmodule]

omit [SimplyConnectedSpace G] in
/-- *The subgroup integrating $`[\mathfrak{g}, \mathfrak{g}]` has centreless Lie algebra* when
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`. -/
theorem center_eq_bot_integralLeafSubgroupData_derivedSeries
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    LieAlgebra.center ℝ (LeftInvariantDerivation
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).I'
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) =
      ⊥ :=
  LieHom.center_eq_bot_of_range_eq_of_isCompl _
    (ImmersedLieSubgroupData.injective_lieMap_toContMDiffMonoidMorphism _) _
    range_lieMap_integralLeafSubgroupData_derivedSeries hc

omit [SimplyConnectedSpace G] in
/-- *The subgroup integrating $`[\mathfrak{g}, \mathfrak{g}]` has perfect Lie algebra* when
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`. -/
theorem derivedSeries_one_eq_top_integralLeafSubgroupData_derivedSeries
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).I'
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) 1 =
      ⊤ :=
  LieHom.derivedSeries_one_eq_top_of_range_eq_of_sup_eq_top _
    (ImmersedLieSubgroupData.injective_lieMap_toContMDiffMonoidMorphism _)
    range_lieMap_integralLeafSubgroupData_derivedSeries hc.sup_eq_top

/-- *The subgroup integrating $`[\mathfrak{g}, \mathfrak{g}]` is simply connected* when
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`, as the second factor of
{name}`TauCeti.Lie.centerProdDerivedContinuousMulEquiv`. -/
theorem simplyConnectedSpace_integralLeafSubgroupData_derivedSeries
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    SimplyConnectedSpace ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X :=
  (simplyConnectedSpace_prod_iff.mp
    (centerProdDerivedContinuousMulEquiv hc).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace).2

/-! ### The centre factor is the centre of the Lie algebra -/

section Center

variable [T2Space G]

/-- The Lie map of the inclusion of the integral leaf subgroup of the centre $`\mathfrak{z}` is a
linear isomorphism from its Lie algebra onto $`\mathfrak{z}`. -/
private def centerFactorLieEquiv :
    let A := (LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)
    LeftInvariantDerivation A.I' A.X ≃ₗ[ℝ]
      (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule :=
  let A := (LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
    LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)
  (LinearEquiv.ofInjective _ A.injective_lieMap_toContMDiffMonoidMorphism).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LieSubalgebra.range_lieMap_integralLeafSubgroupData,
        LieIdeal.toLieSubalgebra_toSubmodule]))

omit [SimplyConnectedSpace G] [T2Space G] in
private theorem lieMap_centerFactorLieEquiv_symm
    (z : (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule) :
    lieMap ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
        (I := I)).toContMDiffMonoidMorphism ((centerFactorLieEquiv (I := I) (G := G)).symm z) =
      z :=
  congrArg Subtype.val ((centerFactorLieEquiv (I := I) (G := G)).apply_symm_apply z)

omit [SimplyConnectedSpace G] [T2Space G] in
/-- The integral leaf subgroup of the centre is Hausdorff, as a Lie group. -/
private theorem t2Space_centerFactor :
    T2Space ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X :=
  ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
    LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
      (I := I)).I'.t2Space_of_lieGroup ∞

omit [SimplyConnectedSpace G] [T2Space G] in
/-- The integral leaf subgroup of the centre is commutative. -/
private theorem isMulCommutative_centerFactor :
    IsMulCommutative ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X :=
  ⟨⟨fun x y ↦ (commute_integralLeafSubgroupData_center x y).eq⟩⟩

attribute [local instance] t2Space_centerFactor isMulCommutative_centerFactor

omit [T2Space G] in
/-- The integral leaf subgroup of the centre is simply connected, as a factor of {lean}`G`. -/
private theorem simplyConnectedSpace_centerFactor
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    SimplyConnectedSpace ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X :=
  (simplyConnectedSpace_prod_iff.mp
    (centerProdDerivedContinuousMulEquiv hc).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace).1

/-- The first factor of {name}`TauCeti.Lie.centerProdDerivedContinuousMulEquiv`, the integral leaf
subgroup of the centre $`\mathfrak{z}`, is the vector group $`\mathfrak{z}` through its exponential:
it is a simply connected commutative Lie group ({name}`TauCeti.lieExpContinuousAddEquiv`) whose Lie
algebra is carried onto $`\mathfrak{z}` by the Lie map of its inclusion. -/
private def centerFactorContinuousMulEquiv
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    Multiplicative (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule ≃ₜ*
      ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X :=
  let A := (LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
    LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)
  have := simplyConnectedSpace_centerFactor hc
  have : FiniteDimensional ℝ (LeftInvariantDerivation A.I' A.X) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := A.I') (n := ∞) (by simp) (1 : A.X))
  ((centerFactorLieEquiv (I := I) (G := G)).toContinuousLinearEquiv.symm.toContinuousAddEquiv.trans
    (lieExpContinuousAddEquiv (I := A.I') (G := A.X))).toMultiplicative.trans
    (ContinuousMulEquiv.multiplicativeAdditive A.X)

/-- The centre factor carries $`z \in \mathfrak{z}` to $`\exp z`. -/
private theorem toHom_centerFactorContinuousMulEquiv
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1))
    (z : Multiplicative (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule) :
    ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).toHom
        (centerFactorContinuousMulEquiv hc z) =
      lieExp (I := I) (z.toAdd : LeftInvariantDerivation I G) := by
  have := simplyConnectedSpace_centerFactor hc
  -- The exponential of the centre factor, pushed into `G`, is `exp` of the image under the Lie
  -- map of the inclusion (`map_lieExp`), and that Lie map inverts the linear isomorphism onto `𝔷`.
  simp [centerFactorContinuousMulEquiv, lieMap_centerFactorLieEquiv_symm]

/-- *The centre factor of a simply connected Lie group is the centre of its Lie algebra.* If the
centre $`\mathfrak{z}` and the derived algebra $`[\mathfrak{g}, \mathfrak{g}]` of the Lie algebra of
a simply connected Lie group {lean}`G` are complementary, then $`(z, k) \mapsto \exp z \cdot k`
identifies the product of the vector group $`\mathfrak{z}` with the subgroup integrating
$`[\mathfrak{g}, \mathfrak{g}]` with {lean}`G`, as a topological group
({forward}`TauCeti.Lie.lieExpCenterProdDerivedContinuousMulEquiv_apply`). The first factor of
{name}`TauCeti.Lie.centerProdDerivedContinuousMulEquiv` is a simply connected commutative Lie group
with Lie algebra $`\mathfrak{z}`, so its exponential is an isomorphism from $`\mathfrak{z}`
({name}`TauCeti.lieExpContinuousAddEquiv`). -/
def lieExpCenterProdDerivedContinuousMulEquiv
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1)) :
    Multiplicative (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule ×
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X
      ≃ₜ* G :=
  ((centerFactorContinuousMulEquiv hc).prodCongr (ContinuousMulEquiv.refl _)).trans
    (centerProdDerivedContinuousMulEquiv hc)

@[simp]
theorem lieExpCenterProdDerivedContinuousMulEquiv_apply
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1))
    (p : Multiplicative (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule ×
      ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) :
    lieExpCenterProdDerivedContinuousMulEquiv hc p =
      lieExp (I := I) (p.1.toAdd : LeftInvariantDerivation I G) *
        ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
          LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
            (I := I)).toHom p.2 := by
  simp only [lieExpCenterProdDerivedContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.prodCongr_apply, ContinuousMulEquiv.refl_apply,
    centerProdDerivedContinuousMulEquiv_apply]
  exact congrArg (· * _) (toHom_centerFactorContinuousMulEquiv hc p.1)

@[simp]
theorem lieExpCenterProdDerivedContinuousMulEquiv_symm_apply_lieExp_mul
    (hc : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1))
    (z : (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule)
    (k : ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData (I := I)).X) :
    (lieExpCenterProdDerivedContinuousMulEquiv hc).symm
        (lieExp (I := I) (z : LeftInvariantDerivation I G) *
          ((LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1 :
            LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroupData
              (I := I)).toHom k) =
      (Multiplicative.ofAdd z, k) := by
  rw [ContinuousMulEquiv.symm_apply_eq, lieExpCenterProdDerivedContinuousMulEquiv_apply,
    toAdd_ofAdd]

end Center

end Ideal

end TauCeti.Lie
