/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.LieAlgebra
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.CartanThreeForm
import TauCeti.Geometry.Lie.Exponential.Commute
import TauCeti.Geometry.Lie.Integration
import TauCeti.Geometry.Lie.ModelTransport
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The third homotopy group of a compact Lie group

A compact Lie group $`G` whose Lie algebra is not abelian has nontrivial third homotopy group
({forward}`TauCeti.Lie.nontrivial_homotopyGroup_three`). Consequently a compact connected Lie group
with trivial third homotopy group is a torus
({forward}`TauCeti.Lie.nonempty_continuousMulEquiv_pi_circle_of_subsingleton_homotopyGroup_three`).

The nontrivial class is represented by a homomorphism out of $`\operatorname{Spin}(3) \cong S^3`.

* The Lie algebra of $`G` contains a copy of $`\operatorname{so}(3)` as soon as it is not abelian
  ({name}`TauCeti.Lie.exists_injective_lieHom_soThree_of_compactSpace`), and $`\operatorname{so}(3)`
  is the Lie algebra of $`\operatorname{Spin}(3)`
  ({name}`TauCeti.CliffordAlgebra.realSpinLieEquivSo`). Since $`\operatorname{Spin}(3)` is simply
  connected, the inclusion integrates to a smooth homomorphism
  $`\varphi : \operatorname{Spin}(3) \to G` with injective differential ({name}`LieHom.integrate`).
* The Lie algebra of $`\operatorname{Spin}(3)` is not abelian, so a homomorphism out of
  $`\operatorname{Spin}(3)` with injective differential is detected by the Cartan three-form
  $`B(\cdot, [\cdot, \cdot])` of a positive-definite invariant form $`B` of $`G`: it pulls back
  along $`\varphi` to a nonzero top form, and $`\varphi` is not null-homotopic
  ({name}`ContMDiffMonoidMorphism.not_nullhomotopic_of_injective_lieMap`).
* $`\operatorname{Spin}(3)` is homeomorphic to the unit sphere $`S^3` of $`\mathbb{R}^4`, so
  $`\varphi` gives a map $`S^3 \to G`, based at any chosen $`g \in G` after a left translation,
  which is not null-homotopic. Its class in $`\pi_3(G, g)` is therefore nontrivial
  ({name}`HomotopyGroup.nontrivial_of_not_nullhomotopic`).

The integration step asks the model of $`G` to be boundaryless and to live in the lowest universe,
as {name}`LieHom.integrate` does.

Conversely, if $`\pi_3(G, g)` is trivial, the Lie algebra of $`G` is abelian, so for connected $`G`
the group itself is commutative ({name}`ContMDiffMonoidMorphism.commute_of_lie_lieMap_eq_zero`),
hence a product of circles ({name}`TauCeti.nonempty_continuousMulEquiv_pi_circle`).

## Main results

* {forward}`TauCeti.Lie.exists_contMDiffMonoidMorphism_realSpinThree_not_nullhomotopic`: a compact
  Lie group with non-abelian Lie algebra receives a smooth homomorphism from
  $`\operatorname{Spin}(3)` with injective differential which is not null-homotopic.
* {forward}`TauCeti.Lie.nontrivial_homotopyGroup_three`: such a group has nontrivial $`\pi_3`.
* {forward}`TauCeti.Lie.nontrivial_homotopyGroup_three_of_not_isMulCommutative`: so has a
  noncommutative compact connected Lie group, for any model with corners.
* {forward}`TauCeti.Lie.nonempty_continuousMulEquiv_pi_circle_of_subsingleton_homotopyGroup_three`:
  a compact connected Lie group with trivial $`\pi_3` is a torus.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4, proof of Proposition 6.31.
* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281, §1.
* E. Meinrenken, _Lie groups and Lie algebras_, lecture notes, §§8 and 12.
-/

public section

open scoped ContDiff Manifold
open LieAlgebra Metric TauCeti.CliffordAlgebra _root_.CliffordAlgebra

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

/-- *A compact Lie group with non-abelian Lie algebra receives an essential homomorphism from
$`\operatorname{Spin}(3)`.* It is a smooth homomorphism with injective differential which is not
null-homotopic. -/
theorem exists_contMDiffMonoidMorphism_realSpinThree_not_nullhomotopic
    (hG : ¬IsLieAbelian (LeftInvariantDerivation I G)) :
    ∃ φ : ContMDiffMonoidMorphism 𝓘(ℝ, realSpinLieModel 3) I ∞
        (spinGroup (realCliffordForm 3 0)) G,
      Function.Injective (lieMap φ) ∧
        ¬(ContinuousMap.ofClass φ).Nullhomotopic := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : SecondCountableTopology (spinGroup (realCliffordForm 3 0)) :=
    have := (𝓘(ℝ, realSpinLieModel 3)).secondCountableTopology
    ChartedSpace.secondCountable_of_sigmaCompact (realSpinLieModel 3) _
  have : SimplyConnectedSpace (spinGroup (realCliffordForm 3 0)) :=
    simplyConnectedSpace_realCliffordSpinGroupZero_three
  obtain ⟨f, hf⟩ := exists_injective_lieHom_soThree_of_compactSpace hG
  let φ := (f.comp (realSpinLieEquivSo 3).toLieHom).integrate
  have hφ : Function.Injective (lieMap φ) := by
    rw [LieHom.lieMap_integrate]
    exact hf.comp (realSpinLieEquivSo 3).injective
  refine ⟨φ, hφ, φ.not_nullhomotopic_of_injective_lieMap ?_
    (fun h ↦ not_isLieAbelian_so_three ((realSpinLieEquivSo 3).symm.injective.isLieAbelian h)) hφ⟩
  rw [← finrank_leftInvariantDerivation_eq_modelVectorSpace
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, realSpinLieModel 3)) (n := ∞) (by simp)
      (1 : spinGroup (realCliffordForm 3 0))),
    (realSpinLieEquivSo 3).toLinearEquiv.finrank_eq, finrank_so_three]

/-- *A compact Lie group with non-abelian Lie algebra has nontrivial third homotopy group*, at every
base point. The nontrivial class is that of an essential homomorphism
$`\operatorname{Spin}(3) \to G`
({name}`TauCeti.Lie.exists_contMDiffMonoidMorphism_realSpinThree_not_nullhomotopic`), read on the
sphere $`S^3 \cong \operatorname{Spin}(3)` and translated to the base point. -/
theorem nontrivial_homotopyGroup_three (hG : ¬IsLieAbelian (LeftInvariantDerivation I G))
    (g : G) : Nontrivial (HomotopyGroup (Fin 3) G g) := by
  obtain ⟨φ, -, hφ⟩ := exists_contMDiffMonoidMorphism_realSpinThree_not_nullhomotopic hG
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The composite `S³ ≃ₜ Spin(3) → G`, translated in `G` so that the north pole goes to `g`.
  let h : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ≃ₜ spinGroup (realCliffordForm 3 0) :=
    (sphereHomeomorphOfFinrankEq (by simp [Quaternion.finrank_eq_four])).trans
      realSpinThreeHomeomorphQuaternionSphere.symm
  let t := Homeomorph.mulLeft (g * (φ (h (sphereNorthPole 3)))⁻¹)
  let r : C(sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, G) :=
    t.toContinuousMap.comp ((ContinuousMap.ofClass φ).comp h.toContinuousMap)
  have hr : r (sphereNorthPole 3) = g := by simp [r, t]
  have hrφ : (ContinuousMap.ofClass φ) =
      t.symm.toContinuousMap.comp (r.comp h.symm.toContinuousMap) := by
    ext s
    simp [r]
  refine hr ▸ HomotopyGroup.nontrivial_of_not_nullhomotopic r fun hn ↦ hφ ?_
  rw [hrφ]
  exact (hn.comp_left _).comp_right _

section Transport

attribute [local instance] BoundarylessModel.interiorChartedSpace

omit [I.Boundaryless] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- *A noncommutative compact connected Lie group has nontrivial third homotopy group*, at every
base point, for a Lie group modelled with corners on any finite-dimensional real normed space in
the lowest universe. -/
theorem nontrivial_homotopyGroup_three_of_not_isMulCommutative {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E H'} [ChartedSpace H' G] [LieGroup J ∞ G] [PreconnectedSpace G]
    (hG : ¬IsMulCommutative G) (g : G) : Nontrivial (HomotopyGroup (Fin 3) G g) := by
  -- A connected Lie group with abelian Lie algebra is commutative, so the Lie algebra of `G` is not
  -- abelian, and neither is that of its copy modelled on `E` itself, which has the same topology.
  have hab : ¬IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, E) (BoundarylessModel J G)) := fun h ↦
    hG (have : IsLieAbelian (LeftInvariantDerivation J G) :=
      (BoundarylessModel.interiorLieEquiv J (M := G)).injective.isLieAbelian h
    isMulCommutative_of_isLieAbelian J)
  have := nontrivial_homotopyGroup_three hab (BoundarylessModel.homeomorph J G g)
  exact (HomotopyGroup.homeomorphEquiv (BoundarylessModel.homeomorph J G) g).nontrivial

end Transport

include I in
/-- *A compact connected Lie group with trivial third homotopy group is a torus*: it is
isomorphic, as a topological group, to a product of circles, one for each dimension. -/
theorem nonempty_continuousMulEquiv_pi_circle_of_subsingleton_homotopyGroup_three
    [ConnectedSpace G] (g : G) [Subsingleton (HomotopyGroup (Fin 3) G g)] :
    Nonempty (G ≃ₜ* (Fin (Module.finrank ℝ E) → Circle)) := by
  have hab : IsLieAbelian (LeftInvariantDerivation I G) := by
    by_contra hG
    have := nontrivial_homotopyGroup_three hG g
    exact not_subsingleton (HomotopyGroup (Fin 3) G g) inferInstance
  have : IsMulCommutative G := ⟨⟨fun a b ↦ by
    simpa only [ContMDiffMonoidMorphism.coe_id, id_eq] using
      ((ContMDiffMonoidMorphism.id (I := I) (G := G)).commute_of_lie_lieMap_eq_zero
        ContMDiffMonoidMorphism.id (fun X Y ↦ by simp [lieMap_id, hab.trivial]) a b).eq⟩⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  exact nonempty_continuousMulEquiv_pi_circle (I := I)

end TauCeti.Lie
