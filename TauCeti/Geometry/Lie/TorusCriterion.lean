/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
public import TauCeti.AlgebraicTopology.Sphere.PointedMap
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane
public import TauCeti.Geometry.Lie.Adjoint.Compact
public import TauCeti.Geometry.Lie.CartanThreeForm
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
public import TauCeti.Geometry.Lie.Exponential.Commute
public import TauCeti.Geometry.Lie.Integration
public import TauCeti.Geometry.Lie.ModelTransport
public import TauCeti.RepresentationTheory.SU2.LieGroup
import TauCeti.Analysis.Complex.Circle.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus criterion for compact Lie groups

A compact connected Lie group is aspherical exactly when it is a torus $`(S^1)^r`
({forward}`TauCeti.Lie.isAspherical_iff_exists_continuousMulEquiv_torus`).

A torus is aspherical, so the content is the converse. It rests on a homomorphism detected by the
Cartan three-form. Let $`G` be a compact Lie group whose Lie algebra $`\mathfrak{g}` is not abelian.
Then $`\mathfrak{g}` contains a copy of $`\mathfrak{so}(3) \cong \mathfrak{su}(2)`
({name}`TauCeti.Lie.exists_injective_lieHom_soThree_of_compactSpace`). Since $`\operatorname{SU}(2)`
is simply connected, the inclusion $`\mathfrak{su}(2) \to \mathfrak{g}` integrates to a smooth
homomorphism $`\varphi : \operatorname{SU}(2) \to G` ({name}`LieHom.integrate`) with injective
differential. Transport a positive-definite invariant form of $`\mathfrak{g}` to the tangent space
at the identity. Its Cartan three-form $`B(\cdot, [\cdot, \cdot])` pulls back along $`d\varphi` to a
nonzero form on the three-dimensional $`\mathfrak{su}(2)`: on $`y, z` with $`[y, z] = x \ne 0` it
takes the value $`B(d\varphi(x), d\varphi(x)) > 0`. So $`\varphi` is not null-homotopic
({name}`ContMDiffMonoidMorphism.not_nullhomotopic_of_injective_lieMap`,
{forward}`TauCeti.Lie.exists_not_nullhomotopic_of_not_isLieAbelian`).

Since $`\operatorname{SU}(2)` is the three-sphere ({name}`TauCeti.SU2.homeomorphSphere`), $`\varphi`
is a map $`S^3 \to G` that is not null-homotopic. So $`\pi_3(G)` is nontrivial, and $`G` is not
aspherical ({forward}`TauCeti.Lie.not_isAspherical_of_not_isLieAbelian`). Conversely, the Lie
algebra of an aspherical compact Lie group is abelian. If $`G` is moreover connected, it is then
commutative, and so a torus ({name}`TauCeti.nonempty_continuousMulEquiv_pi_circle`).

This route detects a copy of $`\operatorname{SU}(2)` inside $`G` directly. It does not pass through
the finite covering $`T \times K \to G` by a torus and a simply connected semisimple group.

The Lie group structure is needed. The product $`\mathbb{N} \to S^1` of countably many circles is a
compact connected commutative topological group, and it is aspherical, but it is not a torus: it has
infinitely many elements of order two, while $`(S^1)^r` has only finitely many
({name}`Circle.not_exists_continuousMulEquiv_pi_fin`). So the criterion fails for it
({forward}`TauCeti.Lie.not_forall_isAspherical_iff_exists_continuousMulEquiv_torus`).

The integration of Lie-algebra homomorphisms ({name}`LieHom.integrate`) is available for Lie groups
modelled without boundary on a finite-dimensional space in the lowest universe, so the statement
about $`\operatorname{SU}(2) \to G` carries these hypotheses. The later statements hold for every
model with corners on such a space: a Lie group is also a Lie group modelled on the vector space
itself, with the same topology, group and Lie algebra
({name}`TauCeti.BoundarylessModel.interiorLieEquiv`). As for
{name}`TauCeti.GLSpecialUnitary.embeddedLieSubgroupData`, $`\operatorname{GL}(2, \mathbb{C})`
carries the operator-norm topology of matrices.

## Main results

* {forward}`TauCeti.Lie.exists_not_nullhomotopic_of_not_isLieAbelian`: a compact Lie group with
  non-abelian Lie algebra receives a smooth homomorphism from $`\operatorname{SU}(2)` that is not
  null-homotopic.
* {forward}`TauCeti.Lie.not_isAspherical_of_not_isLieAbelian`: a compact Lie group with non-abelian
  Lie algebra is not aspherical.
* {forward}`TauCeti.Lie.isLieAbelian_of_isAspherical`: an aspherical compact Lie group has abelian
  Lie algebra.
* {forward}`TauCeti.Lie.isMulCommutative_of_isAspherical`: an aspherical compact connected Lie group
  is commutative.
* {forward}`TauCeti.Lie.isAspherical_iff_exists_continuousMulEquiv_torus`: *the torus criterion*.
* {forward}`TauCeti.Lie.not_forall_isAspherical_iff_exists_continuousMulEquiv_torus`: the criterion
  fails for the compact connected group $`\mathbb{N} \to S^1`, which is not a Lie group.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Example 6.30 and the proof of
  Proposition 6.31).
* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281, §1.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter V.
-/

public section

noncomputable section

open Metric LieAlgebra
open scoped ContDiff Manifold

namespace TauCeti

namespace Lie

-- Use the operator-norm topology under which `GL(2, ℂ)` is a Lie group, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] [CompactSpace G]

/-- *A compact Lie group with non-abelian Lie algebra receives an essential
$`\operatorname{SU}(2)`.* If the Lie algebra of a compact Lie group {lean}`G` is not abelian, some
smooth homomorphism $`\operatorname{SU}(2) \to G` is not null-homotopic. It integrates an injective
homomorphism $`\mathfrak{su}(2) \cong \mathfrak{so}(3) \to \mathfrak{g}`, and the Cartan three-form
of a positive-definite invariant form of $`\mathfrak{g}` detects it. -/
theorem exists_not_nullhomotopic_of_not_isLieAbelian {H : Type} [TopologicalSpace H]
    [ChartedSpace H G] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LieGroup I ∞ G]
    (hG : ¬IsLieAbelian (LeftInvariantDerivation I G)) :
    ∃ φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
        (GLSpecialUnitary (Fin 2) ℂ) G,
      ¬(ContinuousMap.ofClass φ).Nullhomotopic := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  obtain ⟨f, hf⟩ := exists_injective_lieHom_soThree_of_compactSpace (I := I) (G := G) hG
  let ψ := f.comp SU2.nativeLieEquivSoThree.toLieHom
  have hψ : Function.Injective ψ := hf.comp SU2.nativeLieEquivSoThree.injective
  refine ⟨ψ.integrate, ψ.integrate.not_nullhomotopic_of_injective_lieMap SU2.finrank_lieAlgebra
    SU2.not_isLieAbelian_leftInvariantDerivation ?_⟩
  rw [LieHom.lieMap_integrate]
  exact hψ

variable {H : Type*} [TopologicalSpace H] [ChartedSpace H G]

section Transport

attribute [local instance] BoundarylessModel.interiorChartedSpace

/-- *A compact Lie group with non-abelian Lie algebra is not aspherical.* Read on a boundaryless
model, it receives a homomorphism from $`\operatorname{SU}(2) \cong S^3` that is not null-homotopic
({name}`TauCeti.Lie.exists_not_nullhomotopic_of_not_isLieAbelian`), so its third homotopy group is
nontrivial. -/
theorem not_isAspherical_of_not_isLieAbelian {I : ModelWithCorners ℝ E H} [LieGroup I ∞ G]
    (hG : ¬IsLieAbelian (LeftInvariantDerivation I G)) (g : G) : ¬IsAspherical G g := by
  intro hasph
  -- Pass to the copy of `G` modelled on `E`, whose Lie algebra is that of `G`.
  have hG' : ¬IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, E) (BoundarylessModel I G)) :=
    fun h ↦ hG ((BoundarylessModel.interiorLieEquiv I (M := G)).injective.isLieAbelian h)
  obtain ⟨φ, hφ⟩ := exists_not_nullhomotopic_of_not_isLieAbelian hG'
  -- Read `φ` as a map out of `S³`; it is null-homotopic since `π₃` vanishes.
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, BoundarylessModel I G) :=
    (ContinuousMap.ofClass φ).comp
      ⟨SU2.homeomorphSphere.symm, SU2.homeomorphSphere.symm.continuous⟩
  have hf := ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup (n := 3) f
    ((hasph.of_homotopyEquiv (BoundarylessModel.homeomorph I G).toHomotopyEquiv
      _).subsingleton_homotopyGroup 1)
  have hφf : (ContinuousMap.ofClass φ) =
      f.comp ⟨SU2.homeomorphSphere, SU2.homeomorphSphere.continuous⟩ := by
    ext k
    exact congrArg φ (SU2.homeomorphSphere.symm_apply_apply k).symm
  exact hφ (hφf ▸ hf.comp_left _)

end Transport

/-- *An aspherical compact Lie group has abelian Lie algebra.* -/
theorem isLieAbelian_of_isAspherical {I : ModelWithCorners ℝ E H} [LieGroup I ∞ G] {g : G}
    (hG : IsAspherical G g) : IsLieAbelian (LeftInvariantDerivation I G) :=
  not_not.mp fun h ↦ not_isAspherical_of_not_isLieAbelian h g hG

variable (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

include I in
/-- *An aspherical compact connected Lie group is commutative*: its Lie algebra is abelian
({name}`TauCeti.Lie.isLieAbelian_of_isAspherical`), and a connected Lie group with abelian Lie
algebra is commutative ({name}`TauCeti.Lie.isMulCommutative_of_isLieAbelian`). -/
theorem isMulCommutative_of_isAspherical [PreconnectedSpace G] {g : G} (hG : IsAspherical G g) :
    IsMulCommutative G :=
  have := isLieAbelian_of_isAspherical (I := I) hG
  isMulCommutative_of_isLieAbelian I

include I in
/-- *The torus criterion.* A compact connected Lie group is aspherical, at any base point,
exactly when it is isomorphic, as a topological group, to a torus $`(S^1)^r`. An aspherical one is
commutative ({name}`TauCeti.Lie.isMulCommutative_of_isAspherical`), hence a torus
({name}`TauCeti.nonempty_continuousMulEquiv_pi_circle`); every torus is aspherical
({name}`Circle.isAspherical_pi`). -/
theorem isAspherical_iff_exists_continuousMulEquiv_torus [ConnectedSpace G] {g : G} :
    IsAspherical G g ↔ ∃ r : ℕ, Nonempty (G ≃ₜ* (Fin r → Circle)) := by
  refine ⟨fun hG ↦ ?_, fun ⟨r, ⟨e⟩⟩ ↦ ?_⟩
  · have := isMulCommutative_of_isAspherical I hG
    exact ⟨_, nonempty_continuousMulEquiv_pi_circle (I := I)⟩
  · exact (Circle.isAspherical_pi 1).of_homotopyEquiv e.toHomeomorph.symm.toHomotopyEquiv g

/-- *The torus criterion needs the Lie group hypothesis.* The product $`\mathbb{N} \to S^1` of
countably many circles is a compact connected commutative topological group which is aspherical
({name}`Circle.isAspherical_pi`) but not isomorphic to any torus $`(S^1)^r`
({name}`Circle.not_exists_continuousMulEquiv_pi_fin`). So the equivalence of
{name}`TauCeti.Lie.isAspherical_iff_exists_continuousMulEquiv_torus` fails for compact connected
commutative topological groups in general. -/
theorem not_forall_isAspherical_iff_exists_continuousMulEquiv_torus :
    ¬∀ (G : Type) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G] [CompactSpace G]
      [ConnectedSpace G] (g : G), IsAspherical G g ↔ ∃ r : ℕ, Nonempty (G ≃ₜ* (Fin r → Circle)) :=
  fun h ↦ Circle.not_exists_continuousMulEquiv_pi_fin
    ((h (ℕ → Circle) 1).1 (Circle.isAspherical_pi 1))

end Lie

end TauCeti
