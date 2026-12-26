/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.RepresentationTheory.SU2.StandardBasis
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.RepresentationTheory.SU2.NormalSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{SU}(2)` as a compact simply connected Lie group

The special unitary subgroup {lean}`TauCeti.GLSpecialUnitary (Fin 2) ℂ` of the real Lie group
$`\operatorname{GL}(2, \mathbb{C})` is closed, so the closed-subgroup theorem makes it a Lie group
modelled on its Lie algebra $`\mathfrak{su}(2)` ({name}`TauCeti.SU2.lieAlgebra`), with smooth
inclusion into $`\operatorname{GL}(2, \mathbb{C})`
({name}`TauCeti.GLSpecialUnitary.embeddedLieSubgroupData`, for all special unitary groups). This
file records the facts about this Lie group that are needed to integrate Lie-algebra homomorphisms
out of $`\mathfrak{su}(2)` and to read the result as a map out of the three-sphere.

As a topological group the subgroup of $`\operatorname{GL}(2, \mathbb{C})` is the matrix special
unitary group ({name}`TauCeti.GLSpecialUnitary.continuousMulEquiv`), which is compact and is the
group of unit quaternions. So $`\operatorname{SU}(2)` is homeomorphic to the unit sphere of
$`\mathbb{R}^4` ({forward}`TauCeti.SU2.homeomorphSphere`), and it is simply connected
({forward}`TauCeti.SU2.instSimplyConnectedSpace`). Its native Lie algebra, made of its own
left-invariant derivations, is identified with $`\mathfrak{su}(2)` by the differential of the
inclusion ({forward}`TauCeti.SU2.nativeLieEquiv`), and $`\mathfrak{su}(2)` is three-dimensional.
Composing with {name}`TauCeti.suTwoLieEquivSoThree` identifies it with $`\operatorname{so}(3)`
({forward}`TauCeti.SU2.nativeLieEquivSoThree`).

The element $`\operatorname{diag}(i, -i)` of the native Lie algebra
({forward}`TauCeti.SU2.torusGenerator`) generates the diagonal torus
$`\operatorname{diag}(e^{is}, e^{-is})` of $`\operatorname{SU}(2)`. So a smooth homomorphism
$`\varphi` out of $`\operatorname{SU}(2)` sends the diagonal torus to the one-parameter subgroup of
$`d\varphi(\operatorname{diag}(i, -i))`, which has period $`2\pi`. If
$`d\varphi(\operatorname{diag}(i, -i)) \ne 0`, then $`\varphi` is not trivial, so its kernel lies in
the center $`\{1, -1\}` of $`\operatorname{SU}(2)` ({name}`TauCeti.SU2.ker_le_center`).

The Lie group $`\operatorname{GL}(2, \mathbb{C})` and its Lie algebra use the topology of the
operator norm on matrices, {name}`Matrix.linftyOpTopologicalSpace`, as in
{module}`TauCeti.RepresentationTheory.SU2.StandardBasis`. It is the entrywise topology by
definition, but not syntactically, so the topological facts are proved for the entrywise topology
first and then used under the operator-norm instances.

## Main definitions

* {forward}`TauCeti.SU2.homeomorphSphere`: $`\operatorname{SU}(2)` is homeomorphic to the unit
  sphere of $`\mathbb{R}^4`, with
  {forward (full := TauCeti.SU2.coe_homeomorphSphere_apply)}`coe_homeomorphSphere_apply` and
  {forward (full := TauCeti.SU2.coe_homeomorphSphere_symm_apply)}`coe_homeomorphSphere_symm_apply`
  giving its coordinates.
* {forward}`TauCeti.SU2.nativeLieEquiv`: the native Lie algebra of $`\operatorname{SU}(2)` is
  $`\mathfrak{su}(2)`.
* {forward}`TauCeti.SU2.nativeLieEquivSoThree`: the native Lie algebra of $`\operatorname{SU}(2)` is
  $`\operatorname{so}(3)`.
* {forward}`TauCeti.SU2.torusGenerator`: the element $`\operatorname{diag}(i, -i)` of the native Lie
  algebra of $`\operatorname{SU}(2)`.

## Main results

* {forward}`TauCeti.SU2.instSimplyConnectedSpace`: $`\operatorname{SU}(2)` is simply connected.
* {forward}`TauCeti.SU2.not_isLieAbelian_leftInvariantDerivation`: the native Lie algebra of
  $`\operatorname{SU}(2)` is not abelian.
* {forward}`TauCeti.SU2.lieExp_smul_torusGenerator`:
  $`\exp(s \operatorname{diag}(i, -i)) = \operatorname{diag}(e^{is}, e^{-is})`.
* {forward}`ContMDiffMonoidMorphism.map_torusExp`: a smooth homomorphism $`\varphi` out of
  $`\operatorname{SU}(2)` sends the diagonal torus to the one-parameter subgroup of
  $`d\varphi(\operatorname{diag}(i, -i))`.
* {forward}`ContMDiffMonoidMorphism.lieExp_two_pi_smul_lieMap_torusGenerator`: that one-parameter
  subgroup has period $`2\pi`, so $`\exp(2\pi \, d\varphi(\operatorname{diag}(i, -i))) = 1`.
* {forward}`ContMDiffMonoidMorphism.ker_le_center_of_lieMap_ne_zero`: if
  $`d\varphi(\operatorname{diag}(i, -i)) \ne 0`, the kernel of $`\varphi` lies in the center
  $`\{1, -1\}` of $`\operatorname{SU}(2)`.
-/

public section

noncomputable section

open Metric
open scoped ContDiff Manifold

namespace TauCeti

namespace SU2

/-- *$`\operatorname{SU}(2)` is the three-sphere.* The special unitary subgroup of
$`\operatorname{GL}(2, \mathbb{C})` is homeomorphic to the unit sphere of $`\mathbb{R}^4`, through
the matrix special unitary group, the unit quaternions and the standard coordinates of the
quaternions. -/
def homeomorphSphere :
    GLSpecialUnitary (Fin 2) ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).toHomeomorph.trans <|
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.trans <|
      Quaternion.unitaryHomeomorphSphere.trans <|
        Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype fun q ↦ by
          simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
            LinearIsometryEquiv.norm_map]

/-- {name}`TauCeti.SU2.homeomorphSphere` sends {lean}`g` to the coordinates of the unit quaternion
with matrix {lean}`g`, which are the real and imaginary parts of the first row of {lean}`g`. -/
@[simp]
theorem coe_homeomorphSphere_apply (g : GLSpecialUnitary (Fin 2) ℂ) :
    (homeomorphSphere g : EuclideanSpace ℝ (Fin 4)) =
      !₂[(((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re,
        (((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
        (((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re,
        (((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im] := by
  have hg := Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply
    (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ g)
  rw [GLSpecialUnitary.coe_continuousMulEquiv_apply, Quaternion.toComplexMatrix_apply] at hg
  rw [← hg]
  simp [homeomorphSphere]

/-- The inverse of {name}`TauCeti.SU2.homeomorphSphere` sends a point of the sphere to the matrix of
the quaternion with those coordinates. -/
@[simp]
theorem coe_homeomorphSphere_symm_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((homeomorphSphere.symm x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm x) := by
  simp [homeomorphSphere,
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply]

/-- $`\operatorname{SU}(2)` is simply connected, as the group of unit quaternions. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace (GLSpecialUnitary (Fin 2) ℂ) :=
  (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

-- Use the operator-norm topology under which `GL(2, ℂ)` is a Lie group, as in
-- `TauCeti.RepresentationTheory.SU2.StandardBasis`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal

open scoped Matrix.Norms.Operator

/-! $`\operatorname{SU}(2)` is a Lie group, modelled on $`\mathfrak{su}(2)`, through the
closed-subgroup structure {name}`TauCeti.GLSpecialUnitary.embeddedLieSubgroupData` of the special
unitary groups. Its instances are stated there, for the operator-norm topology; simple connectedness
is restated here for it. The two topologies agree by definition
({name}`Matrix.linftyOpTopologicalSpace_eq`), but not up to instance reducibility, so instance
search does not transfer them. -/

/-- $`\operatorname{SU}(2)` is simply connected, for the operator-norm topology. -/
instance instSimplyConnectedSpaceOperatorNorm : SimplyConnectedSpace (GLSpecialUnitary (Fin 2) ℂ) :=
  instSimplyConnectedSpace

/-- *The native Lie algebra of $`\operatorname{SU}(2)` is $`\mathfrak{su}(2)`.* The differential of
the inclusion of $`\operatorname{SU}(2)` into $`\operatorname{GL}(2, \mathbb{C})` identifies the
left-invariant derivations of the Lie group $`\operatorname{SU}(2)` with $`\mathfrak{su}(2)`. -/
def nativeLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ) ≃ₗ⁅ℝ⁆
      lieAlgebra :=
  (GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).lieEquivLieSubalgebraOfSubgroup

/-- The identification {name}`TauCeti.SU2.nativeLieEquiv` is the differential of the inclusion of
$`\operatorname{SU}(2)` into $`\operatorname{GL}(2, \mathbb{C})`. -/
@[simp]
theorem coe_nativeLieEquiv_apply
    (X : LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)) :
    (nativeLieEquiv X : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ) =
      (GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).lieMapSubtypeVal X :=
  (GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).lieEquivLieSubalgebraOfSubgroup_apply X

/-- *The native Lie algebra of $`\operatorname{SU}(2)` is not abelian*, since it is
$`\mathfrak{su}(2)` ({name}`TauCeti.SU2.nativeLieEquiv`,
{name}`TauCeti.SU2.not_isLieAbelian_lieAlgebra`). -/
theorem not_isLieAbelian_leftInvariantDerivation :
    ¬IsLieAbelian
      (LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)) :=
  fun h ↦ not_isLieAbelian_lieAlgebra (nativeLieEquiv.symm.injective.isLieAbelian h)

/-- *The native Lie algebra of $`\operatorname{SU}(2)` is $`\operatorname{so}(3)`*: the composite of
{name}`TauCeti.SU2.nativeLieEquiv` with {name}`TauCeti.suTwoLieEquivSoThree`, sending the images of
$`-i\sigma_a/2` to the infinitesimal rotations {forward_lean}`êₐ`. -/
def nativeLieEquivSoThree :
    LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  nativeLieEquiv.trans suTwoLieEquivSoThree

/-- {name}`TauCeti.SU2.nativeLieEquivSoThree` is {name}`TauCeti.SU2.nativeLieEquiv` followed by
{name}`TauCeti.suTwoLieEquivSoThree`. -/
theorem nativeLieEquivSoThree_apply
    (X : LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)) :
    nativeLieEquivSoThree X = suTwoLieEquivSoThree (nativeLieEquiv X) := by
  rw [nativeLieEquivSoThree, LieEquiv.trans_apply]

/-- The inverse of {name}`TauCeti.SU2.nativeLieEquivSoThree` sends {forward_lean}`êₐ` to the image
of $`-i\sigma_a/2`, for every coordinate vector. -/
@[simp]
theorem nativeLieEquivSoThree_symm_soThreeEquiv (x : Fin 3 → ℝ) :
    nativeLieEquivSoThree.symm (soThreeEquiv ℝ x) = nativeLieEquiv.symm (suTwoEquiv x) := by
  rw [LieEquiv.symm_apply_eq, nativeLieEquivSoThree_apply, LieEquiv.apply_symm_apply,
    suTwoLieEquivSoThree_suTwoEquiv]

/-- {name}`TauCeti.SU2.nativeLieEquivSoThree` sends the image of $`-i\sigma_a/2` to
{forward_lean}`êₐ`, for every coordinate vector. -/
@[simp]
theorem nativeLieEquivSoThree_nativeLieEquiv_symm_suTwoEquiv (x : Fin 3 → ℝ) :
    nativeLieEquivSoThree (nativeLieEquiv.symm (suTwoEquiv x)) = soThreeEquiv ℝ x := by
  rw [nativeLieEquivSoThree_apply, LieEquiv.apply_symm_apply, suTwoLieEquivSoThree_suTwoEquiv]

/-! ### The generator of the diagonal torus -/

section TorusGenerator

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The element $`\operatorname{diag}(i, -i)` of the native Lie algebra of the Lie group
$`\operatorname{SU}(2)`: the coroot of the positive root of the diagonal torus. It is $`-2` times
the basis element $`-i\sigma_3/2` of $`\mathfrak{su}(2)`. -/
def torusGenerator :
    LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ) :=
  nativeLieEquiv.symm ((-2 : ℝ) • suTwoEquiv (Pi.single 2 1))

/-- The identification {name}`TauCeti.SU2.nativeLieEquiv` sends {name}`TauCeti.SU2.torusGenerator`
to $`-2` times the basis element $`-i\sigma_3/2` of $`\mathfrak{su}(2)`. -/
@[simp]
theorem nativeLieEquiv_torusGenerator :
    nativeLieEquiv torusGenerator = (-2 : ℝ) • suTwoEquiv (Pi.single 2 1) :=
  LieEquiv.apply_symm_apply _ _

/-- The identification {name}`TauCeti.SU2.nativeLieEquivSoThree` sends
{name}`TauCeti.SU2.torusGenerator` to $`-2` times the infinitesimal rotation {forward_lean}`ê₂`
about the third axis. -/
@[simp]
theorem nativeLieEquivSoThree_torusGenerator :
    nativeLieEquivSoThree torusGenerator = (-2 : ℝ) • soThreeEquiv ℝ (Pi.single 2 1) := by
  rw [nativeLieEquivSoThree_apply, nativeLieEquiv_torusGenerator, map_smul,
    suTwoLieEquivSoThree_suTwoEquiv]

/-- The matrix of {name}`TauCeti.SU2.torusGenerator` is $`\operatorname{diag}(i, -i)`. -/
theorem toMatrix_nativeLieEquiv_torusGenerator :
    toMatrix (nativeLieEquiv torusGenerator) = Matrix.diagonal ![Complex.I, -Complex.I] := by
  rw [nativeLieEquiv_torusGenerator, map_smul, toMatrix_suTwoEquiv_single_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- {name}`TauCeti.SU2.torusGenerator`, the element $`\operatorname{diag}(i, -i)`, is nonzero. -/
theorem torusGenerator_ne_zero : torusGenerator ≠ 0 := by
  intro h
  have h' := toMatrix_nativeLieEquiv_torusGenerator
  rw [h, map_zero, map_zero] at h'
  exact Complex.I_ne_zero (by simpa using (congrFun (congrFun h' 0) 0).symm)

/-- *The one-parameter subgroup of $`\operatorname{diag}(i, -i)` is the diagonal torus of
$`\operatorname{SU}(2)`*:
$`\exp(s \operatorname{diag}(i, -i)) = \operatorname{diag}(e^{is}, e^{-is})`. -/
theorem lieExp_smul_torusGenerator (s : ℝ) :
    lieExp (s • torusGenerator) =
      (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm (torusExp s) := by
  apply Subtype.ext
  apply Units.ext
  have hmap := map_lieExp (GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).subtypeVal
    (s • torusGenerator)
  dsimp only at hmap
  have hsub : ((GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).subtypeVal
        (lieExp (s • torusGenerator)) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) =
      ((lieExp (s • torusGenerator) : GLSpecialUnitary (Fin 2) ℂ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
    (GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).subtypeVal_apply _
  have hY : (lieMap (GLSpecialUnitary.embeddedLieSubgroupData (Fin 2) ℂ).subtypeVal
        (s • torusGenerator) :
        LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)ˣ) =
      (((s * -2) • suTwoEquiv (Pi.single 2 1) : lieAlgebra) :
        LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := by
    rw [← Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal_apply, ← coe_nativeLieEquiv_apply,
      map_smul, nativeLieEquiv_torusGenerator, smul_smul]
  rw [← hsub, hmap, hY, coe_lieExp_smul_suTwoEquiv_single_two,
    GLSpecialUnitary.coe_continuousMulEquiv_symm_apply]
  congr 2
  ring

end TorusGenerator

end SU2

end TauCeti

open TauCeti

namespace ContMDiffMonoidMorphism

-- Use the operator-norm topology under which `GL(2, ℂ)` is a Lie group, as above.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- *A smooth homomorphism out of $`\operatorname{SU}(2)` on the diagonal torus.* For a smooth
homomorphism $`\varphi : \operatorname{SU}(2) \to G` with
$`v = d\varphi(\operatorname{diag}(i, -i))`,
$`\varphi(\operatorname{diag}(e^{is}, e^{-is})) = \exp_G(s(v))`. -/
theorem map_torusExp
    (φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
      (GLSpecialUnitary (Fin 2) ℂ) G) (s : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ ((GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm (SU2.torusExp s)) =
      lieExp (s • lieMap φ SU2.torusGenerator) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  rw [← SU2.lieExp_smul_torusGenerator, map_lieExp, map_smul]

/-- *The image of $`\operatorname{diag}(i, -i)` has period $`2\pi`.* For a smooth homomorphism
$`\varphi : \operatorname{SU}(2) \to G`,
$`\exp_G(2\pi \, d\varphi(\operatorname{diag}(i, -i))) = 1`: the vector
$`d\varphi(\operatorname{diag}(i, -i))` lies in the period lattice $`(2\pi)^{-1} \ker(\exp_G)`. For
the rank-one homomorphism of a root it is the coroot, which is therefore an integral cocharacter. -/
theorem lieExp_two_pi_smul_lieMap_torusGenerator
    (φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
      (GLSpecialUnitary (Fin 2) ℂ) G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    lieExp ((2 * Real.pi) • lieMap φ SU2.torusGenerator) = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  rw [← map_torusExp, SU2.torusExp_eq_one_iff.mpr ⟨1, by ring⟩, map_one, map_one]

/-- *The kernel bound.* A smooth homomorphism $`\varphi : \operatorname{SU}(2) \to G` with
$`d\varphi(\operatorname{diag}(i, -i)) \ne 0` has kernel contained in the center $`\{1, -1\}` of
$`\operatorname{SU}(2)`, read through the identification of the special unitary subgroup of
$`\operatorname{GL}(2, \mathbb{C})` with the matrix group $`\operatorname{SU}(2)`. This applies to
the rank-one homomorphism of a root, whose differential sends $`\operatorname{diag}(i, -i)` to the
coroot. -/
theorem ker_le_center_of_lieMap_ne_zero
    (φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
      (GLSpecialUnitary (Fin 2) ℂ) G)
    (hφ : lieMap φ SU2.torusGenerator ≠ 0) :
    (φ.toMonoidHom.comp (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm.toMonoidHom).ker ≤
      Subgroup.center SU2 := by
  refine SU2.ker_le_center fun h ↦ hφ ?_
  -- A trivial composite forces `φ` itself to be trivial, whose differential vanishes.
  have h1 : φ = 1 := DFunLike.ext _ _ fun x ↦ by
    simpa using DFunLike.congr_fun h (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ x)
  rw [h1, lieMap_one, zero_apply]

end ContMDiffMonoidMorphism
