/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.CellularComparison
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Basic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Suspension
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology suspension of the loops of a sphere

Let $`S^n`, $`n = m + 2`, be the unit sphere of a Euclidean space, with its CW structure of one
$`0`-cell, the pole $`b`, and one $`n`-cell, whose characteristic map read on the cube is
{name}`TauCeti.sphereCubeMap`. It collapses the boundary of the cube to $`b`, so it is a relative
cycle of $`(S^n, \{b\})` ({forward}`TauCeti.sphereCubeCycle`), and its class generates:
$`r \mapsto r \cdot [\chi]` is a bijection from $`k` onto $`H_n(S^n, \{b\}; k)`
({forward}`TauCeti.bijective_smul_homologyπ_sphereCubeCycle`). This is the basis of the cubical
cellular chains by characteristic cubes ({name}`TauCeti.cellCubeBasis`), for the single top cell,
read through the identification of the pair of skeleta $`(X^n, X^{n-1})` with $`(S^n, \{b\})`.

The attaching cycle $`x` of the top cell ({name}`TauCeti.sphereAttachingCycle`) is the boundary of
the path cube $`\sigma` of Moore paths from $`b` along the characteristic map, whose end points are
the characteristic cube. So the homology suspension
$`s : H_{n-1}(\Omega_b S^n; k) \longrightarrow H_n(S^n, \{b\}; k)` of the based path fibration
({name}`TauCeti.MoorePathFrom.cubicalHomologySuspension`) sends $`[x]` to $`[\chi]`
({forward}`TauCeti.cubicalHomologySuspension_homologyπ_sphereAttachingCycle`). Since
$`H_{n-1}(\Omega_b S^n; k)` is free of rank one on $`[x]`
({name}`TauCeti.bijective_smul_homologyπ_sphereAttachingCycle`), the suspension is bijective in this
degree ({forward}`TauCeti.bijective_cubicalHomologySuspension_sphere`).

Every $`(n - 1)`-cycle $`z` of the loops is homologous to a multiple $`a x` of the attaching cycle
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution")}`TauCeti.exists_smul_sphereAttachingChain_add_cubicalChainDifferential_eq`).
The suspension computes the coefficient $`a` geometrically: $`[z] = a [x]` exactly when
$`s[z] = a [\chi]` ({forward}`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff`),
exactly when minus the sweep of $`z`, the chain of the points
$`\omega(d)(t \cdot \operatorname{length}(\omega(d)))` of the loops $`\omega d` of $`z`, represents
$`a [\chi]`
({forward}`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative`).
So $`a` is a unit of $`k` exactly when the sweep of $`z` represents a generator of
$`H_n(S^n, \{b\}; k)`: a statement about chains of the sphere alone, with no loops left in it.

For instance, the entry of the Barraud–Cornea cocycle of the height function on $`S^n`, evaluated
into the loops at the pole, is an $`(n - 1)`-cycle of loops, and these results reduce the question
whether its coefficient on the attaching cycle is a unit to the class of its sweep in
$`H_n(S^n, \{b\}; k)`.

## Main definitions

* {forward}`TauCeti.sphereCubeCycle` applied to $`h` and $`k`: the relative cycle of the
  characteristic cube in $`(S^n, \{b\})`.

## Main results

* {forward}`TauCeti.bijective_smul_homologyπ_sphereCubeCycle`: $`H_n(S^n, \{b\}; k)` is free of rank
  one on the class of the characteristic cube.
* {forward}`TauCeti.cubicalHomologySuspension_homologyπ_sphereAttachingCycle`: the suspension of the
  attaching cycle is the class of the characteristic cube.
* {forward}`TauCeti.bijective_cubicalHomologySuspension_sphere`: the suspension
  $`H_{n-1}(\Omega_b S^n; k) \longrightarrow H_n(S^n, \{b\}; k)` is bijective.
* {forward}`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative`:
  the coefficient of a cycle of loops on the attaching cycle is minus the coordinate of its sweep.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  Chapter IV.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex HomologicalComplex
open scoped unitInterval

namespace TauCeti

variable {ι : Type} [Fintype ι] {m : ℕ} (h : Fintype.card ι = m + 3)

local notation "Sph" => sphere (0 : EuclideanSpace ℝ ι) 1

/-- The characteristic cube of the top cell sends the boundary of the cube to the pole. -/
theorem mapsTo_sphereCubeMap :
    MapsTo (sphereCubeMap h) (Cube.boundary (Fin (m + 2)))
      (range (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).map) :=
  fun _ hd ↦ ⟨⟨spherePolePoint h, rfl⟩, (sphereCubeMap_of_mem_boundary h hd).symm⟩

variable (k : Type) [CommRing k]

/-- The relative cycle of the characteristic cube of the top cell of $`S^n` in the pair
$`(S^n, \{b\})`. -/
def sphereCubeCycle :
    ((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex k).cycles
      (m + 2) :=
  TopPair.cubicalCycleOfCube k (P := TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph)))
    (sphereCubeMap h) (mapsTo_sphereCubeMap h)

/-- The underlying chain of {name}`TauCeti.sphereCubeCycle` is the characteristic cube. -/
@[simp]
theorem iCycles_sphereCubeCycle :
    (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
      k).iCycles (m + 2)).hom (sphereCubeCycle h k) =
      TopPair.cubicalChainOfCube k (sphereCubeMap h) :=
  TopPair.iCycles_cubicalCycleOfCube ..

/-- The characteristic cube represents the class of {name}`TauCeti.sphereCubeCycle`. -/
theorem isCubicalRepresentative_ofCube_sphereCubeMap :
    (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).IsCubicalRepresentative k
      (NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h))
      ((((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) :=
  (TopPair.isCubicalRepresentative_iff _ _).2 ⟨sphereCubeCycle h k,
    (TopPair.cokernel_π_f_ofCube k (P := TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))) (sphereCubeMap h)).trans
        (TopPair.iCycles_cubicalCycleOfCube k _ (mapsTo_sphereCubeMap h)).symm, rfl⟩

/-- The pair $`(X^n, X^{n-1})` of the two skeleta of the CW structure of $`S^n` is the pair
$`(S^n, \{b\})`. -/
private def sphereSkeletonPairIso :
    letI := TopCat.sphereRelCWComplex h
    skeletonPair (univ : Set Sph) (m + 2) ≅
      TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph)) :=
  letI := TopCat.sphereRelCWComplex h
  TopPair.ofInclusionIsoOfSubset _
    (fun x ↦ by
      rw [TopCat.skeletonLT_succ_sphereRelCWComplex (n := m + 2) h]
      exact mem_univ x)
    (fun x ↦ by rw [TopCat.skeletonLT_sphereRelCWComplex (n := m + 2) h (by omega) le_rfl])

/-- The characteristic cube of the top cell, as a cube of the CW complex, is
{name}`TauCeti.sphereCubeMap`. -/
private theorem cellCube_eq_sphereCubeMap :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    cellCube (univ : Set Sph) (m + 2) default = sphereCubeMap h := by
  let := TopCat.sphereRelCWComplex h
  let := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  ext d
  rw [cellCube_apply, sphereCubeMap_apply, sigmaCellMap_apply]

/-- The map of pairs $`(X^n, X^{n-1}) \cong (S^n, \{b\})` carries the basis vector of the top cell
to the class of the characteristic cube. -/
private theorem homologyMap_sphereSkeletonPairIso_cellCubeBasis :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    homologyMap (TopPair.cubicalChainComplexMap k (sphereSkeletonPairIso h).hom) (m + 1 + 1)
        (cellCubeBasis (univ : Set Sph) k (m + 1) default) =
      (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k) := by
  let := TopCat.sphereRelCWComplex h
  let := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  refine ((isCubicalRepresentative_ofCube_skeletonCellCube (univ : Set Sph) k (m + 1)
    default).map (sphereSkeletonPairIso h).hom).unique ?_
  -- The image of the characteristic cube of the skeleton is the characteristic cube of `Sⁿ`.
  have hcube : (TopPair.Hom.fst (sphereSkeletonPairIso h).hom).hom.comp
      (skeletonCellCube (univ : Set Sph) (m + 1 + 1) default) = sphereCubeMap h := by
    rw [← cellCube_eq_sphereCubeMap h, ← subtypeVal_comp_skeletonCellCube]
    ext d
    exact TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ _
  rw [NormalizedCubicalChain.map_ofCube, hcube]
  exact isCubicalRepresentative_ofCube_sphereCubeMap h k

/-- *The relative homology $`H_n(S^n, \{b\}; k)` is free of rank one on the class of the
characteristic cube.* For the sphere $`S^n`, $`n = m + 2`, and a commutative ring {lean}`k`,
$`r \mapsto r \cdot [\chi]` is a bijection from {lean}`k` onto the relative normalized cubical
homology of $`(S^n, \{b\})`, where $`\chi` is the characteristic cube of the top cell
({name}`TauCeti.sphereCubeCycle`). -/
theorem bijective_smul_homologyπ_sphereCubeCycle :
    Function.Bijective fun r : k ↦ r • (((TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))).cubicalChainComplex k).homologyπ (m + 2)).hom
        (sphereCubeCycle h k) := by
  let := TopCat.sphereRelCWComplex h
  let := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  let B := cellCubeBasis (univ : Set Sph) k (m + 1)
  let e := (asIso (homologyMap (TopPair.cubicalChainComplexMap k (sphereSkeletonPairIso h).hom)
    (m + 1 + 1))).toLinearEquiv
  -- On the rank-one basis, `r ↦ r • B default` is bijective.
  have hB : Function.Bijective fun r : k ↦ r • B default :=
    (B.equivFun ≪≫ₗ LinearEquiv.funUnique _ k k).bijective_smul_of_isUnit_apply (by simp)
  have hfun : (fun r : k ↦ r • (((TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))).cubicalChainComplex k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) =
        e ∘ fun r ↦ r • B default := by
    ext r
    rw [Function.comp_apply, map_smul]
    exact congrArg (r • ·) (homologyMap_sphereSkeletonPairIso_cellCubeBasis h k).symm
  rw [hfun]
  exact e.bijective.comp hB

/-- *The suspension of the attaching cycle is the class of the characteristic cube.* For the sphere
$`S^n`, $`n = m + 2`, the homology suspension
$`H_{n-1}(\Omega_b S^n; k) \longrightarrow H_n(S^n, \{b\}; k)` sends the class of the attaching
cycle $`x` of the top cell ({name}`TauCeti.sphereAttachingCycle`) to the class of the characteristic
cube ({name}`TauCeti.sphereCubeCycle`): $`x` bounds the path cube, whose end points are the
characteristic cube. -/
@[simp]
theorem cubicalHomologySuspension_homologyπ_sphereAttachingCycle :
    (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom
        ((((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k)) =
      (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k) := by
  refine (MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension_of_boundary_eq
    (sphereAttachingCycle h k) (boundary_ofCube_spherePathCube h k)).unique ?_
  -- The end points of the path cube are the characteristic cube.
  have hcube : (MoorePathFrom.endpoint Sph (spherePolePoint h)).comp
      (spherePathCube h : C(Fin (m + 2) → I, MoorePathFrom Sph (spherePolePoint h))) =
        sphereCubeMap h :=
    ContinuousMap.ext fun d ↦ (MoorePathFrom.endpoint_apply _).trans
      ((congrArg MoorePath.target (toMoorePath_spherePathCube h d)).trans
        (target_sphereCubePaths h d))
  have heq := (NormalizedCubicalChain.map_ofCube k (MoorePathFrom.endpoint Sph (spherePolePoint h))
    (spherePathCube h)).trans (congrArg (NormalizedCubicalChain.ofCube Sph k) hcube)
  exact heq ▸ isCubicalRepresentative_ofCube_sphereCubeMap h k

/-- *The homology suspension of the loops of a sphere is bijective in degree $`n - 1`.* For the
sphere $`S^n`, $`n = m + 2`, the homology suspension
$`H_{n-1}(\Omega_b S^n; k) \longrightarrow H_n(S^n, \{b\}; k)` is a bijection: both sides are free
of rank one, on the class of the attaching cycle and on the class of the characteristic cube, and
the suspension matches the two generators. -/
theorem bijective_cubicalHomologySuspension_sphere :
    Function.Bijective
      (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom := by
  have hcomp : (fun r : k ↦ r • (((TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))).cubicalChainComplex k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) =
        (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom ∘
          fun r : k ↦ r • (((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
              (sphereAttachingCycle h k) := by
    ext r
    rw [Function.comp_apply, map_smul, cubicalHomologySuspension_homologyπ_sphereAttachingCycle]
  have h₁ := bijective_smul_homologyπ_sphereAttachingCycle h k
  have h₂ := bijective_smul_homologyπ_sphereCubeCycle h k
  rw [hcomp] at h₂
  exact (Function.Bijective.of_comp_iff _ h₁).1 h₂

/-- *The coefficient on the attaching cycle is read off by the suspension.* For an $`(n - 1)`-cycle
{lean}`z` of the Moore loops of $`S^n` at the pole and a scalar {lean}`a`, the class of {lean}`z` is
{lean}`a` times the class of the attaching cycle exactly when its suspension is {lean}`a` times the
class of the characteristic cube. -/
theorem homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1)) (a : k) :
    (((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom z =
        a • (((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k) ↔
      (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom
          ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom z) =
        a • (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
          k).homologyπ (m + 2)).hom (sphereCubeCycle h k) := by
  rw [← cubicalHomologySuspension_homologyπ_sphereAttachingCycle,
    ← map_smul (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom]
  exact (bijective_cubicalHomologySuspension_sphere h k).1.eq_iff.symm

/-- *The coefficient on the attaching cycle is the coordinate of the sweep.* For an $`(n - 1)`-cycle
{lean}`z` of the Moore loops of $`S^n` at the pole and a scalar {lean}`a`, the class of {lean}`z` is
{lean}`a` times the class of the attaching cycle exactly when minus the sweep of {lean}`z`, the end
points of the cone on {lean}`z` along the truncation of Moore paths
({name}`TauCeti.MoorePathFrom.endpoint_cone_apply`), represents {lean}`a` times the class of the
characteristic cube in $`H_n(S^n, \{b\}; k)`. -/
theorem homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1)) (a : k) :
    (((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom z =
        a • (((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k) ↔
      (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).IsCubicalRepresentative k
        (-NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 2)
          (NormalizedCubicalChain.cone k MoorePathFrom.truncateHomotopy (m + 1)
            (NormalizedCubicalChain.map k
              (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h)) (m + 1)
              ((((normalizedCubicalChainComplex k).obj
                (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles (m + 1)).hom z))))
        (a • (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
          k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) := by
  have hz := MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension z
  rw [homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff]
  exact ⟨fun he ↦ he ▸ hz, fun he ↦ hz.unique he⟩

end TauCeti
