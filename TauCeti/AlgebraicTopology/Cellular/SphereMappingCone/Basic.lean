/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.AlgebraicTopology.Cellular.LocalDegree
public import TauCeti.Topology.CWComplex.Classical.Sphere.MappingCone
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular differential of $`S^n \cup_f D^{n+1}`

The CW complex {name}`TauCeti.sphereMappingConeCWComplex` applied to $`h`, {name}`le_rfl` and $`f`
attaches an $`(n + 1)`-cell to the sphere $`S^n` along $`f : S^n \to S^n`, and its $`n`-skeleton is
$`S^n` ({name}`TauCeti.sphereMappingConeSkeletonHomeomorph`). This file shows that, read through
that identification, the attaching map {name}`TauCeti.cellAttachingMap` of the $`(n + 1)`-cell is
$`f` ({forward}`TauCeti.cellAttachingMap_sphereMappingConeTopCell_apply`), and computes the cellular
differential of the complex from it: for a sphere of positive dimension $`n + 1`, the differential
from the $`(n + 2)`-cell to the $`(n + 1)`-cell is multiplication by the degree of $`f`, up to a
unit fixed by the orientation of the $`(n + 1)`-cell and independent of $`f`.

The degree is read in reduced singular homology with coefficients in a ring $`R`: $`f` has degree
$`m` when it sends the standard generator of $`H^{\mathrm{red}}_{n+1}(S^{n+1}; R)`
({name}`TauCeti.reducedSingularHomologyTopCatSphereIso`) to $`m` times the generator determined by
an orthonormal basis $`b` of the target ({name}`TauCeti.reducedSingularHomologySphereIso`).

## Main results

* {forward}`TauCeti.exists_cellularIncidence_sphereMappingCone_eq_mul`: there is a unit $`u` of $`R`
  such that for every $`f` of degree $`m`, the incidence coefficient of the $`(n + 1)`-cell in the
  boundary of the $`(n + 2)`-cell of $`S^{n+1} \cup_f D^{n+2}` is $`m \cdot u`. Over $`\mathbb{Z}`,
  $`u = \pm1`.
* {forward}`TauCeti.exists_cellularDifferential_sphereMappingCone_eq_smul`: the same statement for
  the cellular differential on the basis vector of the $`(n + 2)`-cell.

## Implementation notes

By {name}`TauCeti.singularHomologyπ_cellAttachingMap_eq_cellularIncidence_smul`, the incidence
coefficient is the coordinate, with respect to the local class of the $`(n + 1)`-cell at a point
$`(x, 0)` of its open cell, of the image of the sphere generator under the attaching map in the
local homology of the $`(n + 1)`-skeleton at $`(x, 0)`. The $`(n + 1)`-skeleton of
$`S^{n+1} \cup_f D^{n+2}` is $`S^{n+1} \times \{0\}`, and the characteristic map of its
$`(n + 1)`-cell is that of $`S^{n+1}` followed by $`a \mapsto (a, 0)`. So the local class at
$`(x, 0)` is the image of the local class of the CW structure {name}`TauCeti.sphereCWComplex` built
from $`h` on $`S^{n+1}` at $`x`, and the image of the sphere generator is $`m` times the image of
the generator determined by $`b`. The coordinate $`u` of that generator with respect to the local
class of $`S^{n+1}` at $`x` involves only $`S^{n+1}`, not $`f`, and it is a unit because
$`S^{n+1} \setminus \{x\}` is contractible, so that the generator also generates the local homology
at $`x`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Chapter 0
  (attaching cells), and Section 2.2 (the cellular boundary formula, and the Moore spaces
  $`S^n \cup_f e^{n+1}` with $`f` of degree $`m`).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Topology Topology.RelCWComplex

universe u

namespace TauCeti

section AttachingMap

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- The attaching map of the $`(n + 1)`-cell of $`S^n \cup_f D^{n+1}` is {lean}`f`, read through the
identification {name}`TauCeti.sphereMappingConeSkeletonHomeomorph` of the {lean}`n`-skeleton with
$`S^n`. -/
@[simp]
theorem cellAttachingMap_sphereMappingConeTopCell_apply (x : TopCat.diskBoundary.{u} (n + 1)) :
    letI := sphereMappingConeCWComplex h le_rfl f
    ConcreteCategory.hom (Y := TopCat.of (skeletonLT (sphereMappingCone f) ((n + 1 : ℕ) : ℕ∞)))
        (cellAttachingMap (sphereMappingConeTopCell h le_rfl f)) x =
      sphereMappingConeSkeletonHomeomorph h le_rfl f (f x.down) := by
  let _ := sphereMappingConeCWComplex h le_rfl f
  apply Subtype.ext
  rw [coe_cellAttachingMap_apply, coe_diskHomeomorphClosedBall_apply]
  exact (map_sphereMappingConeTopCell_unitBallHomeomorph_coe_sphere h le_rfl f x.down).trans
    (coe_sphereMappingConeSkeletonHomeomorph_apply h le_rfl f _).symm

end AttachingMap

section Incidence

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1)

/-- The $`(n + 1)`-skeleton of the CW structure on $`S^{n+1}` is all of $`S^{n+1}`. -/
private lemma coe_skeletonLT_sphere :
    letI := sphereCWComplex h
    (skeletonLT (sphere (0 : EuclideanSpace ℝ ι) 1) ((n + 1 + 1 : ℕ) : ℕ∞) :
      Set (EuclideanSpace ℝ ι)) = sphere 0 1 := by
  let _ := sphereCWComplex h
  exact skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1 + 1) fun _ hm ↦
    isEmpty_cell_sphereCWComplex h hm

/-- $`S^{n+1}` as its own $`(n + 1)`-skeleton. -/
private def sphereToSkeleton :
    letI := sphereCWComplex h
    TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1) ⟶
      skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1) :=
  letI := sphereCWComplex h
  (TopCat.isoOfHomeo (Homeomorph.setCongr (coe_skeletonLT_sphere h)).symm).hom

private lemma isIso_sphereToSkeleton :
    letI := sphereCWComplex h
    IsIso (sphereToSkeleton h) := by
  rw [sphereToSkeleton]
  infer_instance

section Generator

variable {A : Type*} [Category A] [HasCoproducts.{u} A] [Abelian A] (R : A)
  (b : OrthonormalBasis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ ι))

/-- The generator of $`H^{\mathrm{red}}_{n+1}(S^{n+1})` determined by the orthonormal basis
{lean}`b`, read in the local homology $`H_{n+1}(S^{n+1}, S^{n+1} \setminus \{x\})` of $`S^{n+1}`,
viewed as its own $`(n + 1)`-skeleton. -/
private def sphereLocalGenerator
    (x : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)) :
    R ⟶ (TopPair.ofSubset ({x}ᶜ : Set _)).singularHomology R (n + 1) :=
  (reducedSingularHomologySphereIso R b).inv ≫
    (reducedSingularHomologyι R (n + 1)).app _ ≫
      SSet.homologyMap (TopCat.toSSet.map (sphereToSkeleton h)) R (n + 1) ≫
        (TopPair.ofSubset ({x}ᶜ : Set _)).singularHomologyπ R (n + 1)

/-- The generator of $`H^{\mathrm{red}}_{n+1}(S^{n+1})` generates the local homology of $`S^{n+1}`
at every point. -/
private lemma isIso_sphereLocalGenerator
    (x : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)) :
    IsIso (sphereLocalGenerator h R b x) := by
  -- The four factors are isomorphisms: the generator; the comparison of reduced and unreduced
  -- homology in positive degree; the map induced by the homeomorphism of `Sⁿ⁺¹` with its
  -- `(n + 1)`-skeleton; and the map to the local homology at `x`, as `Sⁿ⁺¹ ∖ {x}` is
  -- contractible.
  let _ := sphereCWComplex h
  have : IsIso ((reducedSingularHomologyι R (n + 1)).app
      (TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1))) := by
    rw [reducedSingularHomologyι_succ_app]
    infer_instance
  have : IsIso (SSet.homologyMap (TopCat.toSSet.map (sphereToSkeleton h)) R (n + 1)) := by
    rw [← singularHomologyFunctor_obj_map]
    have := isIso_sphereToSkeleton h
    exact Functor.map_isIso _ _
  let e := Homeomorph.setCongr (coe_skeletonLT_sphere h)
  have : ContractibleSpace (TopPair.ofSubset ({x}ᶜ : Set (skeletonObj
      (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)))).snd :=
    (e.subtype (q := (· ∈ ({e x}ᶜ : Set _))) fun _ ↦
      e.injective.ne_iff.symm).contractibleSpace_iff.2 (contractibleSpace_sphere_compl_singleton _)
  have : IsIso ((TopPair.ofSubset ({x}ᶜ : Set (skeletonObj
      (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)))).singularHomologyπ R (n + 1)) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace _ _ n
  -- The factors are invertible by the instances above, which match them only up to the
  -- presentation of the ambient spaces, so they are supplied by `‹_›`.
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› (IsIso.comp_isIso' ‹_› ‹_›))

end Generator

variable (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
  sphere (0 : EuclideanSpace ℝ ι) 1))

/-- The map {lean}`f`, with its source written as Mathlib's sphere
{lean}`TopCat.diskBoundary (n + 2)`. -/
private def diskBoundaryMap :
    TopCat.diskBoundary.{u} (n + 1 + 1) ⟶ TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1) :=
  TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)

/-- The $`(n + 1)`-skeleton of $`S^{n+1}` included in the $`(n + 1)`-skeleton of
$`S^{n+1} \cup_f D^{n+2}` by $`a \mapsto (a, 0)`, through
{name}`TauCeti.sphereMappingConeSkeletonHomeomorph`. -/
private def skeletonToMappingCone :
    letI := sphereCWComplex h
    letI := sphereMappingConeCWComplex h le_rfl f
    skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1) ⟶
      skeletonObj (sphereMappingCone f) (n + 1 + 1) :=
  TopCat.ofHom ((Homeomorph.setCongr (coe_skeletonLT_sphere h)).trans
    (sphereMappingConeSkeletonHomeomorph h le_rfl f)).toContinuousMap

private lemma coe_skeletonToMappingCone_apply
    (p : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)) :
    (skeletonToMappingCone h f p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      ((p : EuclideanSpace ℝ ι), 0) :=
  coe_sphereMappingConeSkeletonHomeomorph_apply h le_rfl f _

private lemma injective_skeletonToMappingCone :
    letI := sphereCWComplex h
    letI := sphereMappingConeCWComplex h le_rfl f
    Function.Injective (skeletonToMappingCone h f) :=
  ((Homeomorph.setCongr (coe_skeletonLT_sphere h)).trans
    (sphereMappingConeSkeletonHomeomorph h le_rfl f)).injective

private lemma mapsTo_skeletonToMappingCone_compl
    (x : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)) :
    Set.MapsTo (skeletonToMappingCone h f) ({x}ᶜ : Set _) {skeletonToMappingCone h f x}ᶜ :=
  fun _ hp hq ↦ hp (injective_skeletonToMappingCone h f hq)

/-- The attaching map of the $`(n + 2)`-cell of $`S^{n+1} \cup_f D^{n+2}` is {lean}`f`, followed by
the inclusion of $`S^{n+1}` as the $`(n + 1)`-skeleton. -/
private lemma cellAttachingMap_sphereMappingConeTopCell_eq :
    letI := sphereMappingConeCWComplex h le_rfl f
    cellAttachingMap (sphereMappingConeTopCell h le_rfl f) =
      diskBoundaryMap f ≫ sphereToSkeleton h ≫ skeletonToMappingCone h f := by
  ext x : 1
  rw [cellAttachingMap_sphereMappingConeTopCell_apply]
  exact Subtype.ext ((coe_sphereMappingConeSkeletonHomeomorph_apply h le_rfl f _).trans
    (coe_skeletonToMappingCone_apply h f (sphereToSkeleton h (diskBoundaryMap f x))).symm)

/-- $`a \mapsto (a, 0)` maps the open $`(n + 1)`-cell of $`S^{n+1}` into the corresponding open cell
of $`S^{n+1} \cup_f D^{n+2}`. -/
private lemma mem_openCell_skeletonToMappingCone
    {i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)}
    {x : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)}
    (hx : letI := sphereCWComplex h; (x : EuclideanSpace ℝ ι) ∈ openCell (n + 1) i) :
    letI := sphereMappingConeCWComplex h le_rfl f
    (skeletonToMappingCone h f x : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (n + 1 + 1))) ∈
      openCell (n + 1) (sphereMappingConeSphereCell h le_rfl f i) := by
  let _ := sphereCWComplex h
  obtain ⟨y, hy, hyx⟩ := hx
  refine ⟨y, hy, ?_⟩
  rw [map_sphereMappingConeSphereCell_apply, hyx, coe_skeletonToMappingCone_apply]

variable {A : Type*} [Category A] [HasCoproducts.{u} A] [Abelian A] (R : A)

/-- The local class of the $`(n + 1)`-cell of $`S^{n+1} \cup_f D^{n+2}` at $`(a, 0)` is the image of
the local class of the $`(n + 1)`-cell of $`S^{n+1}` at $`a`. -/
private lemma cellLocalClass_skeletonToMappingCone
    {i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)}
    {x : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)}
    (hx : letI := sphereCWComplex h; (x : EuclideanSpace ℝ ι) ∈ openCell (n + 1) i) :
    letI := sphereCWComplex h
    letI := sphereMappingConeCWComplex h le_rfl f
    cellLocalClass (sphereMappingCone f) R (skeletonToMappingCone h f x)
        (mem_openCell_skeletonToMappingCone h f hx) =
      cellLocalClass (sphere (0 : EuclideanSpace ℝ ι) 1) R x hx ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (skeletonToMappingCone h f)
          (mapsTo_skeletonToMappingCone_compl h f x)) R (n + 1) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h le_rfl f
  rw [cellLocalClass_def, cellLocalClass_def, Category.assoc, ← TopPair.singularHomologyMap_comp]
  congr 2
  apply TopPair.hom_ext_of_fst
  ext z : 1
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    skeletonPairToComplSingleton_fst, skeletonPairToComplSingleton_fst, TopPair.ofSubsetMap_fst]
  -- The characteristic maps land in the skeletal pair, whose ambient space is the skeleton only
  -- up to unfolding `TopPair.ofSubset`, so the evaluation lemmas are applied with `erw`.
  erw [Category.comp_id, Category.comp_id, ConcreteCategory.comp_apply,
    coe_skeletonToMappingCone_apply, coe_characteristicCellPairMap_fst_apply,
    coe_characteristicCellPairMap_fst_apply, map_sphereMappingConeSphereCell_apply]

/-- If {lean}`f` has degree {lean}`m` with respect to the generator determined by {lean}`b`, then
the attaching map of the $`(n + 2)`-cell of $`S^{n+1} \cup_f D^{n+2}` sends the standard generator
of $`H^{\mathrm{red}}_{n+1}(S^{n+1})` to {lean}`m` times the image of
{lean}`sphereLocalGenerator h R b x` in the local homology at $`(x, 0)`. -/
private lemma sphereGenerator_comp_cellAttachingMap_comp_singularHomologyπ
    (b : OrthonormalBasis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) (m : ℤ)
    (hf : (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
        (reducedSingularHomologyFunctor R (n + 1)).map (diskBoundaryMap f) =
      m • (reducedSingularHomologySphereIso R b).inv)
    (x : letI := sphereCWComplex h; skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1)) :
    letI := sphereMappingConeCWComplex h le_rfl f
    (reducedSingularHomologyTopCatSphereIso R (n + 1)).inv ≫
        (reducedSingularHomologyι R (n + 1)).app (TopCat.diskBoundary.{u} (n + 1 + 1)) ≫
          SSet.homologyMap
            (TopCat.toSSet.map (cellAttachingMap (sphereMappingConeTopCell h le_rfl f))) R (n + 1) ≫
            (TopPair.ofSubset ({skeletonToMappingCone h f x}ᶜ : Set _)).singularHomologyπ R
              (n + 1) =
      m • (sphereLocalGenerator h R b x ≫ TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (skeletonToMappingCone h f)
          (mapsTo_skeletonToMappingCone_compl h f x)) R (n + 1)) := by
  let _ := sphereMappingConeCWComplex h le_rfl f
  have hπ := TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (skeletonToMappingCone h f) (mapsTo_skeletonToMappingCone_compl h f x))
    R (n + 1)
  rw [TopPair.ofSubsetMap_fst] at hπ
  have hι := (reducedSingularHomologyι R (n + 1)).naturality (diskBoundaryMap f)
  rw [← singularHomologyFunctor_obj_map, cellAttachingMap_sphereMappingConeTopCell_eq,
    Functor.map_comp, Functor.map_comp]
  -- Singular homology of a space appears both as the target of `reducedSingularHomologyι` and
  -- as the source of `singularHomologyπ`, as `TopCat.diskBoundary (n + 2)` and as
  -- `TopCat.sphere (n + 1)`, and the presentations agree only up to unfolding; so associativity,
  -- the naturality squares and `hf` are rewritten with `erw`, and the two sides of the final
  -- equation are the same composite up to these presentations.
  erw [Category.assoc, Category.assoc, ← reassoc_of% hι, reassoc_of% hf, hπ]
  rw [Preadditive.zsmul_comp, singularHomologyFunctor_obj_map]
  simp only [sphereLocalGenerator, Category.assoc]
  erw [Category.assoc]
  rfl

/-- *The cellular differential of $`S^{n+1} \cup_f D^{n+2}` is multiplication by the degree of
$`f`.* Let {lean}`b` be an orthonormal basis of {lean}`EuclideanSpace ℝ ι` and {lean}`i` the
$`(n + 1)`-cell of the sphere $`S^{n+1}` of positive dimension $`n + 1`. There is a unit $`u` of
{lean}`R` such that for every $`f : S^{n+1} \to S^{n+1}` of degree $`m`, in the sense that $`f`
sends the standard generator of $`H^{\mathrm{red}}_{n+1}(S^{n+1}; R)` to $`m` times the generator
determined by {lean}`b`, the incidence coefficient of {lean}`i` in the cellular boundary of the
$`(n + 2)`-cell of $`S^{n+1} \cup_f D^{n+2}` is $`m \cdot u`. The unit $`u` does not depend on $`f`:
it compares the orientation of the characteristic map of {lean}`i` with the generator determined by
{lean}`b`. Over $`\mathbb{Z}` it is $`1` or $`-1`. -/
theorem exists_cellularIncidence_sphereMappingCone_eq_mul (R : Type u) [Ring R]
    (b : OrthonormalBasis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ ι))
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)) :
    ∃ u : Rˣ, ∀ (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
        sphere (0 : EuclideanSpace ℝ ι) 1)) (m : ℤ),
      (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (n + 1)).inv ≫
          (reducedSingularHomologyFunctor (ModuleCat.of R R) (n + 1)).map
            (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
        m • (reducedSingularHomologySphereIso (ModuleCat.of R R) b).inv →
      letI := sphereMappingConeCWComplex h le_rfl f
      cellularIncidence (sphereMappingCone f) R (n + 1) (sphereMappingConeSphereCell h le_rfl f i)
        (sphereMappingConeTopCell h le_rfl f) = m * u := by
  let _ := sphereCWComplex h
  -- A point `x` of the open `(n + 1)`-cell of `Sⁿ⁺¹`, and the coordinate `u` of the generator
  -- determined by `b` with respect to the local class of `i` at `x`.
  let x : skeletonObj (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1 + 1) :=
    ⟨map (n + 1) i 0, map_mem_skeletonLT_succ i (by simp)⟩
  have hx : (x : EuclideanSpace ℝ ι) ∈ openCell (n + 1) i := ⟨0, by simp, rfl⟩
  set g := sphereLocalGenerator h (ModuleCat.of R R) b x
  have := isIso_sphereLocalGenerator h (ModuleCat.of R R) b x
  have hu : IsUnit (inv (cellLocalClass _ (ModuleCat.of R R) x hx) (g 1)) := by
    exact ModuleCat.isUnit_apply_one_of_isIso
      (g ≫ inv (cellLocalClass _ (ModuleCat.of R R) x hx))
  set u := inv (cellLocalClass _ (ModuleCat.of R R) x hx) (g 1)
  refine ⟨hu.unit, fun f m hf ↦ ?_⟩
  let _ := sphereMappingConeCWComplex h le_rfl f
  -- The local class of the `(n + 1)`-cell of `Sⁿ⁺¹ ∪_f Dⁿ⁺²` at `(x, 0)`.
  set c := cellLocalClass (sphereMappingCone f) (ModuleCat.of R R) (skeletonToMappingCone h f x)
    (mem_openCell_skeletonToMappingCone h f hx)
  -- Read in the local homology at `(x, 0)`, the image of the sphere generator under the attaching
  -- map is the incidence coefficient times `c 1`, and also `m * u` times `c 1`.
  have hsmul : cellularIncidence (sphereMappingCone f) R (n + 1)
      (sphereMappingConeSphereCell h le_rfl f i) (sphereMappingConeTopCell h le_rfl f) • c 1 =
        ((m : R) * u) • c 1 := by
    rw [← singularHomologyπ_cellAttachingMap_eq_cellularIncidence_smul]
    -- `diskBoundaryMap f` is the map of the hypothesis `hf`, with its source written as
    -- `TopCat.diskBoundary (n + 2)`.
    refine (ConcreteCategory.congr_hom
      (sphereGenerator_comp_cellAttachingMap_comp_singularHomologyπ h f _ b m hf x) 1).trans ?_
    have hg : g 1 = cellLocalClass _ (ModuleCat.of R R) x hx (u • 1) := by
      rw [smul_eq_mul, mul_one, IsIso.inv_hom_id_apply]
    have hm (y : ModuleCat.of R R) {M : ModuleCat R} (φ : ModuleCat.of R R ⟶ M) :
        (m • φ) y = m • φ y := by
      simp
    rw [hm, ModuleCat.comp_apply, hg, map_smul, map_smul, ← ModuleCat.comp_apply,
      ← cellLocalClass_skeletonToMappingCone, mul_smul, Int.cast_smul_eq_zsmul]
  have := congrArg (inv c) hsmul
  rw [map_smul, map_smul, IsIso.hom_inv_id_apply, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at this
  rw [this, IsUnit.unit_spec]

/-- *The cellular differential of $`S^{n+1} \cup_f D^{n+2}` is multiplication by the degree of
$`f`*, as a formula for the differential: with $`u` as in
{name}`TauCeti.exists_cellularIncidence_sphereMappingCone_eq_mul`, for every $`f` of degree $`m` the
cellular differential sends the basis vector of the $`(n + 2)`-cell to $`m \cdot u` times the basis
vector of the $`(n + 1)`-cell {lean}`i`. -/
theorem exists_cellularDifferential_sphereMappingCone_eq_smul (R : Type u) [Ring R]
    (b : OrthonormalBasis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ ι))
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)) :
    ∃ u : Rˣ, ∀ (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
        sphere (0 : EuclideanSpace ℝ ι) 1)) (m : ℤ),
      (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (n + 1)).inv ≫
          (reducedSingularHomologyFunctor (ModuleCat.of R R) (n + 1)).map
            (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
        m • (reducedSingularHomologySphereIso (ModuleCat.of R R) b).inv →
      letI := sphereMappingConeCWComplex h le_rfl f
      cellularDifferential (sphereMappingCone f) (ModuleCat.of R R) (n + 1)
          (cellularChainBasis (sphereMappingCone f) R (n + 1 + 1)
            (sphereMappingConeTopCell h le_rfl f)) =
        ((m : R) * u) • cellularChainBasis (sphereMappingCone f) R (n + 1)
          (sphereMappingConeSphereCell h le_rfl f i) := by
  obtain ⟨u, hu⟩ := exists_cellularIncidence_sphereMappingCone_eq_mul h R b i
  refine ⟨u, fun f m hf ↦ ?_⟩
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h le_rfl f
  -- The cell `i` is the only cell of `Sⁿ⁺¹ ∪_f Dⁿ⁺²` in dimension `n + 1`.
  have hi (j : cell (sphereMappingCone f) (n + 1)) : j = sphereMappingConeSphereCell h le_rfl f i :=
    letI := uniqueCellSphereMappingConeCWComplex h le_rfl f n.succ_ne_zero
    Subsingleton.elim _ _
  have hcol : cellularBoundaryColumn (sphereMappingCone f) R (n + 1)
      (sphereMappingConeTopCell h le_rfl f) =
        Finsupp.single (sphereMappingConeSphereCell h le_rfl f i) ((m : R) * u) := by
    ext j
    rw [hi j, Finsupp.single_eq_same, cellularBoundaryColumn_apply, hu f m hf]
  rw [cellularDifferential_basis, hcol, Finsupp.sum_single_index]
  exact zero_smul R _

end Incidence

end TauCeti
