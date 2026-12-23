/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.AlgebraicTopology.Sphere.Equator
public import TauCeti.AlgebraicTopology.Sphere.Puncture
public import TauCeti.AlgebraicTopology.Sphere.Zero
public import TauCeti.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.Disk.LinearIsometry
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Analysis.InnerProductSpace.OrthogonalLast
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import TauCeti.Topology.Homotopy.Punctured.StarConvex
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of spheres

For a point $`p` of the unit sphere $`S` of a real normed space, the complements of $`p` and of
$`-p` form an open cover of $`S` by two contractible sets whose intersection is
$`S \setminus \{p, -p\}`. The reduced Mayer–Vietoris connecting morphism of this cover is therefore
an isomorphism $`H_{k+1}(S) \cong H^{\mathrm{red}}_{k}(S \setminus \{p, -p\})` in every degree. In a
real inner product space, $`S \setminus \{p, -p\}` is homotopy equivalent to the unit sphere of the
orthogonal complement $`(\mathbb{R} \cdot p)^{\perp}`, and composing gives the isomorphism
$`H^{\mathrm{red}}_{k+1}(S) \cong H^{\mathrm{red}}_{k}(S \cap (\mathbb{R} \cdot p)^{\perp})`,
lowering both the sphere's dimension and the degree.

Iterating this suspension isomorphism down to the zero-sphere, whose reduced homology is one copy
of the coefficient object in degree zero and vanishes above, computes the reduced homology of the
unit sphere of an $`(n + 1)`-dimensional real inner product space: it is one copy of the
coefficient object in degree $`n` and vanishes in every other degree.

The identification with the coefficient object, that is, the generator of
$`H^{\mathrm{red}}_{n}(S^n)`, is determined by an orthonormal basis $`b` indexed by
{forward_lean}`Fin (n + 1)`: the suspension isomorphisms are taken at the last basis vector, then at
the last remaining one on the equator, and so on, down to the zero-sphere $`\{b(0), -b(0)\}` with
generator $`[-b(0)] - [b(0)]`. The suspension isomorphism is natural under linear isometries
carrying one pole to the other, so a linear isometry carrying the basis $`b` to a basis $`c` carries
the generator determined by $`b` to the generator determined by $`c`.

The generator depends on $`b` only through its orientation. A linear isometry negating $`b(0)` and
fixing the other basis vectors fixes the last one, so it commutes with the suspension isomorphisms
and acts by $`-1`, as it swaps the two points of the zero-sphere $`\{b(0), -b(0)\}`. Every
reflection has this form for a suitable basis, so it acts by $`-1` on $`H^{\mathrm{red}}_{n}(S)`; by
the Cartan–Dieudonné theorem every linear isometry is a product of reflections, so it acts by the
sign of its determinant. Applied to the isometry carrying one orthonormal basis to another, this
shows that bases of the same orientation determine the same generator and bases of opposite
orientations determine opposite generators. In particular the antipodal map acts by $`(-1)^{n + 1}`.

Mathlib's {forward_lean}`TopCat.sphere n` is the universe lift of the unit sphere of
{forward_lean}`EuclideanSpace ℝ (Fin (n + 1))`; through {name}`TauCeti.diskBoundaryHomeomorph` it is
homeomorphic to the unit sphere of a Euclidean space of the same dimension in the lifted universe,
so the same computation applies to it, and the standard basis of that space gives its standard
generator.

For the unit circle $`S` of a two-dimensional real inner product space, the explicit form of the
Mayer–Vietoris sequence is recorded directly: the cover is by the two open arcs $`S \setminus \{p\}`
and $`S \setminus \{-p\}`, whose intersection $`S \setminus \{p, -p\}` consists of two open arcs,
the path components of any of its points $`x` and of $`-x`. The connecting morphism
$`H_1(S) \to H_0(S \setminus \{p, -p\})` identifies $`H_1(S)` with one copy of the coefficient
object and sends the resulting generator to $`[-x] - [x]`.

Coefficients are an object $`R` of an abelian category with coproducts.

## Main definitions and results

* {forward}`TauCeti.isZero_reducedSingularHomologyFunctor_sphere_compl_singleton`: the unit sphere
  minus a point is acyclic.
* {forward}`TauCeti.isIso_reducedMayerVietorisδ_sphere`: the reduced Mayer–Vietoris connecting
  morphism $`H_{k+1}(S) \to H^{\mathrm{red}}_{k}(S \setminus \{p, -p\})` of the cover of $`S` by the
  complements of $`p` and $`-p` is an isomorphism.
* {forward}`TauCeti.reducedSingularHomologySphereSuccIso`: the isomorphism
  $`H^{\mathrm{red}}_{k+1}(S) \cong H^{\mathrm{red}}_{k}(S \cap (\mathbb{R} \cdot p)^{\perp})`,
  given by that connecting morphism followed by the homotopy equivalence of $`S \setminus \{p, -p\}`
  with the equator, and {forward}`TauCeti.reducedSingularHomologySphereSuccIso_hom_naturality`: its
  naturality under linear isometries.
* {forward}`TauCeti.reducedSingularHomologySphereIsoOfFinrankEq`: the unit spheres of two
  finite-dimensional real normed spaces of the same dimension have isomorphic reduced homology,
  which transports the computations below from inner product spaces to normed spaces.
* {forward}`TauCeti.reducedSingularHomologySphereZeroIso`: $`H^{\mathrm{red}}_{0}(S) \cong R` for
  the zero-sphere, with generator $`[-p] - [p]`.
* {forward}`TauCeti.singularHomologySphereOneIso` and
  {forward}`TauCeti.singularHomologySphereOneIso_inv_mayerVietorisδ`: $`H_1(S) \cong R` for the
  circle, whose generator the Mayer–Vietoris connecting morphism of the cover by
  $`S \setminus \{p\}` and $`S \setminus \{-p\}` sends to $`[-x] - [x]` in the zeroth homology of
  $`S \setminus \{p, -p\}`.
* {forward}`TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne`: for
  $`\operatorname{finrank}(\mathbb{R}, E) = n + 1`, the reduced homology of the unit sphere of $`E`
  vanishes in degrees $`k \ne n`. For the unit sphere $`S^3` of $`\mathbb{R}^4` in degrees $`1` and
  $`2` these are
  {forward}`TauCeti.isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four` and
  {forward}`TauCeti.isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four`. For
  the unit circle {name}`Circle` of $`\mathbb{C}` the unreduced homology vanishes in degrees
  $`k \ge 2` ({forward}`TauCeti.isZero_singularHomology_circle_of_two_le`).
* {forward}`TauCeti.reducedSingularHomologySphereIso`: the isomorphism
  $`H^{\mathrm{red}}_{n}(S) \cong R` determined by an orthonormal basis of $`E` indexed by
  {forward_lean}`Fin (n + 1)`, with the recursion
  {forward}`TauCeti.reducedSingularHomologySphereIso_succ` and the degree-zero generator
  {forward}`TauCeti.reducedSingularHomologySphereIso_inv_ι`.
* {forward}`TauCeti.reducedSingularHomologySphereIso_hom_naturality`: a linear isometry matching two
  orthonormal bases carries the generator determined by one to the generator determined by the
  other.
* {forward}`TauCeti.reducedSingularHomologyFunctor_map_reflection_unitSphereMap` and
  {forward}`TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap`: a reflection acts on
  $`H^{\mathrm{red}}_{n}(S)` by $`-1`, and a linear isometry by the sign of its determinant.
* {forward}`TauCeti.reducedSingularHomologySphereIso_hom_eq_sign_det_smul`,
  {forward}`TauCeti.reducedSingularHomologySphereIso_eq_of_orientation_eq` and
  {forward}`TauCeti.reducedSingularHomologySphereIso_hom_eq_neg_of_orientation_ne`: the generator
  determined by an orthonormal basis depends only on its orientation, and reversing the orientation
  negates it.
* {forward}`TauCeti.reducedSingularHomologyFunctor_map_sphere_neg`: the antipodal map acts on
  $`H^{\mathrm{red}}_{n}(S)` by $`(-1)^{n + 1}`.
* {forward}`TauCeti.singularHomologyFunctor_map_sphere_neg` and
  {forward}`TauCeti.singularHomologyMap_sphere_neg_apply`: the antipodal map acts on the ordinary
  homology $`H_{n+1}(S)` of the unit sphere of an $`(n + 2)`-dimensional space by $`(-1)^{n + 2}`.
* {forward}`TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne`,
  {forward}`TauCeti.reducedSingularHomologyTopCatSphereIso` and
  {forward}`TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryNeg`: the same for Mathlib's
  {forward_lean}`TopCat.sphere n`, with the standard generator determined by the standard basis, and
  the action of its antipodal map {name}`TauCeti.diskBoundaryNeg`, and
  {forward}`TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryMap`: an orthogonal map acts on
  the homology of {forward_lean}`TopCat.sphere n` by the sign of its determinant.
* {forward}`TauCeti.singularHomology_topCatSphere_eq_smul_generator`: with coefficients in a ring,
  the top homology of {forward_lean}`TopCat.sphere (m + 1)` is spanned by the standard generator.
* {forward}`TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne`: the ordinary homology of
  {forward_lean}`TopCat.sphere n` vanishes in positive degrees other than $`n`.
* {forward}`TauCeti.singularHomologyTopCatSphereGenerator` and
  {forward}`TauCeti.exists_eq_smul_singularHomologyTopCatSphereGenerator`: with coefficients in a
  ring $`k`, the standard generator of $`H_{n+1}(S^{n+1}; k)`, of which every class is a
  multiple.
* {forward}`TauCeti.singularHomologyTopCatSphereGeneratorCoord`: the coordinate along the standard
  generator, a linear equivalence from $`H_{n+1}` of {forward_lean}`TopCat.sphere (n + 1)` with
  coefficients in $`k` to $`k` sending the generator to $`1`.
* {forward}`ModuleCat.finrank_singularHomology_sphere`: with coefficients in a free module $`M` of
  finite rank, $`H_q(S^d; M)` is free of rank $`\operatorname{rank} M` for $`q = 0` and for $`q = d`
  (of rank $`2 \operatorname{rank} M` when $`d = q = 0`), and vanishes otherwise.
  {forward}`ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ` gives the same ranks for
  the unit sphere of a real normed space of dimension $`d + 1`.
* {forward}`ContinuousMap.HomotopyEquiv.reducedSingularHomologySphereIso`,
  {forward}`ContinuousMap.HomotopyEquiv.isZero_reducedSingularHomology_of_sphere_of_ne`,
  {forward}`ContinuousMap.HomotopyEquiv.singularHomologySphereIso`, and
  {forward}`ContinuousMap.HomotopyEquiv.isZero_singularHomology_of_sphere_of_ne`: reduced and
  ordinary singular homology of a space homotopy equivalent to the unit sphere of a real normed
  space of dimension $`n + 1` (in any universe).
* {forward}`TauCeti.bettiNumber_sphere` and {forward}`TauCeti.bettiNumber_compl_singleton`: over a
  ring with the strong rank condition, the unit sphere of a real normed space $`E` of dimension
  $`n + 1`, and the complement $`E \setminus \{y\}` of a point in $`E`, have Betti number $`1` in
  degrees $`0` and $`n` ($`2` in degree $`0` when $`n = 0`) and $`0` in every other degree.
* {forward}`TauCeti.nontrivial_singularHomology_sphere`: with coefficients in a nontrivial ring, the
  top homology of the unit sphere of a real normed space of dimension at least two is nontrivial.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, Example 2.46: the reduced Mayer–Vietoris sequence
  of a cover of $`S^n` by two contractible open sets meeting in a space homotopy equivalent to
  $`S^{n-1}`, there neighbourhoods of the two hemispheres and here the complements of two antipodal
  points, and the resulting induction on dimension.  The computed groups are those of Section 2.1,
  Corollary 2.14.
* A. Hatcher, _Algebraic Topology_, Section 2.2, properties (e) and (f) of degree: a reflection of
  $`S^n` has degree $`-1`, and the antipodal map has degree $`(-1)^{n + 1}`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module

universe w v u

namespace TauCeti

-- Fix the scalar field when synthesizing torsion-freeness for the antipodal cover.
local instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

section Normed

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : sphere (0 : E) 1)

/-- *The Mayer–Vietoris isomorphism of a sphere.* The reduced Mayer–Vietoris connecting morphism
$`H_{k+1}(S) \to H^{\mathrm{red}}_{k}(S \setminus \{p, -p\})` of the cover of the unit sphere $`S`
by the complements of {lean}`p` and $`-p` is an isomorphism in every degree, since both complements
are contractible. -/
theorem isIso_reducedMayerVietorisδ_sphere (k : ℕ) :
    IsIso (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) k) :=
  have := contractibleSpace_sphere_compl_singleton p
  have := contractibleSpace_sphere_compl_singleton (-p)
  inferInstance

/-- *The unit sphere minus a point is acyclic.* For a point {lean}`p` of the unit sphere of a real
normed space, the reduced homology of the complement of {lean}`p` vanishes in every degree, since
that complement is contractible. -/
theorem isZero_reducedSingularHomologyFunctor_sphere_compl_singleton (k : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R k).obj
      (TopCat.of ↥({p}ᶜ : Set (sphere (0 : E) 1)))) :=
  have := contractibleSpace_sphere_compl_singleton p
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace R _ k

/-- *Reduced homology of the zero-sphere.*  For a point {lean}`p` of the unit sphere of a
one-dimensional real normed space, the reduced homology of the sphere in degree zero is one copy
of the coefficient object, generated by the class $`[-p] - [p]`
({forward}`TauCeti.reducedSingularHomologySphereZeroIso_inv_ι`). -/
def reducedSingularHomologySphereZeroIso (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  haveI := zerothHomotopySphereUnique h p
  reducedSingularHomology₀Iso R (X := TopCat.of (sphere (0 : E) 1)) p ≪≫ coproductUniqueIso _

/-- The generator of the reduced homology of the zero-sphere $`\{p, -p\}` is the class
$`[-p] - [p]`. -/
-- Not a simp lemma: `reducedSingularHomologyι_zero_app` rewrites the degree-zero inclusion
-- inside the left-hand side first, so this would fail the `simpNF` linter.
@[reassoc]
lemma reducedSingularHomologySphereZeroIso_inv_ι (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    (reducedSingularHomologySphereZeroIso R h p).inv ≫
        (reducedSingularHomologyι R 0).app (TopCat.of (sphere (0 : E) 1)) =
      singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) (-p) -
        singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) p := by
  have := zerothHomotopySphereUnique h p
  simp only [reducedSingularHomologySphereZeroIso, Iso.trans_inv, Category.assoc,
    coproductUniqueIso_inv, zerothHomotopySphereUnique_default]
  exact ι_reducedSingularHomology₀Iso_inv_ι R (X := TopCat.of (sphere (0 : E) 1)) p (-p) _

/-- The unit spheres of two finite-dimensional real normed spaces of the same dimension have
isomorphic reduced homology, through the homeomorphism {name}`TauCeti.sphereHomeomorphOfFinrankEq`.
This transports the computations of this file from inner product spaces to normed spaces. -/
def reducedSingularHomologySphereIsoOfFinrankEq [FiniteDimensional ℝ E] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : F) 1)) :=
  (reducedSingularHomologyFunctor R k).mapIso (TopCat.isoOfHomeo (sphereHomeomorphOfFinrankEq hEF))

/-- {name}`TauCeti.reducedSingularHomologySphereIsoOfFinrankEq` is the map induced by
{name}`TauCeti.sphereHomeomorphOfFinrankEq`. -/
@[simp]
lemma reducedSingularHomologySphereIsoOfFinrankEq_hom [FiniteDimensional ℝ E] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ) :
    (reducedSingularHomologySphereIsoOfFinrankEq R hEF k).hom =
      (reducedSingularHomologyFunctor R k).map
        (TopCat.ofHom (sphereHomeomorphOfFinrankEq hEF).toContinuousMap) :=
  (rfl)

end Normed

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

-- `reducedSingularHomologySuccIso` targets `singularHomologyFunctor`, while the
-- Mayer–Vietoris connecting morphism starts at `TopCat.toSSet` homology. Ordinary
-- singular homology is defined using `TopCat.toSSet`
-- (`singularHomologyFunctor_obj_obj_eq_toSSet_homology`), so its `eqToIso` is the identity
-- after reduction.
private lemma eqToIso_singularHomologyFunctor_obj_obj_hom_comp
    (n : ℕ) (X : TopCat.{w}) {Y : C}
    (f : (TopCat.toSSet.obj X).homology R n ⟶ Y) :
    (eqToIso (singularHomologyFunctor_obj_obj_eq_toSSet_homology R n X)).hom ≫ f = f := by
  change 𝟙 _ ≫ f = f
  exact Category.id_comp f

/-- *The suspension isomorphism for the homology of spheres.* For a point {lean}`p` of the unit
sphere $`S` of a real inner product space {lean}`E`, the reduced homology of $`S` in degree $`k + 1`
is isomorphic to the reduced homology in degree {lean}`k` of the equator, the unit sphere of
$`(\mathbb{R} \cdot p)^{\perp}`. It is the Mayer–Vietoris connecting morphism of the cover of $`S`
by the complements of {lean}`p` and $`-p`, followed by the homotopy equivalence
{name}`TauCeti.equatorHomotopyEquiv` of $`S \setminus \{p, -p\}` with the equator. -/
def reducedSingularHomologySphereSuccIso (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) :=
  -- `TauCeti.isIso_reducedMayerVietorisδ_sphere` is a theorem rather than an instance, so it is
  -- supplied to `asIso` explicitly.
  (reducedSingularHomologySuccIso R k).app _ ≪≫
    eqToIso (singularHomologyFunctor_obj_obj_eq_toSSet_homology R (k + 1) _) ≪≫
    @asIso _ _ _ _ (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) k)
      (isIso_reducedMayerVietorisδ_sphere R p k) ≪≫
    (equatorHomotopyEquiv p).reducedSingularHomologyIso R k

/-- The suspension isomorphism is the identification of reduced with ordinary homology in positive
degrees, followed by the reduced Mayer–Vietoris connecting morphism of the cover by the complements
of {lean}`p` and $`-p`, and by the map induced by radial projection of the orthogonal projection
onto $`(\mathbb{R} \cdot p)^{\perp}`. -/
@[simp]
lemma reducedSingularHomologySphereSuccIso_hom (k : ℕ) :
    (reducedSingularHomologySphereSuccIso R p k).hom =
      (reducedSingularHomologyι R (k + 1)).app _ ≫
        TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) k ≫
        (reducedSingularHomologyFunctor R k).map (TopCat.ofHom (equatorHomotopyEquiv p).toFun) := by
  simp only [reducedSingularHomologySphereSuccIso, Iso.trans_hom, Iso.app_hom,
    reducedSingularHomologySuccIso_hom, ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom]
  simp only [eqToIso_singularHomologyFunctor_obj_obj_hom_comp, asIso_hom]
  -- Both remaining compositions use the same `toSSet` homology object definitionally.
  rfl

/-- *Naturality of the suspension isomorphism under linear isometries.* A linear isometry
{lean}`f : E →ₗᵢ[ℝ] F` sending the pole {lean}`p` to the pole {lean}`q` intertwines the suspension
isomorphisms at {lean}`p` and at {lean}`q`, where the equators are related by the restriction
{lean}`f.orthogonalComplementSingletonMap` of {lean}`f` to the orthogonal complements of the poles.
-/
@[reassoc]
lemma reducedSingularHomologySphereSuccIso_hom_naturality {F : Type w} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (q : sphere (0 : F) 1) (hpq : f p = q) (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).map
          (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) ≫
        (reducedSingularHomologySphereSuccIso R q k).hom =
      (reducedSingularHomologySphereSuccIso R p k).hom ≫
        (reducedSingularHomologyFunctor R k).map
          (TopCat.ofHom ⟨(f.orthogonalComplementSingletonMap hpq).unitSphereMap,
            (f.orthogonalComplementSingletonMap hpq).continuous_unitSphereMap⟩) := by
  let g : TopCat.of (sphere (0 : E) 1) ⟶ TopCat.of (sphere (0 : F) 1) :=
    TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩
  have hg : Function.Injective g := fun x y h ↦
    Subtype.ext (f.injective (by simpa [g] using congrArg Subtype.val h))
  have hU : Set.MapsTo g ({p}ᶜ : Set (sphere (0 : E) 1)) {q}ᶜ :=
    fun x hx hgx ↦ hx (hg (hgx.trans (Subtype.ext (by simp [g, hpq])).symm))
  have hV : Set.MapsTo g ({-p}ᶜ : Set (sphere (0 : E) 1)) {-q}ᶜ :=
    fun x hx hgx ↦ hx (hg (hgx.trans (Subtype.ext (by simp [g, hpq]))))
  simp only [reducedSingularHomologySphereSuccIso_hom, Category.assoc]
  -- The inclusion of reduced homology, the Mayer–Vietoris connecting morphism and the radial
  -- projection onto the equator are each natural for `g`.  The first two squares are stated with
  -- ordinary homology in its `toSSet` form, the source of the connecting morphism.
  have hι : (reducedSingularHomologyFunctor R (k + 1)).map g ≫
      (reducedSingularHomologyι R (k + 1)).app (TopCat.of (sphere (0 : F) 1)) =
      (reducedSingularHomologyι R (k + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        SSet.homologyMap (TopCat.toSSet.map g) R (k + 1) :=
    (reducedSingularHomologyι R (k + 1)).naturality g
  have hδ := TopCat.reducedMayerVietorisδ_naturality R (X := TopCat.of (sphere (0 : E) 1))
    isOpen_compl_singleton isOpen_compl_singleton
    (compl_singleton_union_compl_singleton_neg one_ne_zero p)
    isOpen_compl_singleton isOpen_compl_singleton
    (compl_singleton_union_compl_singleton_neg one_ne_zero q)
    g hU hV k
  have hE : (reducedSingularHomologyFunctor R k).map (TopCat.ofHom ⟨(hU.inter_inter hV).restrict,
        g.hom.continuous.restrict (hU.inter_inter hV)⟩) ≫
        (reducedSingularHomologyFunctor R k).map (TopCat.ofHom (equatorHomotopyEquiv q).toFun) =
      (reducedSingularHomologyFunctor R k).map (TopCat.ofHom (equatorHomotopyEquiv p).toFun) ≫
        (reducedSingularHomologyFunctor R k).map
          (TopCat.ofHom ⟨(f.orthogonalComplementSingletonMap hpq).unitSphereMap,
            (f.orthogonalComplementSingletonMap hpq).continuous_unitSphereMap⟩) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext x
    -- The orthogonal projection away from a unit vector, and normalization, commute with `f`.
    simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, TopCat.hom_comp, ConcreteCategory.hom_ofHom,
      ContinuousMap.comp_apply, coe_equatorHomotopyEquiv_apply, NormedSpace.normalize, ← hpq,
      Set.MapsTo.val_restrict_apply, LinearIsometry.coe_unitSphereMap_apply,
      Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
      LinearIsometry.inner_map_map, LinearIsometry.norm_map, norm_eq_of_mem_sphere, one_pow,
      RCLike.ofReal_real_eq_id, id_eq, div_one,
      LinearIsometry.coe_orthogonalComplementSingletonMap_apply, map_smul, map_sub, g]
    rw [← f.map_smul, ← f.map_sub, f.norm_map]
  -- The composites are chained as terms: rewriting would have to match ordinary homology in its
  -- two definitionally equal forms, `singularHomologyFunctor` and `toSSet` homology.
  refine ((Category.assoc _ _ _).symm.trans ((hι =≫ _).trans (Category.assoc _ _ _))).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) ((reassoc_of% hδ) _).symm).trans ?_
  rw [hE]
  exact congrArg (fun t ↦ _ ≫ t) (Category.assoc _ _ _).symm

section Circle

variable {p} (hE : finrank ℝ E = 2) {x : sphere (0 : E) 1}
  (hx : x ∈ ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)))

/-- On the unit circle minus {lean}`p` and $`-p`, the path component of $`-x` is the unique path
component other than that of {lean}`x`. -/
@[instance_reducible]
private def zerothHomotopyComplUnique :
    Unique {c : ZerothHomotopy ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)) //
      c ≠ ZerothHomotopy.mk ⟨x, hx⟩} where
  default := ⟨_, zerothHomotopy_mk_neg_ne_of_finrank_eq_two hE hx⟩
  uniq := by
    rintro ⟨c, hc⟩
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact Subtype.ext ((zerothHomotopy_mk_eq_or_eq_neg hx y).resolve_left hc)

/-- *The first homology of a circle through its Mayer–Vietoris sequence.* For a point {lean}`p` of
the unit circle $`S` of a two-dimensional real inner product space, the Mayer–Vietoris connecting
morphism of the cover of $`S` by the two open arcs $`S \setminus \{p\}` and $`S \setminus \{-p\}`
identifies $`H_1(S)` with the reduced zeroth homology of their intersection, which consists of two
open arcs. For a point {lean}`x` of that intersection, the arcs are the path components of {lean}`x`
and of $`-x`, so this reduced homology is one copy of the coefficient object, generated by
$`[-x] - [x]`. The connecting morphism therefore sends the generator of $`H_1(S)` determined by this
isomorphism to $`[-x] - [x]` ({forward}`TauCeti.singularHomologySphereOneIso_inv_mayerVietorisδ`).
-/
def singularHomologySphereOneIso :
    (TopCat.toSSet.obj (TopCat.of (sphere (0 : E) 1))).homology R 1 ≅ R :=
  haveI := zerothHomotopyComplUnique hE hx
  -- `TauCeti.isIso_reducedMayerVietorisδ_sphere` is a theorem rather than an instance, so it is
  -- supplied to `asIso` explicitly.
  @asIso _ _ _ _ (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) 0)
      (isIso_reducedMayerVietorisδ_sphere R p 0) ≪≫
    reducedSingularHomology₀Iso R (X := TopCat.of ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)))
      ⟨x, hx⟩ ≪≫ coproductUniqueIso _

/-- *The Mayer–Vietoris sequence of a circle covered by two arcs.* The generator of $`H_1(S)` given
by {name}`TauCeti.singularHomologySphereOneIso` is sent by the Mayer–Vietoris connecting morphism of
the cover of $`S` by $`S \setminus \{p\}` and $`S \setminus \{-p\}` to the class $`[-x] - [x]` in
the zeroth homology of $`S \setminus \{p, -p\}`, the difference of points on its two arcs. -/
@[reassoc]
lemma singularHomologySphereOneIso_inv_mayerVietorisδ :
    (singularHomologySphereOneIso R hE hx).inv ≫
        TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) 1 0 =
      singularHomology₀Section R
          (X := TopCat.of ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)))
          ⟨-x, neg_mem_compl_singleton_inter_compl_singleton_neg hx⟩ -
        singularHomology₀Section R
          (X := TopCat.of ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1))) ⟨x, hx⟩ := by
  have := isIso_reducedMayerVietorisδ_sphere R p 0
  let := zerothHomotopyComplUnique hE hx
  -- The inverse of the reduced connecting morphism, followed by the connecting morphism, is the
  -- inclusion of reduced homology.
  have key : inv (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg one_ne_zero p) 0) ≫
      TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg one_ne_zero p) 1 0 =
      (reducedSingularHomologyι R 0).app _ :=
    (IsIso.inv_comp_eq _).2 (TopCat.reducedMayerVietorisδ_comp_ι R _ _ _ 0).symm
  simp only [singularHomologySphereOneIso, Iso.trans_inv, asIso_inv, coproductUniqueIso_inv,
    Category.assoc, key]
  exact ι_reducedSingularHomology₀Iso_inv_ι R (X := TopCat.of ({p}ᶜ ∩ {-p}ᶜ : Set _)) ⟨x, hx⟩
    ⟨-x, neg_mem_compl_singleton_inter_compl_singleton_neg hx⟩
    (zerothHomotopy_mk_neg_ne_of_finrank_eq_two hE hx)

end Circle

section Dimension

/-- *The reduced homology of a sphere vanishes outside its dimension.* For a real inner product
space {lean}`E` of dimension $`n + 1`, the reduced singular homology of its unit sphere vanishes in
every degree $`k \ne n`. -/
theorem isZero_reducedSingularHomologyFunctor_sphere_of_ne {n k : ℕ} (h : finrank ℝ E = n + 1)
    (hk : k ≠ n) :
    IsZero ((reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1))) := by
  induction n generalizing E k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0).mpr zero_le_one).coe_sort
    have : Fact (finrank ℝ E = 0 + 1) := ⟨h⟩
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 0
    have hE : finrank ℝ (ℝ ∙ (p : E))ᗮ = 0 :=
      Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)
    have : Subsingleton (ℝ ∙ (p : E))ᗮ := Module.finrank_zero_iff.mp hE
    have : IsEmpty (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) :=
      Set.isEmpty_coe_sort.mpr (sphere_eq_empty_of_subsingleton one_ne_zero)
    exact (isZero_reducedSingularHomologyFunctor_of_isEmpty R
      (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) k).of_iso
      (reducedSingularHomologySphereSuccIso R p k)
  | succ n ih =>
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0).mpr zero_le_one).coe_sort
    have : Fact (finrank ℝ E = (n + 1) + 1) := ⟨h⟩
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (n + 1)
    cases k with
    | zero =>
      have : PathConnectedSpace (sphere (0 : E) 1) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, h]
          exact_mod_cast (by omega : 1 < n + 1 + 1)) 0 zero_le_one)
      exact isZero_reducedSingularHomologyFunctor_zero R (TopCat.of (sphere (0 : E) 1))
    | succ k =>
      exact (ih (Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p))
        (fun hkn ↦ hk (by omega))).of_iso (reducedSingularHomologySphereSuccIso R p k)

/-- The recursion behind {forward}`TauCeti.reducedSingularHomologySphereIso`, with the space as an
explicit argument so that it can vary along the induction on the dimension. -/
private def reducedSingularHomologySphereIsoAux :
    (n : ℕ) → (E : Type w) → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
      OrthonormalBasis (Fin (n + 1)) ℝ E →
      ((reducedSingularHomologyFunctor R n).obj (TopCat.of (sphere (0 : E) 1)) ≅ R)
  | 0, _, _, _, b =>
    reducedSingularHomologySphereZeroIso R (by simp [finrank_eq_card_basis b.toBasis])
      ⟨b 0, by simp⟩
  | n + 1, _, _, _, b =>
    reducedSingularHomologySphereSuccIso R ⟨b (Fin.last _), by simp⟩ n ≪≫
      reducedSingularHomologySphereIsoAux n _ b.orthogonalLast

/-- *The reduced homology of a sphere in its dimension.* An orthonormal basis {lean}`b` of a real
inner product space {lean}`E`, indexed by {lean}`Fin (n + 1)`, determines an isomorphism between the
reduced singular homology of the unit sphere of {lean}`E` in degree {lean}`n` and one copy of the
coefficient object, that is, a generator of $`H^{\mathrm{red}}_{n}(S^n)`.

In degree zero the sphere is $`\{b(0), -b(0)\}` and the generator is the class $`[-b(0)] - [b(0)]`
({forward}`TauCeti.reducedSingularHomologySphereIso_inv_ι`). In positive degree the isomorphism is
the suspension isomorphism {name}`TauCeti.reducedSingularHomologySphereSuccIso` at the last basis
vector, followed by the isomorphism for the equator determined by the remaining basis vectors
{lean}`b.orthogonalLast` ({forward}`TauCeti.reducedSingularHomologySphereIso_succ`). Linear
isometries matching two bases carry one generator to the other
({forward}`TauCeti.reducedSingularHomologySphereIso_hom_naturality`). -/
def reducedSingularHomologySphereIso {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  reducedSingularHomologySphereIsoAux R n E b

/-- In degree zero, {name}`TauCeti.reducedSingularHomologySphereIso` is the zero-sphere isomorphism
{name}`TauCeti.reducedSingularHomologySphereZeroIso` at the basis vector {lean}`b 0`. -/
@[simp]
lemma reducedSingularHomologySphereIso_zero (b : OrthonormalBasis (Fin 1) ℝ E) :
    reducedSingularHomologySphereIso R b =
      reducedSingularHomologySphereZeroIso R (by simp [finrank_eq_card_basis b.toBasis])
        ⟨b 0, by simp⟩ :=
  (rfl)

/-- In degree $`n + 1`, {name}`TauCeti.reducedSingularHomologySphereIso` is the suspension
isomorphism at the last basis vector, followed by the isomorphism for the equator determined by the
remaining basis vectors. -/
@[simp]
lemma reducedSingularHomologySphereIso_succ {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ E) :
    reducedSingularHomologySphereIso R b =
      reducedSingularHomologySphereSuccIso R ⟨b (Fin.last _), by simp⟩ n ≪≫
        reducedSingularHomologySphereIso R b.orthogonalLast :=
  (rfl)

/-- *The generator of the reduced homology of the zero-sphere* determined by an orthonormal basis
{lean}`b` of a one-dimensional space is the class $`[-b(0)] - [b(0)]`. -/
-- Not a simp lemma: `reducedSingularHomologyι_zero_app` rewrites the degree-zero inclusion
-- inside the left-hand side first, so this would fail the `simpNF` linter.
@[reassoc]
lemma reducedSingularHomologySphereIso_inv_ι (b : OrthonormalBasis (Fin 1) ℝ E) :
    (reducedSingularHomologySphereIso R b).inv ≫
        (reducedSingularHomologyι R 0).app (TopCat.of (sphere (0 : E) 1)) =
      singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) (-⟨b 0, by simp⟩) -
        singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) ⟨b 0, by simp⟩ :=
  reducedSingularHomologySphereZeroIso_inv_ι R _ _

/-- The degree-zero case of {forward}`TauCeti.reducedSingularHomologySphereIso_hom_naturality`,
stated for the inverses: on the zero-sphere, {lean}`f` carries the class $`[-b(0)] - [b(0)]` to
$`[-c(0)] - [c(0)]`. -/
private lemma reducedSingularHomologySphereIso_inv_naturality_zero {F : Type w}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (b : OrthonormalBasis (Fin 1) ℝ E)
    (c : OrthonormalBasis (Fin 1) ℝ F) (f : E →ₗᵢ[ℝ] F) (hf : ∀ i, f (b i) = c i) :
    (reducedSingularHomologySphereIso R b).inv ≫
        (reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) =
      (reducedSingularHomologySphereIso R c).inv := by
  rw [← cancel_mono ((reducedSingularHomologyι R 0).app _), Category.assoc,
    (reducedSingularHomologyι R 0).naturality, reducedSingularHomologySphereIso_inv_ι_assoc,
    reducedSingularHomologySphereIso_inv_ι, Preadditive.sub_comp]
  simp only [singularHomology₀Section_naturality]
  congr 2 <;> ext <;> simp [hf]

/-- *Naturality of the generators of the homology of spheres.* Let {lean}`b` and {lean}`c` be
orthonormal bases of real inner product spaces {lean}`E` and {lean}`F`, indexed by
{lean}`Fin (n + 1)`, and let {lean}`f : E →ₗᵢ[ℝ] F` be a linear isometry with $`f(b(i)) = c(i)` for
every $`i`. Then the map induced on $`H^{\mathrm{red}}_{n}` by the restriction of {lean}`f` to the
unit spheres carries the generator determined by {lean}`b` to the generator determined by {lean}`c`.
-/
@[reassoc]
theorem reducedSingularHomologySphereIso_hom_naturality {F : Type w} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (c : OrthonormalBasis (Fin (n + 1)) ℝ F) (f : E →ₗᵢ[ℝ] F) (hf : ∀ i, f (b i) = c i) :
    (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) ≫
        (reducedSingularHomologySphereIso R c).hom =
      (reducedSingularHomologySphereIso R b).hom := by
  induction n generalizing E F with
  | zero =>
    rw [← Iso.eq_comp_inv, ← Iso.inv_comp_eq]
    exact reducedSingularHomologySphereIso_inv_naturality_zero R b c f hf
  | succ n ih =>
    -- The suspension isomorphisms at the last basis vectors are natural, and the restriction of
    -- `f` to the equators matches the remaining basis vectors.
    rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_succ,
      Iso.trans_hom, Iso.trans_hom,
      reducedSingularHomologySphereSuccIso_hom_naturality_assoc R ⟨b (Fin.last _), by simp⟩ f
        ⟨c (Fin.last _), by simp⟩ (hf (Fin.last _))]
    congr 1
    exact ih _ _ _ fun i ↦ Subtype.ext (by simp [hf])

end Dimension

section Orientation

/-- A linear isometry negating the first vector of an orthonormal basis {lean}`b` and fixing the
others acts by $`-1` on the generator determined by {lean}`b`. -/
private lemma reducedSingularHomologySphereIso_hom_neg_zero {F : Type w} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ F) (f : F →ₗᵢ[ℝ] F)
    (h₀ : f (b 0) = -b 0) (h : ∀ i ≠ 0, f (b i) = b i) :
    (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) ≫
        (reducedSingularHomologySphereIso R b).hom =
      -(reducedSingularHomologySphereIso R b).hom := by
  induction n generalizing F with
  | zero =>
    suffices (reducedSingularHomologySphereIso R b).inv ≫
        (reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) =
        -(reducedSingularHomologySphereIso R b).inv by
      rw [← cancel_epi (reducedSingularHomologySphereIso R b).inv, reassoc_of% this]
      simp
    -- `f` carries the class `[-b 0] - [b 0]` to `[b 0] - [-b 0]`.
    rw [← cancel_mono ((reducedSingularHomologyι R 0).app _), Category.assoc,
      (reducedSingularHomologyι R 0).naturality, reducedSingularHomologySphereIso_inv_ι_assoc]
    simp only [Preadditive.neg_comp, reducedSingularHomologySphereIso_inv_ι, Preadditive.sub_comp,
      neg_sub, singularHomology₀Section_naturality]
    congr 2 <;> ext <;> simp [h₀]
  | succ n ih =>
    -- `f` fixes the last basis vector, so it commutes with the suspension isomorphism there, and
    -- its restriction to the equator negates the first vector of `b.orthogonalLast`.
    have hlast : f (b (Fin.last _)) = b (Fin.last _) := h _ Fin.last_pos.ne'
    rw [reducedSingularHomologySphereIso_succ, Iso.trans_hom,
      reducedSingularHomologySphereSuccIso_hom_naturality_assoc R ⟨b (Fin.last _), by simp⟩ f
        ⟨b (Fin.last _), by simp⟩ hlast,
      ih _ _ ?_ ?_, Preadditive.comp_neg]
    · apply Subtype.ext
      rw [LinearIsometry.coe_orthogonalComplementSingletonMap_apply, Submodule.coe_neg,
        OrthonormalBasis.coe_orthogonalLast_apply, Fin.castSucc_zero, h₀]
    · intro i hi
      apply Subtype.ext
      rw [LinearIsometry.coe_orthogonalComplementSingletonMap_apply,
        OrthonormalBasis.coe_orthogonalLast_apply]
      exact h _ (by rwa [ne_eq, Fin.castSucc_eq_zero_iff])

/-- *A reflection acts by $`-1` on the homology of a sphere.* For a real inner product space
{lean}`E` of dimension $`n + 1` and a nonzero vector {lean}`v`, the reflection of {lean}`E` in the
hyperplane {lean}`(ℝ ∙ v)ᗮ` induces $`-1` on the reduced homology $`H^{\mathrm{red}}_{n}(S)` of the
unit sphere $`S` of {lean}`E`. -/
theorem reducedSingularHomologyFunctor_map_reflection_unitSphereMap {n : ℕ}
    (hE : finrank ℝ E = n + 1) {v : E} (hv : v ≠ 0) :
    (reducedSingularHomologyFunctor R n).map (TopCat.ofHom
        ⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
          (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩) = -𝟙 _ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- Extend the unit vector `‖v‖⁻¹ • v` to an orthonormal basis `b` with `b 0 = ‖v‖⁻¹ • v`.
  obtain ⟨b, hb₀⟩ := exists_orthonormalBasis_fin_apply_zero_eq hE
    (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv)
  rw [← cancel_mono (reducedSingularHomologySphereIso R b).hom, Preadditive.neg_comp,
    Category.id_comp]
  refine reducedSingularHomologySphereIso_hom_neg_zero R b _ ?_ fun i hi ↦ ?_
  · simp [hb₀, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  · refine Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
    have : inner ℝ (b 0) (b i) = 0 := b.orthonormal.2 hi.symm
    rw [hb₀, real_inner_smul_left] at this
    simpa [hv] using this

/-- A product of hyperplane reflections of {lean}`E` acts on $`H^{\mathrm{red}}_{n}(S)` by the sign
of its determinant. -/
private lemma reducedSingularHomologyFunctor_map_list_prod_reflection {n : ℕ}
    (hE : finrank ℝ E = n + 1) (l : List E) :
    (reducedSingularHomologyFunctor R n).map (TopCat.ofHom
        ⟨(l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod.toLinearIsometry.unitSphereMap,
          (l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod.toLinearIsometry.continuous_unitSphereMap⟩) =
      (SignType.sign (LinearMap.det
        (l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod.toLinearIsometry.toLinearMap) : ℤ) • 𝟙 _ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- Induction on the number of factors.
  induction l with
  | nil =>
    -- The empty product is the identity, of determinant one.
    have h₁ : TopCat.ofHom ⟨(1 : E ≃ₗᵢ[ℝ] E).toLinearIsometry.unitSphereMap,
        (1 : E ≃ₗᵢ[ℝ] E).toLinearIsometry.continuous_unitSphereMap⟩ =
        𝟙 (TopCat.of (sphere (0 : E) 1)) := by
      ext; simp
    have h₂ : (1 : E ≃ₗᵢ[ℝ] E).toLinearIsometry.toLinearMap = LinearMap.id := by
      ext; simp
    simp [h₁, h₂]
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    set φ := (l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod
    rcases eq_or_ne v 0 with rfl | hv
    · -- The reflection in `(ℝ ∙ 0)ᗮ = ⊤` is the identity.
      have h₁ : (ℝ ∙ (0 : E))ᗮ.reflection = 1 := LinearIsometryEquiv.ext fun x ↦
        Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [h₁, one_mul]
      exact ih
    -- Otherwise the reflection acts by `-1` and has determinant `(-1) ^ finrank (ℝ ∙ v) = -1`.
    have hcomp : TopCat.ofHom ⟨((ℝ ∙ v)ᗮ.reflection * φ).toLinearIsometry.unitSphereMap,
        ((ℝ ∙ v)ᗮ.reflection * φ).toLinearIsometry.continuous_unitSphereMap⟩ =
        TopCat.ofHom ⟨φ.toLinearIsometry.unitSphereMap,
            φ.toLinearIsometry.continuous_unitSphereMap⟩ ≫
          TopCat.ofHom ⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
            (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ := by
      ext; simp
    have hdet : (SignType.sign (LinearMap.det
        ((ℝ ∙ v)ᗮ.reflection * φ).toLinearIsometry.toLinearMap) : ℤ) =
        -SignType.sign (LinearMap.det φ.toLinearIsometry.toLinearMap) := by
      have : ((ℝ ∙ v)ᗮ.reflection * φ).toLinearIsometry.toLinearMap =
          (ℝ ∙ v)ᗮ.reflection.toLinearMap ∘ₗ φ.toLinearIsometry.toLinearMap := by
        ext; simp
      rw [this, LinearMap.det_comp, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hv]
      simp [Left.sign_neg]
    rw [hcomp, Functor.map_comp, ih,
      reducedSingularHomologyFunctor_map_reflection_unitSphereMap R hE hv, hdet]
    simp

/-- *A linear isometry acts on the homology of a sphere by the sign of its determinant.* For a real
inner product space {lean}`E` of dimension $`n + 1` and a linear isometry {lean}`f : E →ₗᵢ[ℝ] E`,
the restriction of {lean}`f` to the unit sphere $`S` induces multiplication by
$`\operatorname{sign}(\det f) = \pm1` on $`H^{\mathrm{red}}_{n}(S)`. -/
theorem reducedSingularHomologyFunctor_map_unitSphereMap {n : ℕ} (hE : finrank ℝ E = n + 1)
    (f : E →ₗᵢ[ℝ] E) :
    (reducedSingularHomologyFunctor R n).map
        (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) =
      (SignType.sign (LinearMap.det f.toLinearMap) : ℤ) • 𝟙 _ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- By the Cartan–Dieudonné theorem, `f` is a product of reflections.
  obtain ⟨l, -, hl⟩ := (f.toLinearIsometryEquiv rfl).reflections_generate_dim
  obtain rfl : f = (l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod.toLinearIsometry :=
    LinearIsometry.ext fun x ↦ by simp [← hl]
  exact reducedSingularHomologyFunctor_map_list_prod_reflection R hE l

/-- *A linear isometry acts on the top homology of a sphere by the sign of its determinant.* For a
real inner product space {lean}`E` of dimension $`n + 2` and a linear isometry
{lean}`f : E →ₗᵢ[ℝ] E`, the restriction of {lean}`f` to the unit sphere $`S` induces multiplication
by $`\operatorname{sign}(\det f) = \pm1` on $`H_{n+1}(S)`. -/
theorem singularHomologyFunctor_map_unitSphereMap {n : ℕ} (hE : finrank ℝ E = n + 2)
    (f : E →ₗᵢ[ℝ] E) :
    ((AlgebraicTopology.singularHomologyFunctor C (n + 1)).obj R).map
        (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩) =
      (SignType.sign (LinearMap.det f.toLinearMap) : ℤ) • 𝟙 _ := by
  -- In positive degrees ordinary and reduced homology agree naturally.
  have h := (reducedSingularHomologySuccIso R n).hom.naturality
    (TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩)
  rw [reducedSingularHomologyFunctor_map_unitSphereMap R hE] at h
  rw [← cancel_epi ((reducedSingularHomologySuccIso R n).hom.app _), ← h]
  simp

/-- *Change of basis for the generators of the homology of spheres.* For two orthonormal bases
{lean}`b` and {lean}`c` of a real inner product space, indexed by {lean}`Fin (n + 1)`, the generator
of $`H^{\mathrm{red}}_{n}(S)` determined by {lean}`c` is $`\operatorname{sign}(\det_b c) = \pm1`
times the generator determined by {lean}`b`. -/
theorem reducedSingularHomologySphereIso_hom_eq_sign_det_smul {n : ℕ}
    (b c : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologySphereIso R c).hom =
      (SignType.sign (b.toBasis.det c) : ℤ) • (reducedSingularHomologySphereIso R b).hom := by
  -- The linear isometry `f` carrying `b` to `c` has determinant `det_b c`.
  let f := b.equiv c (Equiv.refl _)
  have hf : ∀ i, f (b i) = c i := by simp [f]
  have hdet : LinearMap.det f.toLinearIsometry.toLinearMap = b.toBasis.det c :=
    b.det_equiv_refl c
  have hsq : (SignType.sign (b.toBasis.det c) : ℤ) * SignType.sign (b.toBasis.det c) = 1 := by
    rcases b.det_to_matrix_orthonormalBasis_real c with h | h <;> simp [h]
  have := reducedSingularHomologySphereIso_hom_naturality R b c f.toLinearIsometry hf
  rw [reducedSingularHomologyFunctor_map_unitSphereMap R
      (by simp [finrank_eq_card_basis b.toBasis]),
    hdet, Preadditive.zsmul_comp, Category.id_comp] at this
  rw [← this, smul_smul, hsq, one_smul]

/-- *The generator of the homology of a sphere depends only on the orientation.*  Two
orthonormal bases of a real inner product space with the same orientation determine the same
isomorphism $`H^{\mathrm{red}}_{n}(S) \cong R`. -/
theorem reducedSingularHomologySphereIso_eq_of_orientation_eq {n : ℕ}
    {b c : OrthonormalBasis (Fin (n + 1)) ℝ E}
    (h : b.toBasis.orientation = c.toBasis.orientation) :
    reducedSingularHomologySphereIso R b = reducedSingularHomologySphereIso R c := by
  ext
  simp [reducedSingularHomologySphereIso_hom_eq_sign_det_smul R b c,
    b.det_to_matrix_orthonormalBasis_of_same_orientation c h]

/-- *Reversing the orientation negates the generator of the homology of a sphere.*  Two
orthonormal bases of a real inner product space with opposite orientations determine
isomorphisms $`H^{\mathrm{red}}_{n}(S) \cong R` differing by a sign. -/
theorem reducedSingularHomologySphereIso_hom_eq_neg_of_orientation_ne {n : ℕ}
    {b c : OrthonormalBasis (Fin (n + 1)) ℝ E}
    (h : b.toBasis.orientation ≠ c.toBasis.orientation) :
    (reducedSingularHomologySphereIso R c).hom = -(reducedSingularHomologySphereIso R b).hom := by
  simp [reducedSingularHomologySphereIso_hom_eq_sign_det_smul R b c,
    b.det_to_matrix_orthonormalBasis_of_opposite_orientation c h]

/-- *The antipodal map acts by $`(-1)^{n + 1}` on the homology of a sphere.* For a real inner
product space {lean}`E` of dimension $`n + 1`, the antipodal map $`x \mapsto -x` of the unit sphere
$`S` of {lean}`E` induces multiplication by $`(-1)^{n + 1}` on $`H^{\mathrm{red}}_{n}(S)`, the
determinant of $`-1` on {lean}`E`. -/
theorem reducedSingularHomologyFunctor_map_sphere_neg {n : ℕ} (hE : finrank ℝ E = n + 1) :
    (reducedSingularHomologyFunctor R n).map
        (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩ : TopCat.of (sphere (0 : E) 1) ⟶ _) =
      (-1 : ℤ) ^ (n + 1) • 𝟙 _ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have h : (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩ : TopCat.of (sphere (0 : E) 1) ⟶ _) =
      TopCat.ofHom ⟨(LinearIsometryEquiv.neg ℝ).toLinearIsometry.unitSphereMap,
        (LinearIsometryEquiv.neg ℝ).toLinearIsometry.continuous_unitSphereMap⟩ := by
    ext; simp
  have hdet : (LinearIsometryEquiv.neg ℝ (E := E)).toLinearIsometry.toLinearMap =
      (-1 : ℝ) • LinearMap.id := by
    ext; simp
  rw [h, reducedSingularHomologyFunctor_map_unitSphereMap R hE, hdet, LinearMap.det_smul]
  simp [hE, sign_pow]

/-- *The antipodal map acts by $`(-1)^{n + 2}` on the top homology of a sphere.* For a real inner
product space {lean}`E` of dimension $`n + 2`, the antipodal map $`x \mapsto -x` of the unit sphere
$`S` of {lean}`E` induces multiplication by $`(-1)^{n + 2}` on $`H_{n+1}(S)`. -/
theorem singularHomologyFunctor_map_sphere_neg {n : ℕ} (hE : finrank ℝ E = n + 2) :
    ((AlgebraicTopology.singularHomologyFunctor C (n + 1)).obj R).map
        (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩ : TopCat.of (sphere (0 : E) 1) ⟶ _) =
      (-1 : ℤ) ^ (n + 2) • 𝟙 _ := by
  -- In positive degrees ordinary and reduced homology agree naturally.
  have h := (reducedSingularHomologySuccIso R n).hom.naturality
    (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩ : TopCat.of (sphere (0 : E) 1) ⟶ _)
  rw [reducedSingularHomologyFunctor_map_sphere_neg R hE] at h
  rw [← cancel_epi ((reducedSingularHomologySuccIso R n).hom.app _), ← h]
  simp

/-- *The antipodal map acts by $`(-1)^{n + 2}` on the top ordinary homology of a sphere.* For a real
inner product space {lean}`E` of dimension $`n + 2` and a ring {lean}`k`, the antipodal map
$`x \mapsto -x` of the unit sphere $`S` of {lean}`E` acts on $`H_{n+1}(S; k)` by $`(-1)^{n + 2}`:
the elementwise form of {name}`TauCeti.singularHomologyFunctor_map_sphere_neg`. -/
theorem singularHomologyMap_sphere_neg_apply (k : Type w) [Ring k] {n : ℕ}
    (hE : finrank ℝ E = n + 2)
    (y : ((singularChains k).obj (TopCat.of (sphere (0 : E) 1))).homology (n + 1)) :
    ContinuousMap.singularHomologyMap k (n + 1) ⟨Neg.neg, continuous_neg⟩ y =
      (-1 : ℤ) ^ (n + 2) • y := by
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    singularHomologyFunctor_map_sphere_neg (ModuleCat.of k k) hE, ModuleCat.hom_zsmul,
    ModuleCat.hom_id]
  -- The homology of `singularChains k`, where `y` lies, is by definition the object of the
  -- singular homology functor (`TauCeti.singularHomologyFunctor_obj_obj`), so `rw` cannot apply
  -- `LinearMap.smul_apply` and `LinearMap.id_apply` across the two types; they close the goal by
  -- definition.
  rfl

end Orientation

section TopCatSphere

/-- *The reduced homology of {lean}`TopCat.sphere n` vanishes outside degree {lean}`n`.* -/
theorem isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne {n k : ℕ} (hk : k ≠ n) :
    IsZero ((reducedSingularHomologyFunctor R k).obj (TopCat.sphere.{w} n)) :=
  (isZero_reducedSingularHomologyFunctor_sphere_of_ne R (finrank_euclideanSpace_ulift_fin (n + 1))
    hk).of_iso ((diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.reducedSingularHomologyIso R k)

/-- *The homology of {lean}`TopCat.sphere n` vanishes in positive degrees other than {lean}`n`.* -/
theorem isZero_singularHomologyFunctor_topCatSphere_of_ne {n q : ℕ} (hq : q + 1 ≠ n) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor C (q + 1)).obj R).obj
      (TopCat.sphere.{w} n)) :=
  (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R hq).of_iso
    ((reducedSingularHomologySuccIso R q).app _).symm

/-- *The standard generator of the reduced homology of {lean}`TopCat.sphere n`.* The reduced
homology of {lean}`TopCat.sphere n` in degree {lean}`n` is one copy of the coefficient object,
through the homeomorphism {name}`TauCeti.diskBoundaryHomeomorph` with the unit sphere of
{lean}`EuclideanSpace ℝ (ULift (Fin (n + 1)))` and the generator
{name}`TauCeti.reducedSingularHomologySphereIso` determined by the standard basis of that space, in
its order. The generator involves no choices: by
{name}`TauCeti.reducedSingularHomologySphereIso_succ` it is obtained from the class
$`[-e_0] - [e_0]` of the zero-sphere by suspending successively at the last standard basis vector.
-/
def reducedSingularHomologyTopCatSphereIso (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.sphere.{w} n) ≅ R :=
  (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.reducedSingularHomologyIso R n ≪≫
    reducedSingularHomologySphereIso R
      ((EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift)

/-- The standard generator of $`H^{\mathrm{red}}_{n}(S^n)` is the map induced by the homeomorphism
{name}`TauCeti.diskBoundaryHomeomorph` with the unit sphere of
{lean}`EuclideanSpace ℝ (ULift (Fin (n + 1)))`, followed by the generator
{name}`TauCeti.reducedSingularHomologySphereIso` of that sphere determined by its standard basis. -/
@[simp]
lemma reducedSingularHomologyTopCatSphereIso_hom (n : ℕ) :
    (reducedSingularHomologyTopCatSphereIso R n).hom =
      (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.toFun) ≫
        (reducedSingularHomologySphereIso R
          ((EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift)).hom :=
  -- The source object of the composite is `TopCat.sphere n` only up to unfolding, so `simp` and
  -- `rw` cannot apply `Iso.trans_hom` here; the equations are chained as terms instead.
  (Iso.trans_hom _ _).trans
    (congrArg (· ≫ _) (ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom R _ n))

/-- *The antipodal map acts by $`(-1)^{n + 1}` on the homology of {lean}`TopCat.sphere n`*, the
boundary of the $`(n + 1)`-disk. -/
theorem reducedSingularHomologyFunctor_map_diskBoundaryNeg (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map (diskBoundaryNeg.{w} (n + 1)) =
      (-1 : ℤ) ^ (n + 1) • 𝟙 _ := by
  -- Transport `TauCeti.reducedSingularHomologyFunctor_map_sphere_neg` along the homeomorphism
  -- `TauCeti.diskBoundaryHomeomorph`, which commutes with negation since it is linear.
  have hneg (x : TopCat.diskBoundary.{w} (n + 1)) :
      diskBoundaryHomeomorph (n + 1) (diskBoundaryNeg (n + 1) x) =
      -diskBoundaryHomeomorph (n + 1) x := by
    apply (diskBoundaryHomeomorph (n + 1)).symm.injective
    apply ULift.ext
    apply Subtype.ext
    ext i
    -- The coordinates of `x` are those of its image under `diskBoundaryHomeomorph`.
    have hx : (x.down : EuclideanSpace ℝ (Fin (n + 1))) i =
        (diskBoundaryHomeomorph (n + 1) x : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))))
          (ULift.up i) :=
      (congrArg (fun z : TopCat.diskBoundary.{w} (n + 1) ↦
          (z.down : EuclideanSpace ℝ (Fin (n + 1))) i)
        ((diskBoundaryHomeomorph (n + 1)).symm_apply_apply x)).symm.trans
        (diskBoundaryHomeomorph_symm_apply_down_apply _ i)
    refine (congrArg (fun z : TopCat.diskBoundary.{w} (n + 1) ↦
        (z.down : EuclideanSpace ℝ (Fin (n + 1))) i)
      ((diskBoundaryHomeomorph (n + 1)).symm_apply_apply (diskBoundaryNeg (n + 1) x))).trans
      (Eq.trans ?_ (diskBoundaryHomeomorph_symm_apply_down_apply _ i).symm)
    simp only [diskBoundaryNeg_apply_down, coe_neg_sphere, PiLp.neg_apply, hx]
  let e := TopCat.isoOfHomeo (X := TopCat.diskBoundary.{w} (n + 1))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1))
    (diskBoundaryHomeomorph (n + 1))
  have hcomm : diskBoundaryNeg (n + 1) ≫ e.hom = e.hom ≫ TopCat.ofHom ⟨Neg.neg, continuous_neg⟩ :=
    TopCat.ext fun x ↦ hneg x
  rw [← cancel_mono ((reducedSingularHomologyFunctor R n).map e.hom), ← Functor.map_comp, hcomm,
    Functor.map_comp,
    reducedSingularHomologyFunctor_map_sphere_neg R (finrank_euclideanSpace_ulift_fin (n + 1)),
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

/-- *An orthogonal map acts on the homology of {lean}`TopCat.sphere n` by the sign of its
determinant.* For a linear isometry {lean}`g` of $`\mathbb{R}^{n+1}`, its restriction
{lean}`LinearIsometryEquiv.diskBoundaryMap g` to the boundary of the $`(n + 1)`-disk induces
multiplication by $`\operatorname{sign}(\det g) = \pm1` on $`H^{\mathrm{red}}_{n}`. -/
theorem reducedSingularHomologyFunctor_map_diskBoundaryMap {n : ℕ}
    (g : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (reducedSingularHomologyFunctor R n).map (LinearIsometryEquiv.diskBoundaryMap.{w} g) =
      (SignType.sign (LinearMap.det g.toLinearMap) : ℤ) • 𝟙 _ := by
  -- Transport `TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap` along the homeomorphism
  -- `TauCeti.diskBoundaryHomeomorph`, the restriction of the linear isometry `L` reindexing the
  -- coordinates, which conjugates `g` to `f`.
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.ulift.{w}.symm : Fin (n + 1) ≃ ULift.{w} (Fin (n + 1))) with hL
  set f := (L.symm.trans (g.trans L)).toLinearIsometry with hfL
  have hdet : LinearMap.det f.toLinearMap = LinearMap.det g.toLinearMap :=
    LinearMap.det_conj g.toLinearMap L.toLinearEquiv
  have hf (x : TopCat.diskBoundary.{w} (n + 1)) :
      diskBoundaryHomeomorph (n + 1) (g.diskBoundaryMap x) =
        f.unitSphereMap (diskBoundaryHomeomorph (n + 1) x) := by
    refine Subtype.ext ?_
    simp [hfL, coe_diskBoundaryHomeomorph_apply, ← hL]
  let e := TopCat.isoOfHomeo (X := TopCat.diskBoundary.{w} (n + 1))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1))
    (diskBoundaryHomeomorph (n + 1))
  have hcomm : g.diskBoundaryMap ≫ e.hom =
      e.hom ≫ TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :=
    TopCat.ext fun x ↦ hf x
  rw [← cancel_mono ((reducedSingularHomologyFunctor R n).map e.hom), ← Functor.map_comp, hcomm,
    Functor.map_comp,
    reducedSingularHomologyFunctor_map_unitSphereMap R (finrank_euclideanSpace_ulift_fin (n + 1)),
    hdet, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

/-- With coefficients in a ring {lean}`k`, the top homology of {lean}`TopCat.sphere (m + 1)` is
spanned by the standard generator: every $`z \in H_{m+1}(S^{m+1}; k)` is $`r \cdot \iota(g)`, where
$`g` is the standard generator of {name}`TauCeti.reducedSingularHomologyTopCatSphereIso` and $`r` is
the coordinate of {lean}`z`. -/
theorem singularHomology_topCatSphere_eq_smul_generator {k : Type w} [Ring k] (m : ℕ)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) (m + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{w} (m + 1))) :
    z = (reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (m + 1)).hom
        (((reducedSingularHomologySuccIso (ModuleCat.of k k) m).app _).inv z) •
      (reducedSingularHomologyι (ModuleCat.of k k) (m + 1)).app _
        ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (m + 1)).inv (1 : k)) := by
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply,
    ← reducedSingularHomologySuccIso_hom]
  exact (Iso.inv_hom_id_apply ((reducedSingularHomologySuccIso _ m).app _) z).symm

/-- *The standard generator of $`H^{\mathrm{red}}_{n}(S^n)`, read on the unit sphere of
{lean}`EuclideanSpace ℝ (Fin (n + 1))`.* In the smallest universe, {lean}`TopCat.sphere n` is the
universe lift of that unit sphere, and {name}`ULift.down` carries its standard generator
{name}`TauCeti.reducedSingularHomologyTopCatSphereIso` to the generator
{name}`TauCeti.reducedSingularHomologySphereIso` determined by the standard basis. -/
@[reassoc]
theorem reducedSingularHomologyTopCatSphereIso_inv_comp_map_uliftDown {C : Type u}
    [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C) (n : ℕ) :
    (reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩ :
            TopCat.sphere.{0} n ⟶ TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
      (reducedSingularHomologySphereIso R (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)).inv := by
  -- `ULift.down` is `TauCeti.diskBoundaryHomeomorph` followed by the linear isometry `L`
  -- reindexing the coordinates back along `Equiv.ulift`, which matches the two standard bases.
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.ulift.{0} : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1)) with hL
  have hbasis (i : Fin (n + 1)) :
      L.toLinearIsometry
          (((EuclideanSpace.basisFun (ULift.{0} (Fin (n + 1))) ℝ).reindex Equiv.ulift) i) =
        EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
    simp [hL]
  let e := TopCat.isoOfHomeo (X := TopCat.sphere.{0} n)
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) 1))
    (diskBoundaryHomeomorph (n + 1))
  have hdown : (TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩ :
        TopCat.sphere.{0} n ⟶ TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
      e.hom ≫ TopCat.ofHom ⟨L.toLinearIsometry.unitSphereMap,
          L.toLinearIsometry.continuous_unitSphereMap⟩ := by
    refine TopCat.ext fun x ↦ Subtype.ext ?_
    -- `diskBoundaryHomeomorph` reindexes the coordinates along `Equiv.ulift.symm`, which is
    -- `L.symm` on the underlying vectors, and `L` undoes it.
    have h : (diskBoundaryHomeomorph (n + 1) x : EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) =
        L.symm x.down := by
      rw [hL, LinearIsometryEquiv.piLpCongrLeft_symm]
      exact coe_diskBoundaryHomeomorph_apply x
    exact ((congrArg L h).trans (L.apply_symm_apply _)).symm.trans
      (L.toLinearIsometry.coe_unitSphereMap_apply _).symm
  -- `e.hom` is the map `TauCeti.reducedSingularHomologyTopCatSphereIso_hom` starts with, written
  -- through `TopCat.isoOfHomeo`; the last step closes this difference of presentation.
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv, reducedSingularHomologyTopCatSphereIso_hom,
    ← reducedSingularHomologySphereIso_hom_naturality R _ _ _ hbasis, hdown, Functor.map_comp,
    Category.assoc]
  rfl

end TopCatSphere

section TopCatSphereGenerator

variable (k : Type w) [Ring k]

/-- *The standard generator of $`H_{n+1}(S^{n+1}; k)`*: the standard generator
{name}`TauCeti.reducedSingularHomologyTopCatSphereIso` of the reduced homology, included in ordinary
homology. -/
def singularHomologyTopCatSphereGenerator (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{w} (n + 1)) :=
  (reducedSingularHomologyι (ModuleCat.of k k) (n + 1)).app (TopCat.sphere (n + 1))
    ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (n + 1)).inv 1)

lemma singularHomologyTopCatSphereGenerator_def (n : ℕ) :
    singularHomologyTopCatSphereGenerator k n =
      (reducedSingularHomologyι (ModuleCat.of k k) (n + 1)).app (TopCat.sphere (n + 1))
        ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (n + 1)).inv 1) :=
  (rfl)

/-- *The coordinate along the standard generator*: the linear equivalence
from $`H_{n+1}(S^{n+1}; k)` to $`k` of the standard identification of the reduced homology
{name}`TauCeti.reducedSingularHomologyTopCatSphereIso`, which sends the standard generator
{name}`TauCeti.singularHomologyTopCatSphereGenerator` to $`1`. -/
def singularHomologyTopCatSphereGeneratorCoord (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{w} (n + 1)) ≃ₗ[k] k :=
  (((reducedSingularHomologySuccIso (ModuleCat.of k k) n).app
      (TopCat.sphere.{w} (n + 1))).symm ≪≫
    reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (n + 1)).toLinearEquiv

/-- The inverse of the coordinate along the standard generator sends $`1` to the generator. -/
@[simp]
theorem singularHomologyTopCatSphereGeneratorCoord_symm_one (n : ℕ) :
    (singularHomologyTopCatSphereGeneratorCoord k n).symm 1 =
      singularHomologyTopCatSphereGenerator k n := by
  rw [singularHomologyTopCatSphereGeneratorCoord, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply]
  simp [singularHomologyTopCatSphereGenerator]

/-- The coordinate of the standard generator is $`1`. -/
@[simp]
theorem singularHomologyTopCatSphereGeneratorCoord_singularHomologyTopCatSphereGenerator
    (n : ℕ) :
    singularHomologyTopCatSphereGeneratorCoord k n (singularHomologyTopCatSphereGenerator k n) =
      1 := by
  rw [← singularHomologyTopCatSphereGeneratorCoord_symm_one, LinearEquiv.apply_symm_apply]

/-- *Every class of $`H_{n+1}(S^{n+1}; k)` is a multiple of the standard
generator*, by its coordinate {name}`TauCeti.singularHomologyTopCatSphereGeneratorCoord`. -/
theorem exists_eq_smul_singularHomologyTopCatSphereGenerator (n : ℕ)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{w} (n + 1))) :
    ∃ r : k, x = r • singularHomologyTopCatSphereGenerator k n := by
  refine ⟨singularHomologyTopCatSphereGeneratorCoord k n x, ?_⟩
  rw [← singularHomologyTopCatSphereGeneratorCoord_symm_one, ← LinearEquiv.map_smul, smul_eq_mul,
    mul_one, LinearEquiv.symm_apply_apply]

end TopCatSphereGenerator

end TauCeti

namespace TauCeti

section ThreeSphere

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- The reduced homology of the unit sphere $`S^3` of $`\mathbb{R}^4` vanishes in degree $`1`. -/
theorem isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four :
    IsZero ((reducedSingularHomologyFunctor R 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  isZero_reducedSingularHomologyFunctor_sphere_of_ne R (n := 3) (by simp) (by norm_num)

/-- The reduced homology of the unit sphere $`S^3` of $`\mathbb{R}^4` vanishes in degree $`2`. -/
theorem isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four :
    IsZero ((reducedSingularHomologyFunctor R 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  isZero_reducedSingularHomologyFunctor_sphere_of_ne R (n := 3) (by simp) (by norm_num)

end ThreeSphere

section UnitCircle

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- The unit circle {name}`Circle` of $`\mathbb{C}` has no singular homology in degrees $`k \ge 2`.
-/
theorem isZero_singularHomology_circle_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj (TopCat.of Circle)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := isZero_reducedSingularHomologyFunctor_sphere_of_ne R (E := ℂ) (n := 1) (k := k + 2)
    Complex.finrank_real_complex (by lia)
  exact (h.of_iso ((reducedSingularHomologySuccIso R (k + 1)).app _).symm).of_iso
    (Circle.homeomorphSphere.toHomotopyEquiv.singularHomologyIso R (k + 2))

end UnitCircle

end TauCeti

namespace ModuleCat

open TauCeti AlgebraicTopology

section Free

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k)

/-- The reduced singular homology of a sphere with coefficients in a free module is free. -/
instance free_reducedSingularHomology_sphere [Module.Free k M] (d q : ℕ) :
    Module.Free k ((reducedSingularHomologyFunctor M q).obj (TopCat.sphere.{w} d)) := by
  by_cases h : q = d
  · subst h
    exact .of_equiv (reducedSingularHomologyTopCatSphereIso M q).symm.toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne M (n := d) h)
    infer_instance

/-- The reduced singular homology of a sphere with coefficients in a finitely generated module is
finitely generated. -/
instance finite_reducedSingularHomology_sphere [Module.Finite k M] (d q : ℕ) :
    Module.Finite k ((reducedSingularHomologyFunctor M q).obj (TopCat.sphere.{w} d)) := by
  by_cases h : q = d
  · subst h
    exact .equiv (reducedSingularHomologyTopCatSphereIso M q).symm.toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne M (n := d) h)
    infer_instance

/-- The reduced homology of the sphere $`S^d` has the rank of the coefficients in degree {lean}`d`
and vanishes in every other degree. -/
@[simp]
theorem finrank_reducedSingularHomology_sphere [StrongRankCondition k] (d q : ℕ) :
    Module.finrank k ((reducedSingularHomologyFunctor M q).obj (TopCat.sphere.{w} d)) =
      if q = d then Module.finrank k M else 0 := by
  split_ifs with h
  · subst h
    exact (reducedSingularHomologyTopCatSphereIso M q).toLinearEquiv.finrank_eq
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne M (n := d) h)
    exact Module.finrank_zero_of_subsingleton

/-- The singular homology of a sphere with coefficients in a free module is free. -/
instance free_singularHomology_sphere [Module.Free k M] (d q : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.sphere.{w} d)) :=
  free_singularHomology_of_free_reducedSingularHomology M q

/-- The singular homology of a sphere with coefficients in a finitely generated module is finitely
generated. -/
instance finite_singularHomology_sphere [Module.Finite k M] (d q : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.sphere.{w} d)) :=
  finite_singularHomology_of_finite_reducedSingularHomology M q

/-- *The homology of a sphere.* With coefficients in a free module {lean}`M` of finite rank,
$`H_q(S^d; M)` has rank $`\operatorname{rank} M` in degree {lean}`d`, plus $`\operatorname{rank} M`
in degree zero; so it has rank $`\operatorname{rank} M` in degrees $`0` and {lean}`d` for $`d > 0`,
rank $`2 \operatorname{rank} M` in degree $`0` for $`d = 0`, and vanishes in every other degree. -/
@[simp]
theorem finrank_singularHomology_sphere [StrongRankCondition k] [Module.Free k M]
    [Module.Finite k M] (d q : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.sphere.{w} d)) =
      (if q = d then Module.finrank k M else 0) + if q = 0 then Module.finrank k M else 0 := by
  rw [finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
    finrank_reducedSingularHomology_sphere]

/-- *The homology of the unit sphere of a normed space.* If the real normed space {lean}`E` has
dimension $`d + 1`, then with coefficients in a free module {lean}`M` of finite rank,
$`H_q(S(E); M)` has rank $`\operatorname{rank} M` in degree {lean}`d`, plus $`\operatorname{rank} M`
in degree zero, as for {lean}`TopCat.sphere d` ({name}`ModuleCat.finrank_singularHomology_sphere`).
-/
theorem finrank_singularHomology_sphere_of_finrank_eq_succ [StrongRankCondition k]
    [Module.Free k M] [Module.Finite k M] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hE : Module.finrank ℝ E = d + 1) (q : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.of (Metric.sphere (0 : E) 1))) =
      (if q = d then Module.finrank k M else 0) + if q = 0 then Module.finrank k M else 0 := by
  rw [← finrank_singularHomology_sphere M d q]
  exact (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).mapIso
    (TopCat.isoOfHomeo (TauCeti.sphereHomeomorphTopCatSphere.{w} hE))).toLinearEquiv.finrank_eq

end Free

end ModuleCat

namespace ContinuousMap.HomotopyEquiv

open scoped ContinuousMap

variable {X : Type w} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- *Reduced top homology of a space homotopy equivalent to $`S^n`.* For any $`n : \mathbb{N}` and
any real normed space {lean}`F` of dimension $`n + 1`, a homotopy equivalence
{lean}`e : X ≃ₕ Metric.sphere (0 : F) 1` induces an isomorphism $`\tilde{H}_n(X; R) \cong R`. -/
def reducedSingularHomologySphereIso {n : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = n + 1) :
    (TauCeti.reducedSingularHomologyFunctor R n).obj (TopCat.of X) ≅ R :=
  (e.topCatSphere hF).reducedSingularHomologyIso R n ≪≫
    TauCeti.reducedSingularHomologyTopCatSphereIso R n

@[simp]
theorem reducedSingularHomologySphereIso_hom {n : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = n + 1) :
    (e.reducedSingularHomologySphereIso R hF).hom =
      (TauCeti.reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (e.topCatSphere hF).toFun) ≫
        (TauCeti.reducedSingularHomologyTopCatSphereIso R n).hom :=
  (Iso.trans_hom _ _).trans
    ((reducedSingularHomologyIso_hom R (e.topCatSphere hF) n) =≫
      (TauCeti.reducedSingularHomologyTopCatSphereIso R n).hom)

@[simp]
theorem reducedSingularHomologySphereIso_inv {n : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = n + 1) :
    (e.reducedSingularHomologySphereIso R hF).inv =
      (TauCeti.reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (TauCeti.reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (e.topCatSphere hF).invFun) :=
  (Iso.trans_inv _ _).trans
    (congrArg ((TauCeti.reducedSingularHomologyTopCatSphereIso R n).inv ≫ ·)
      (reducedSingularHomologyIso_inv R (e.topCatSphere hF) n))

/-- *Reduced homology of a space homotopy equivalent to $`S^n` vanishes outside degree {lean}`n`.*
-/
theorem isZero_reducedSingularHomology_of_sphere_of_ne {n k : ℕ}
    (e : X ≃ₕ Metric.sphere (0 : F) 1) (hF : Module.finrank ℝ F = n + 1) (hk : k ≠ n) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor R k).obj (TopCat.of X)) :=
  (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R hk).of_iso
    ((e.topCatSphere hF).reducedSingularHomologyIso R k)

/-- *Top singular homology of a space homotopy equivalent to $`S^n` ($`1 \le n`).* For $`1 \le n`
and {lean}`Module.finrank ℝ F = n + 1`, a homotopy equivalence
{lean}`e : X ≃ₕ Metric.sphere (0 : F) 1` induces an isomorphism $`H_n(X; R) \cong R`. -/
def singularHomologySphereIso {n : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = n + 1) (hn : 1 ≤ n) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of X) ≅ R :=
  match n, hn with
  | m + 1, _ =>
    ((TauCeti.reducedSingularHomologySuccIso R m).app (TopCat.of X)).symm ≪≫
      e.reducedSingularHomologySphereIso R hF

@[simp]
theorem singularHomologySphereIso_succ_hom {m : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = m + 1 + 1) (hm : 1 ≤ m + 1) :
    (e.singularHomologySphereIso R hF hm).hom =
      ((TauCeti.reducedSingularHomologySuccIso R m).app (TopCat.of X)).inv ≫
        (e.reducedSingularHomologySphereIso R hF).hom :=
  Iso.trans_hom _ _

@[simp]
theorem singularHomologySphereIso_succ_inv {m : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = m + 1 + 1) (hm : 1 ≤ m + 1) :
    (e.singularHomologySphereIso R hF hm).inv =
      (e.reducedSingularHomologySphereIso R hF).inv ≫
        ((TauCeti.reducedSingularHomologySuccIso R m).app (TopCat.of X)).hom :=
  Iso.trans_inv _ _

/-- *Singular homology of a space homotopy equivalent to $`S^n` vanishes in positive degrees other
than {lean}`n`.* -/
theorem isZero_singularHomology_of_sphere_of_ne {n k : ℕ} (e : X ≃ₕ Metric.sphere (0 : F) 1)
    (hF : Module.finrank ℝ F = n + 1) (hk₀ : k ≠ 0) (hkn : k ≠ n) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj (TopCat.of X)) :=
  match k, hk₀ with
  | q + 1, _ =>
    (e.isZero_reducedSingularHomology_of_sphere_of_ne R hF hkn).of_iso
      ((TauCeti.reducedSingularHomologySuccIso R q).app (TopCat.of X)).symm

end ContinuousMap.HomotopyEquiv

namespace TauCeti

section BettiNumber

variable (k : Type w) [Ring k] [StrongRankCondition k] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {n : ℕ}

/-- *The Betti numbers of a sphere.* Over a ring with the strong rank condition, such as a division
ring or a nontrivial commutative ring, the unit sphere of a real normed space of dimension $`n + 1`
has Betti number $`1` in degree {lean}`n`, plus $`1` in degree $`0`, and $`0` in every other degree.
For $`n = 0` the sphere is two points, with Betti number $`2` in degree $`0`. -/
theorem bettiNumber_sphere (hE : finrank ℝ E = n + 1) (j : ℕ) :
    bettiNumber k (sphere (0 : E) 1) j = (if j = n then 1 else 0) + if j = 0 then 1 else 0 := by
  simp [bettiNumber_def, ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ _ hE]

/-- *The Betti numbers of a punctured space.* Over a ring with the strong rank condition, the
complement of a point in a real normed space of dimension $`n + 1` has the Betti numbers of the
sphere $`S^n`, to which it is homotopy equivalent: $`1` in degree {lean}`n`, plus $`1` in degree
$`0`, and $`0` in every other degree. For instance $`\mathbb{R}^2 \setminus \{0\}`, like the circle,
has Betti number $`1` in degree $`1`. -/
theorem bettiNumber_compl_singleton (hE : finrank ℝ E = n + 1) (y : E) (j : ℕ) :
    bettiNumber k ({y}ᶜ : Set E) j = (if j = n then 1 else 0) + if j = 0 then 1 else 0 := by
  rw [(complSingletonHomotopyEquivSphere y).bettiNumber_eq k j, bettiNumber_sphere k hE]

end BettiNumber

/-- *The top homology of a sphere is nontrivial.* With coefficients in a nontrivial ring {lean}`k`,
the unit sphere $`S^{n+1}` of a real normed space of dimension $`n + 2` has
$`H_{n+1}(S^{n+1}; k) \cong k` ({name}`ContinuousMap.HomotopyEquiv.singularHomologySphereIso`),
which is nontrivial. For $`k = \mathbb{F}_2`, a sphere of positive dimension does not have the
mod-two homology of a point.
-/
theorem nontrivial_singularHomology_sphere (k : Type w) [Ring k] [Nontrivial k] {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 2) :
    Nontrivial (((singularChains k).obj (TopCat.of (sphere (0 : E) 1))).homology (n + 1)) :=
  have : Nontrivial (ModuleCat.of k k) := inferInstanceAs (Nontrivial k)
  ((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of k k) hE
    (Nat.le_add_left 1 n)).toLinearEquiv.toEquiv.nontrivial

end TauCeti
