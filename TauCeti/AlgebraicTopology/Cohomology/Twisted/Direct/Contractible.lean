/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Disk
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant.Relative
public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative cohomology with values in a local system of a pair with contractible ambient space

Let $`(X, A)` be a pair whose ambient space $`X` is contractible, and $`L` a local coefficient
system on $`X`. A contraction $`H` of $`X` onto a point $`x` identifies $`L` with the constant
system at its fibre $`L(x)` ({name}`TauCeti.LocalCoefficientSystem.isoConstantOfHomotopy`). So
relative cohomology with values in $`L` ({name}`TopPair.directCohomology`) is ordinary relative
singular cohomology with values in $`L(x)` ({forward}`TopPair.directCohomologyIsoOfHomotopy`),
through the relative constant-system comparison {name}`TopPair.directCohomologyConstantIso`.

For the disk pair $`(D^n, S^{n-1})` this carries over the computation of its relative singular
cohomology ({name}`TauCeti.isZero_singularCohomology_diskBoundaryPair_of_ne`,
{name}`TauCeti.singularCohomologyDiskBoundaryPairIso`):

* $`H^j(D^n, S^{n-1}; L) = 0` for $`j \ne n`
  ({forward}`TopPair.isZero_directCohomology_diskBoundaryPair_of_ne`);
* $`H^n(D^n, S^{n-1}; L) \cong L(0)`, by transport along the straight-line contraction
  {name}`TauCeti.diskContraction` onto the centre
  ({forward}`TauCeti.directCohomologyDiskBoundaryPairIso`), naturally in $`L`
  ({forward}`TauCeti.directCohomologyDiskBoundaryPairIso_hom_naturality`).

This is the cohomological counterpart of
{module -checked}`TauCeti.AlgebraicTopology.Singular.Twisted.Contractible`, with cochains valued in
$`L` itself rather than in its dual. It is the disk computation behind the cellular cochains with
values in a local system
({name (scope := "TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains")}`TauCeti.directCellularCochainComplex`),
whose groups are the relative cohomology $`H^n(X^n, X^{n-1}; L)` of consecutive skeleta: the
characteristic maps of the $`n`-cells compare them with the relative cohomology of a disjoint union
of disk pairs.

## Main results

* {forward}`TopPair.directCohomologyIsoOfHomotopy`: $`H^j(X, A; L) \cong H^j(X, A; L(x))` for a
  contraction of $`X` onto $`x`, natural in $`L`
  ({forward}`TopPair.directCohomologyIsoOfHomotopy_hom_naturality`).
* {forward}`TopPair.isZero_directCohomology_diskBoundaryPair_of_ne`: $`H^j(D^n, S^{n-1}; L) = 0` for
  $`j \ne n`.
* {forward}`TauCeti.directCohomologyDiskBoundaryPairIso`: $`H^n(D^n, S^{n-1}; L) \cong L(0)`,
  natural in $`L` ({forward}`TauCeti.directCohomologyDiskBoundaryPairIso_hom_naturality`,
  {forward}`TauCeti.directCohomologyDiskBoundaryPairIso_inv_naturality`); elementwise, this is
  {forward}`TauCeti.directCohomologyCoefficientMap_directCohomologyDiskBoundaryPairIso_inv_apply`.
* {forward}`TauCeti.directCohomologyDiskBoundaryPairIso_constantFunctor_hom`: on a constant system
  it is the comparison with ordinary relative singular cohomology followed by
  {name}`TauCeti.singularCohomologyDiskBoundaryPairIso`.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.1, Theorem 3.5, and Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace TopPair

variable {R : Type u} [CommRing R]

/-- *Relative cohomology with values in a local system of a pair with contractible ambient space*: a
homotopy {lean}`H` from the identity of the ambient space $`X` to the constant map at {lean}`x`
identifies $`H^j(X, A; L)` with the ordinary relative singular cohomology $`H^j(X, A; L(x))`,
through the identification of {lean}`L` with the constant system at $`L(x)` by transport along the
paths traced by {lean}`H`. -/
def directCohomologyIsoOfHomotopy (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, u, u} R P.fst) (j : ℕ) :
    P.directCohomology L j ≅
      P.singularCohomology (ModuleCat.of R R) R (L.obj (FundamentalGroupoid.mk x)) j :=
  asIso (P.directCohomologyCoefficientMap (isoConstantOfHomotopy H L).hom j) ≪≫
    P.directCohomologyConstantIso _ j

/-- {name}`TopPair.directCohomologyIsoOfHomotopy` is the change of coefficients along the
identification of {lean}`L` with a constant system, followed by the comparison of relative
cohomology with values in a constant system and ordinary relative singular cohomology. -/
lemma directCohomologyIsoOfHomotopy_hom (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, u, u} R P.fst) (j : ℕ) :
    (P.directCohomologyIsoOfHomotopy H L j).hom =
      P.directCohomologyCoefficientMap (isoConstantOfHomotopy H L).hom j ≫
        (P.directCohomologyConstantIso _ j).hom :=
  (rfl)

/-- The inverse of {name}`TopPair.directCohomologyIsoOfHomotopy` is the comparison of ordinary
relative singular cohomology with relative cohomology with values in a constant system, followed by
the change of coefficients from the constant system back to {lean}`L`. -/
lemma directCohomologyIsoOfHomotopy_inv (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, u, u} R P.fst) (j : ℕ) :
    (P.directCohomologyIsoOfHomotopy H L j).inv =
      (P.directCohomologyConstantIso (L.obj (FundamentalGroupoid.mk x)) j).inv ≫
        P.directCohomologyCoefficientMap (isoConstantOfHomotopy H L).inv j := by
  apply Iso.inv_ext
  rw [directCohomologyIsoOfHomotopy_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← directCohomologyCoefficientMap_comp, Iso.hom_inv_id, directCohomologyCoefficientMap_id]

/-- *The identification of the relative cohomology of a pair with contractible ambient space is
natural in the local system.* For a null-homotopy {lean}`H` of the identity of the ambient space
onto {lean}`x`, the identifications $`H^j(X, A; L) \cong H^j(X, A; L(x))` of
{name}`TopPair.directCohomologyIsoOfHomotopy` carry the map induced by a morphism
$`\eta : L \longrightarrow L'` of local coefficient systems to the change of cochain values along
its component $`\eta x`. -/
@[reassoc]
theorem directCohomologyIsoOfHomotopy_hom_naturality (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    {L L' : LocalCoefficientSystem.{u, u, u} R P.fst} (η : L ⟶ L') (j : ℕ) :
    P.directCohomologyCoefficientMap η j ≫ (P.directCohomologyIsoOfHomotopy H L' j).hom =
      (P.directCohomologyIsoOfHomotopy H L j).hom ≫
        HomologicalComplex.homologyMap
          ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap R
            (η.app (FundamentalGroupoid.mk x))) j := by
  rw [directCohomologyIsoOfHomotopy_hom, directCohomologyIsoOfHomotopy_hom,
    ← directCohomologyCoefficientMap_comp_assoc, isoConstantOfHomotopy_hom_naturality,
    directCohomologyCoefficientMap_comp_assoc,
    directCohomologyConstantIso_hom_coefficient_naturality, Category.assoc]

/-- *The relative cohomology of a disk with values in a local system vanishes outside its
dimension*: $`H^j(D^n, S^{n-1}; L) = 0` for $`j \ne n` and every local coefficient system {lean}`L`
on $`D^n`. -/
theorem isZero_directCohomology_diskBoundaryPair_of_ne {n j : ℕ} (hj : j ≠ n)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    IsZero ((diskBoundaryPair.{u} n).directCohomology L j) :=
  (isZero_singularCohomology_diskBoundaryPair_of_ne _ _ hj).of_iso
    ((diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L j)

end TopPair

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- *The relative cohomology of the disk with values in a local system in its dimension* is the
fibre of the system over the centre: $`H^n(D^n, S^{n-1}; L) \cong L(0)`. It is the identification of
{lean}`L` with the constant system $`L(0)` by transport along the straight-line contraction onto the
centre, followed by {name}`TauCeti.singularCohomologyDiskBoundaryPairIso`. -/
def directCohomologyDiskBoundaryPairIso (n : ℕ)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    (diskBoundaryPair.{u} n).directCohomology L n ≅
      L.obj (FundamentalGroupoid.mk (diskCenter n)) :=
  (diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L n ≪≫
    singularCohomologyDiskBoundaryPairIso _ n

/-- {name}`TauCeti.directCohomologyDiskBoundaryPairIso` is the identification of the coefficients
with a constant system along the straight-line contraction {name}`TauCeti.diskContraction`, followed
by the computation of the relative cohomology of the disk with constant coefficients. -/
lemma directCohomologyDiskBoundaryPairIso_hom (n : ℕ)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    (directCohomologyDiskBoundaryPairIso n L).hom =
      ((diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L n).hom ≫
        (singularCohomologyDiskBoundaryPairIso
          (L.obj (FundamentalGroupoid.mk (diskCenter n))) n).hom :=
  (rfl)

/-- The inverse of {name}`TauCeti.directCohomologyDiskBoundaryPairIso` is the inverse computation of
the relative cohomology of the disk with constant coefficients, followed by the inverse
identification of the coefficients with a constant system along {name}`TauCeti.diskContraction`. -/
lemma directCohomologyDiskBoundaryPairIso_inv (n : ℕ)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    (directCohomologyDiskBoundaryPairIso n L).inv =
      (singularCohomologyDiskBoundaryPairIso
          (L.obj (FundamentalGroupoid.mk (diskCenter n))) n).inv ≫
        ((diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L n).inv :=
  (rfl)

/-- *The identification of the relative cohomology of a disk with values in a local system is
natural in the local system.* The identifications $`H^n(D^n, S^{n-1}; L) \cong L(0)` of
{name}`TauCeti.directCohomologyDiskBoundaryPairIso` carry the map induced by a morphism
$`\eta : L \longrightarrow L'` of local coefficient systems on the disk to the component of
{lean}`η` at the centre. -/
@[reassoc]
theorem directCohomologyDiskBoundaryPairIso_hom_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (η : L ⟶ L') :
    (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n ≫
        (directCohomologyDiskBoundaryPairIso n L').hom =
      (directCohomologyDiskBoundaryPairIso n L).hom ≫
        η.app (FundamentalGroupoid.mk (diskCenter n)) := by
  rw [directCohomologyDiskBoundaryPairIso_hom, directCohomologyDiskBoundaryPairIso_hom,
    TopPair.directCohomologyIsoOfHomotopy_hom_naturality_assoc,
    singularCohomologyDiskBoundaryPairIso_hom_naturality, Category.assoc]

/-- The inverse form of {name}`TauCeti.directCohomologyDiskBoundaryPairIso_hom_naturality`: a
coefficient over the centre is carried by the component of {lean}`η` at the centre to the
coefficient whose class is the image under {lean}`η` of its class. -/
@[reassoc]
theorem directCohomologyDiskBoundaryPairIso_inv_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (η : L ⟶ L') :
    η.app (FundamentalGroupoid.mk (diskCenter n)) ≫ (directCohomologyDiskBoundaryPairIso n L').inv =
      (directCohomologyDiskBoundaryPairIso n L).inv ≫
        (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n := by
  rw [Iso.comp_inv_eq, Category.assoc, directCohomologyDiskBoundaryPairIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- The elementwise form of {name}`TauCeti.directCohomologyDiskBoundaryPairIso_inv_naturality`: the
change of coefficients along {lean}`η` of the class that
{name}`TauCeti.directCohomologyDiskBoundaryPairIso` attaches to a coefficient {lean}`a` over the
centre is the class it attaches to the component of {lean}`η` at {lean}`a`. -/
theorem directCohomologyCoefficientMap_directCohomologyDiskBoundaryPairIso_inv_apply (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (η : L ⟶ L')
    (a : L.obj (FundamentalGroupoid.mk (diskCenter n))) :
    (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n
        ((directCohomologyDiskBoundaryPairIso n L).inv a) =
      (directCohomologyDiskBoundaryPairIso n L').inv (η.app _ a) := by
  have h := ConcreteCategory.congr_hom (directCohomologyDiskBoundaryPairIso_inv_naturality n η) a
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

/-- On a constant system, the identification $`H^n(D^n, S^{n-1}; M) \cong M` of
{name}`TauCeti.directCohomologyDiskBoundaryPairIso` is the comparison with ordinary relative
singular cohomology followed by {name}`TauCeti.singularCohomologyDiskBoundaryPairIso`. -/
theorem directCohomologyDiskBoundaryPairIso_constantFunctor_hom (n : ℕ) (M : ModuleCat.{u} R) :
    (directCohomologyDiskBoundaryPairIso n
        ((constantFunctor (diskBoundaryPair.{u} n).fst).obj M)).hom =
      ((diskBoundaryPair.{u} n).directCohomologyConstantIso M n).hom ≫
        (singularCohomologyDiskBoundaryPairIso M n).hom := by
  rw [directCohomologyDiskBoundaryPairIso_hom]
  refine congrArg (· ≫ _) ((TopPair.directCohomologyIsoOfHomotopy_hom _ _ _ _).trans ?_)
  -- The fibre of the constant system over the centre is `M` only up to unfolding, so the identity
  -- coefficient change is removed by `exact` rather than by rewriting.
  exact (congrArg (· ≫ _) ((congrArg
    (fun η ↦ (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n)
    (isoConstantOfHomotopy_constantFunctor_hom (diskContraction n) M)).trans
      (TopPair.directCohomologyCoefficientMap_id _ _ n))).trans (Category.id_comp _)

/-- The inverse form of {name}`TauCeti.directCohomologyDiskBoundaryPairIso_constantFunctor_hom`. -/
theorem directCohomologyDiskBoundaryPairIso_constantFunctor_inv (n : ℕ) (M : ModuleCat.{u} R) :
    (directCohomologyDiskBoundaryPairIso n
        ((constantFunctor (diskBoundaryPair.{u} n).fst).obj M)).inv =
      (singularCohomologyDiskBoundaryPairIso M n).inv ≫
        ((diskBoundaryPair.{u} n).directCohomologyConstantIso M n).inv := by
  rw [directCohomologyDiskBoundaryPairIso_inv]
  refine congrArg (_ ≫ ·) ((TopPair.directCohomologyIsoOfHomotopy_inv _ _ _ _).trans ?_)
  -- As for the forward map, the identity coefficient change is removed by `exact`.
  exact (congrArg (_ ≫ ·) ((congrArg
    (fun η ↦ (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n)
    (isoConstantOfHomotopy_constantFunctor_inv (diskContraction n) M)).trans
      (TopPair.directCohomologyCoefficientMap_id _ _ n))).trans (Category.comp_id _)

end TauCeti
