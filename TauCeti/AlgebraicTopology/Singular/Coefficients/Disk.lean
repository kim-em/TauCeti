/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.Sphere
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of disk and cube pairs is natural in the coefficients

The relative homology of the disk pair $`(D^n, S^{n-1})` in its dimension is identified with the
coefficient object $`R` ({name}`TauCeti.singularHomologyDiskBoundaryPairIso`): for $`n = 0` by the
augmentation of the point $`D^0`, and in positive dimension by the reduced connecting morphism onto
the boundary sphere followed by the standard generator of the sphere. This file shows that this
identification is natural in the coefficients: for a morphism $`\varphi : R \longrightarrow R'`, the
map $`H_n(D^n, S^{n-1}; R) \longrightarrow H_n(D^n, S^{n-1}; R')` it induces corresponds to
$`\varphi` itself
({forward}`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality`). The same holds
for the cube pair $`(I^n, \partial I^n)`, whose identification is transported from the disk
({forward}`TauCeti.singularHomologyCubeBoundaryPairIso_hom_coefficient_naturality`). So for module
coefficients the class corresponding to $`r : R` goes to the class corresponding to $`\varphi r`.

Each step of the identification is natural in the coefficients: the quotient map from absolute to
relative homology, the augmentation, the reduced connecting morphism
({name}`TopPair.reducedSingularHomologyδ_coefficient_naturality`) and the generator of the homology
of a sphere selected by an orthonormal basis
({name}`TauCeti.reducedSingularHomologySphereIso_hom_coefficient_naturality`).

## Main results

* {forward}`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality`: the standard
  generator of the homology of the sphere {forward_lean}`TopCat.sphere n` is natural in the
  coefficients.
* {forward}`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality`: the
  identification $`H_n(D^n, S^{n-1}; R) \cong R` is natural in the coefficients.
* {forward}`TauCeti.singularHomologyCubeBoundaryPairIso_hom_coefficient_naturality`: the
  identification $`H_n(I^n, \partial I^n; R) \cong R` is natural in the coefficients.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.1 (Example 2.23 and Corollary 2.24) and Section 2.2
  (homology with coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (φ : R ⟶ R')

/-- *The standard generator of the homology of {lean}`TopCat.sphere n` is natural in the
coefficients.* The identification $`\tilde{H}_n(S^n; R) \cong R` of
{name}`TauCeti.reducedSingularHomologyTopCatSphereIso` carries the coefficient map of
$`\varphi : R \longrightarrow R'` to {lean}`φ`. -/
@[reassoc]
theorem reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality (n : ℕ) :
    (reducedSingularHomologyCoefficientMap φ n).app (TopCat.sphere.{w} n) ≫
        (reducedSingularHomologyTopCatSphereIso R' n).hom =
      (reducedSingularHomologyTopCatSphereIso R n).hom ≫ φ := by
  have h := (reducedSingularHomologyCoefficientMap φ n).naturality
    (TopCat.ofHom (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.toFun)
  rw [reducedSingularHomologyTopCatSphereIso_hom, reducedSingularHomologyTopCatSphereIso_hom]
  -- The boundary of the disk is `TopCat.sphere n` only up to unfolding, so the naturality square
  -- of the homeomorphism and that of the generator are composed as terms.
  exact ((reassoc_of% h) _).symm.trans ((congrArg (_ ≫ ·)
    (reducedSingularHomologySphereIso_hom_coefficient_naturality φ _)).trans
      (Category.assoc _ _ _).symm)

/-- *The identification of the relative homology of a disk is natural in the coefficients.* The
identification $`H_n(D^n, S^{n-1}; R) \cong R` of
{name}`TauCeti.singularHomologyDiskBoundaryPairIso` carries the coefficient map of
$`\varphi : R \longrightarrow R'` to {lean}`φ`. -/
@[reassoc]
theorem singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality (n : ℕ) :
    (diskBoundaryPair.{w} n).singularHomologyCoefficientMap φ n ≫
        (singularHomologyDiskBoundaryPairIso R' n).hom =
      (singularHomologyDiskBoundaryPairIso R n).hom ≫ φ := by
  cases n with
  | zero =>
    -- The quotient map from the homology of the point `D⁰` is an isomorphism, natural in the
    -- coefficients, and so is the augmentation.
    have hπ : (diskBoundaryPair.{w} 0).singularHomologyπ R 0 ≫
          (diskBoundaryPair.{w} 0).singularHomologyCoefficientMap φ 0 =
        ((singularHomologyFunctor C 0).map φ).app (TopCat.disk.{w} 0) ≫
          (diskBoundaryPair.{w} 0).singularHomologyπ R' 0 :=
      (SSetPair.homologyπ_coefficient_naturality
        (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)) φ 0).symm
    -- In the inverse direction both sides send `r` to the class of the point with coefficient
    -- `φ r`. The absolute homology of `D⁰` is written both through the singular homology functor
    -- and through the simplicial set of the pair, which agree only up to unfolding, so the steps
    -- are composed as terms.
    have key : φ ≫ (singularHomologyDiskBoundaryPairIso R' 0).inv =
        (singularHomologyDiskBoundaryPairIso R 0).inv ≫
          (diskBoundaryPair.{w} 0).singularHomologyCoefficientMap φ 0 := by
      rw [singularHomologyDiskBoundaryPairIso_zero_inv,
        singularHomologyDiskBoundaryPairIso_zero_inv]
      exact (singularHomology₀Section_coefficient_naturality_assoc φ _ _).symm.trans
        ((congrArg (_ ≫ ·) hπ.symm).trans (Category.assoc _ _ _).symm)
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← key, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  | succ m =>
    rw [singularHomologyDiskBoundaryPairIso_succ_hom, singularHomologyDiskBoundaryPairIso_succ_hom]
    -- The boundary of the disk is `TopCat.sphere m` only up to unfolding.
    erw [← TopPair.reducedSingularHomologyδ_coefficient_naturality_assoc,
      reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality]
    exact (Category.assoc _ _ _).symm

/-- *The identification of the relative homology of a cube is natural in the coefficients.* The
identification $`H_n(I^n, \partial I^n; R) \cong R` of
{name}`TauCeti.singularHomologyCubeBoundaryPairIso` carries the coefficient map of
$`\varphi : R \longrightarrow R'` to {lean}`φ`. -/
@[reassoc]
theorem singularHomologyCubeBoundaryPairIso_hom_coefficient_naturality (n : ℕ) :
    (cubeBoundaryPair.{w} n).singularHomologyCoefficientMap φ n ≫
        (singularHomologyCubeBoundaryPairIso R' n).hom =
      (singularHomologyCubeBoundaryPairIso R n).hom ≫ φ := by
  rw [singularHomologyCubeBoundaryPairIso_hom, singularHomologyCubeBoundaryPairIso_hom,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc, Category.assoc,
    singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality]

end TauCeti
