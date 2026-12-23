/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibres of the total space of a vector bundle

Let $`E` be a finite locally free sheaf on a scheme $`X` and
$`\mathbb{V}(E) = \operatorname{Spec}_X (\operatorname{Sym} E^\vee)` its geometric total space.

Over an affine scheme $`f : \operatorname{Spec} R \longrightarrow X`, the base change
$`\operatorname{Spec} R \times_X \mathbb{V}(E)` is the spectrum
$`\operatorname{Spec} (\operatorname{Sym}_R V^\vee)` of the symmetric algebra of the linear dual of
the finitely generated projective $`R`-module $`V = \Gamma(\operatorname{Spec} R, f^* E)`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceBaseChangeSpecIso)}`totalSpaceBaseChangeSpecIso`).
This combines the base change
$`\mathbb{V}(f^* E) \cong \operatorname{Spec} R \times_X \mathbb{V}(E)` of the total space with the
affine computation
$`\mathbb{V}(\widetilde{M}) \cong \operatorname{Spec} (\operatorname{Sym}_R M^\vee)` for finite
projective $`M`, applied to $`f^* E \cong \widetilde{V}`.

If $`R` is local, then $`V` is free, of rank the rank of $`E` at the image $`x` of the closed point,
so $`\operatorname{Spec} R \times_X \mathbb{V}(E)` is the affine space $`\mathbb{A}^n_R` with
$`n = \operatorname{rank}_x E`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceBaseChangeAffineSpaceIso)}`totalSpaceBaseChangeAffineSpaceIso`).
In particular, for a point $`x` of $`X` with residue field $`\kappa(x)`, the fibre
$`\operatorname{Spec} \kappa(x) \times_X \mathbb{V}(E)` of the total space over $`x` is the affine
space $`\mathbb{A}^n_{\kappa(x)}` of dimension $`n = \operatorname{rank}_x E`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceFiberIso)}`totalSpaceFiberIso`). These
identifications depend on a choice of basis of $`V`; the canonical form of the fibre is
$`\operatorname{Spec} (\operatorname{Sym}_{\kappa(x)} V^\vee)` with
$`V = \Gamma(\operatorname{Spec} \kappa(x), \iota^* E)`, the case
$`f = \iota : \operatorname{Spec} \kappa(x) \longrightarrow X` of
{forward (full := TauCeti.AlgebraicGeometry.totalSpaceBaseChangeSpecIso)}`totalSpaceBaseChangeSpecIso`.
Here $`V` is the module fibre $`\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x` of $`E` at $`x`
({name}`AlgebraicGeometry.Scheme.Modules.residueFieldPullbackSectionsEquiv`), so the fibre of
$`\mathbb{V}(E)` over $`x` is
$`\operatorname{Spec} (\operatorname{Sym}_{\kappa(x)} (\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x)^\vee)`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceFiberSpecIso)}`totalSpaceFiberSpecIso`).

The input is that a finite locally free sheaf on the spectrum of a local ring is free
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing)}`FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.totalSpaceBaseChangeSpecIso`:
  $`\operatorname{Spec} R \times_X \mathbb{V}(E) \cong \operatorname{Spec} (\operatorname{Sym}_R V^\vee)`
  for $`V = \Gamma(\operatorname{Spec} R, f^* E)`;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceBaseChangeAffineSpaceIso`: over a local ring,
  $`\operatorname{Spec} R \times_X \mathbb{V}(E) \cong \mathbb{A}^n_R` with $`n` the rank of $`E` at
  the image of the closed point;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceFiberIso`: the fibre of $`\mathbb{V}(E)` over $`x`
  is $`\mathbb{A}^n_{\kappa(x)}` with $`n = \operatorname{rank}_x E`;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceFiberSpecIso`: the fibre of $`\mathbb{V}(E)` over
  $`x` is
  $`\operatorname{Spec} (\operatorname{Sym}_{\kappa(x)} (\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x)^\vee)`,
  without a choice of basis.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
* R. Hartshorne, _Algebraic Geometry_, Exercise II.5.18.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {R : CommRingCat.{u}}

variable {X : Scheme.{u}}

/-- *The total space over an affine scheme.* For a morphism {lean}`f : Spec R ⟶ X` and a finite
locally free sheaf {lean}`E` on {lean}`X`, the base change
$`\operatorname{Spec} R \times_X \mathbb{V}(E)` of the total space of {lean}`E` is isomorphic over
{lean}`Spec R` to the spectrum $`\operatorname{Spec} (\operatorname{Sym}_R V^\vee)` of the symmetric
algebra of the linear dual of the finitely generated projective {lean}`R`-module
$`V = \Gamma(\operatorname{Spec} R, f^* E)`. -/
def totalSpaceBaseChangeSpecIso (E : FiniteLocallyFreeSheaf X) (f : Spec R ⟶ X) :
    (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme X).obj E) ≅
      specSymmetricAlgebraOver (ModuleCat.of R
        (Module.Dual R (moduleSpecΓFunctor.obj ((pullback f).obj E).obj))) :=
  ((totalSpaceSchemeBaseChangeIso f).app E).symm ≪≫
    (totalSpaceScheme (Spec R)).mapIso
      ((finiteProjectiveEquiv R).counitIso.app ((pullback f).obj E)).symm ≪≫
    totalSpaceFiniteProjectiveIso ((finiteProjectiveEquiv R).inverse.obj ((pullback f).obj E))

/-- {name}`totalSpaceBaseChangeSpecIso` is the inverse of the base change of the total space,
followed by the total space of the inverse of the counit
$`\widetilde{\Gamma(\operatorname{Spec} R, f^* E)} \cong f^* E` and the affine computation
{name}`totalSpaceFiniteProjectiveIso`. -/
lemma totalSpaceBaseChangeSpecIso_hom (E : FiniteLocallyFreeSheaf X) (f : Spec R ⟶ X) :
    (totalSpaceBaseChangeSpecIso E f).hom =
      (totalSpaceSchemeBaseChangeIso f).inv.app E ≫
        (totalSpaceScheme (Spec R)).map
          ((finiteProjectiveEquiv R).counitIso.inv.app ((pullback f).obj E)) ≫
        (totalSpaceFiniteProjectiveIso
          ((finiteProjectiveEquiv R).inverse.obj ((pullback f).obj E))).hom :=
  (rfl)

/-- *The total space over a local scheme is affine space.* For a local ring {lean}`R`, a morphism
{lean}`f : Spec R ⟶ X` and a finite locally free sheaf {lean}`E` on {lean}`X` of rank {lean}`n` at
the image of the closed point, the base change $`\operatorname{Spec} R \times_X \mathbb{V}(E)` of
the total space of {lean}`E` is isomorphic over {lean}`Spec R` to the affine space
$`\mathbb{A}^n_R`. -/
def totalSpaceBaseChangeAffineSpaceIso [IsLocalRing R] (E : FiniteLocallyFreeSheaf X)
    (f : Spec R ⟶ X) {n : ℕ} (hn : E.rank (f (IsLocalRing.closedPoint R)) = n) :
    (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme X).obj E) ≅
      affineSpaceOver (Spec R) (ULift.{u} (Fin n)) :=
  ((totalSpaceSchemeBaseChangeIso f).app E).symm ≪≫
    (totalSpaceScheme (Spec R)).mapIso
      (isoFreeOfIsLocalRing ((pullback f).obj E) ((rank_pullback_apply f E _).trans hn)) ≪≫
    totalSpaceFreeIso (Spec R) (ULift.{u} (Fin n))

/-- {name}`totalSpaceBaseChangeAffineSpaceIso` is the inverse of the base change of the total space,
followed by the total space of a trivialization $`f^* E \cong \mathcal{O}^n` and
{name}`totalSpaceFreeIso`. -/
lemma totalSpaceBaseChangeAffineSpaceIso_hom [IsLocalRing R] (E : FiniteLocallyFreeSheaf X)
    (f : Spec R ⟶ X) {n : ℕ} (hn : E.rank (f (IsLocalRing.closedPoint R)) = n) :
    (totalSpaceBaseChangeAffineSpaceIso E f hn).hom =
      (totalSpaceSchemeBaseChangeIso f).inv.app E ≫
        (totalSpaceScheme (Spec R)).map (isoFreeOfIsLocalRing ((pullback f).obj E)
          ((rank_pullback_apply f E _).trans hn)).hom ≫
        (totalSpaceFreeIso (Spec R) (ULift.{u} (Fin n))).hom :=
  (rfl)

/-- *The fibre of the total space of a vector bundle is affine space.* For a finite locally free
sheaf {lean}`E` on {lean}`X` and a point {lean}`x` of {lean}`X` with residue field $`\kappa(x)`, the
fibre $`\operatorname{Spec} \kappa(x) \times_X \mathbb{V}(E)` of the total space of {lean}`E` over
{lean}`x` is isomorphic over $`\operatorname{Spec} \kappa(x)` to the affine space
$`\mathbb{A}^n_{\kappa(x)}` of dimension $`n = \operatorname{rank}_x E`. -/
def totalSpaceFiberIso (E : FiniteLocallyFreeSheaf X) (x : X) :
    (baseChangeAffineSchemeOver (X.fromSpecResidueField x)).obj ((totalSpaceScheme X).obj E) ≅
      affineSpaceOver (Spec (X.residueField x)) (ULift.{u} (Fin (E.rank x))) :=
  totalSpaceBaseChangeAffineSpaceIso E (X.fromSpecResidueField x)
    (congrArg E.rank (X.fromSpecResidueField_apply x _))

/-- {name}`totalSpaceFiberIso` is {name}`totalSpaceBaseChangeAffineSpaceIso` for the morphism
$`\operatorname{Spec} \kappa(x) \longrightarrow X`, whose closed point maps to {lean}`x`. -/
lemma totalSpaceFiberIso_def (E : FiniteLocallyFreeSheaf X) (x : X) :
    totalSpaceFiberIso E x = totalSpaceBaseChangeAffineSpaceIso E (X.fromSpecResidueField x)
      (congrArg E.rank (X.fromSpecResidueField_apply x _)) :=
  (rfl)

/-- *The fibre of the total space of a vector bundle, without a choice of basis.* For a finite
locally free sheaf {lean}`E` on {lean}`X` and a point {lean}`x` of {lean}`X`, the fibre
$`\operatorname{Spec} \kappa(x) \times_X \mathbb{V}(E)` of the total space of {lean}`E` over
{lean}`x` is isomorphic over $`\operatorname{Spec} \kappa(x)` to
$`\operatorname{Spec} (\operatorname{Sym}_{\kappa(x)} (\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x)^\vee)`,
the spectrum of the symmetric algebra of the dual of the module fibre
$`\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x`. The module fibre is identified with the global
sections of the pullback of {lean}`E` along $`\operatorname{Spec} \kappa(x) \longrightarrow X` by
{name}`Scheme.Modules.residueFieldPullbackSectionsEquiv`. -/
def totalSpaceFiberSpecIso (E : FiniteLocallyFreeSheaf X) (x : X) :
    (baseChangeAffineSchemeOver (X.fromSpecResidueField x)).obj ((totalSpaceScheme X).obj E) ≅
      specSymmetricAlgebraOver (ModuleCat.of (X.residueField x)
        (Module.Dual (X.residueField x)
          (X.residueField x ⊗[X.presheaf.stalk x] E.obj.presheaf.stalk x))) :=
  totalSpaceBaseChangeSpecIso E (X.fromSpecResidueField x) ≪≫
    specSymmetricAlgebraOverIso
      ((Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj).trans
        (moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj _ E).symm)).toLinearEquiv).dualMap

/-- {name}`totalSpaceFiberSpecIso` is {name}`totalSpaceBaseChangeSpecIso` for the morphism
$`\operatorname{Spec} \kappa(x) \longrightarrow X`, followed by the dual of the identification
$`\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x \cong \Gamma(\operatorname{Spec} \kappa(x), \iota^* E)`
of the module fibre with the global sections of the pullback. -/
lemma totalSpaceFiberSpecIso_hom (E : FiniteLocallyFreeSheaf X) (x : X) :
    (totalSpaceFiberSpecIso E x).hom =
      (totalSpaceBaseChangeSpecIso E (X.fromSpecResidueField x)).hom ≫
        (specSymmetricAlgebraOverIso
          ((Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj).trans
            (moduleSpecΓFunctor.mapIso
              (eqToIso (pullback_obj_obj _ E).symm)).toLinearEquiv).dualMap).hom :=
  (rfl)

end

end TauCeti.AlgebraicGeometry
