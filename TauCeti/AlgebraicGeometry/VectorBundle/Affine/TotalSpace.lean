/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Tilde
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The total space of a vector bundle on an affine scheme

Let $`M` be a finitely generated projective $`R`-module and $`\widetilde{M}` the associated finite
locally free sheaf on $`\operatorname{Spec} R`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquiv)}`FiniteLocallyFreeSheaf.finiteProjectiveEquiv`).
Its geometric total space
$`\mathbb{V}(\widetilde{M}) = \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} (\widetilde{M})^\vee)`
is the spectrum $`\operatorname{Spec} (\operatorname{Sym}_R M^\vee)` of the symmetric algebra of the
linear dual $`M^\vee = \operatorname{Hom}_R(M, R)`, as schemes over $`\operatorname{Spec} R`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceFiniteProjectiveIso)}`totalSpaceFiniteProjectiveIso`).

The isomorphism identifies the dual sheaf $`(\widetilde{M})^\vee` with $`\widetilde{M^\vee}`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso)}`FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso`)
and then applies the affine computation
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{N}) \cong \operatorname{Spec} (\operatorname{Sym}_R N)`
of relative spectra of symmetric algebras
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraTildeIso`) to
$`N = M^\vee`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory Opposite

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {R : CommRingCat.{u}}

/-- *The total space of the vector bundle of a finite projective module.* For a finitely generated
projective {lean}`R`-module {lean}`M`, the geometric total space
$`\mathbb{V}(\widetilde{M}) = \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} (\widetilde{M})^\vee)`
of the associated finite locally free sheaf on {lean}`Spec R` is isomorphic over {lean}`Spec R` to
the spectrum $`\operatorname{Spec} (\operatorname{Sym}_R M^\vee)` of the symmetric algebra of the
linear dual of {lean}`M`. -/
def totalSpaceFiniteProjectiveIso (M : (finiteProjectiveModules R).FullSubcategory) :
    (totalSpaceScheme (Spec R)).obj ((finiteProjectiveEquiv R).functor.obj M) ≅
      specSymmetricAlgebraOver (ModuleCat.of R (Module.Dual R M.obj)) :=
  (relativeSpec (Spec R)).mapIso ((symmetricAlgebra (Spec R)).mapIso
    ((toQuasicoherent (Spec R)).mapIso (finiteProjectiveEquivDualIso R M))).op ≪≫
    relativeSpecSymmetricAlgebraTildeIso (ModuleCat.of R (Module.Dual R M.obj))

/-- The forward map of {name}`totalSpaceFiniteProjectiveIso` is the relative spectrum of the
symmetric algebra map induced by the dual comparison
$`(\widetilde{M})^\vee \cong \widetilde{M^\vee}`, followed by the affine comparison
{name}`relativeSpecSymmetricAlgebraTildeIso`. -/
lemma totalSpaceFiniteProjectiveIso_hom (M : (finiteProjectiveModules R).FullSubcategory) :
    (totalSpaceFiniteProjectiveIso M).hom =
      (relativeSpec (Spec R)).map ((symmetricAlgebra (Spec R)).map
        ((toQuasicoherent (Spec R)).map (finiteProjectiveEquivDualIso R M).hom)).op ≫
        (relativeSpecSymmetricAlgebraTildeIso (ModuleCat.of R (Module.Dual R M.obj))).hom := by
  rw [totalSpaceFiniteProjectiveIso]
  rfl

end TauCeti.AlgebraicGeometry

end
