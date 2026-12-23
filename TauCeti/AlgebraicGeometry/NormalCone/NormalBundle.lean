/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal bundle as the total space of the dual of the conormal sheaf

Let $`i : X \longrightarrow Y` be an immersion with conormal sheaf $`I/I^2`. Its normal sheaf is the
relative spectrum $`N_X Y = \operatorname{Spec}_X (\operatorname{Sym} (I/I^2))`
({name}`AlgebraicGeometry.Scheme.Hom.normalSheafOver`). When $`I/I^2` is finite locally free, as it
is for a regular immersion, $`N_X Y` is the vector bundle whose sheaf of sections is the dual
conormal sheaf $`(I/I^2)^\vee`: it is the geometric total space
$`\mathbb{V}((I/I^2)^\vee) = \operatorname{Spec}_X (\operatorname{Sym} (I/I^2)^{\vee\vee})` of
$`(I/I^2)^\vee` ({name (full := TauCeti.AlgebraicGeometry.totalSpaceScheme)}`totalSpaceScheme`), by
finite locally free biduality $`I/I^2 \cong (I/I^2)^{\vee\vee}`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso)}`FiniteLocallyFreeSheaf.evalIso`).
This is Fulton's normal bundle.

Consequently, for a scheme $`q : T \longrightarrow X` over $`X`, morphisms
$`T \longrightarrow N_X Y` over $`X` are the global sections of the pullback $`q^* ((I/I^2)^\vee)`
of the dual conormal sheaf
({forward (full := AlgebraicGeometry.Scheme.Hom.normalSheafHomEquiv)}`normalSheafHomEquiv`),
naturally in $`T`
({forward (full := AlgebraicGeometry.Scheme.Hom.normalSheafHomEquiv_comp)}`normalSheafHomEquiv_comp`).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.normalSheafOverIsoTotalSpaceScheme`: if the conormal sheaf
  of $`i` is the finite locally free sheaf $`E`, the normal sheaf
  $`\operatorname{Spec}_X (\operatorname{Sym} (I/I^2))` is the total space of $`E^\vee`, as affine
  schemes over $`X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalSheafHomEquiv`: points of the normal sheaf over $`X`
  are sections of the pullback of the dual conormal sheaf $`E^\vee`, naturally in the scheme over
  $`X` ({forward}`AlgebraicGeometry.Scheme.Hom.normalSheafHomEquiv_comp`).

## References

* W. Fulton, _Intersection Theory_, 2nd ed., §4.1 and Appendix B.7.
* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

noncomputable section

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]

/-- *The normal bundle is the total space of the dual of the conormal sheaf.* If the conormal sheaf
$`I/I^2` of an immersion {lean}`i` is the finite locally free sheaf {lean}`E`, the normal sheaf
$`\operatorname{Spec}_X (\operatorname{Sym} (I/I^2))` is the total space
$`\mathbb{V}(E^\vee) = \operatorname{Spec}_X (\operatorname{Sym} E^{\vee\vee})` of the dual
$`E^\vee`, as affine schemes over {lean}`X`. It is the relative spectrum of the symmetric algebra of
the biduality isomorphism $`E^{\vee\vee} \cong E \cong I/I^2`. -/
def normalSheafOverIsoTotalSpaceScheme (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) :
    i.normalSheafOver ≅ (totalSpaceScheme X).obj (dual E) :=
  (relativeSpec X).mapIso
    ((symmetricAlgebra X).mapIso ((toQuasicoherent X).mapIso (evalIso E).symm ≪≫ e)).op

/-- The isomorphism of the normal sheaf with the total space of $`E^\vee` is the relative spectrum
of the symmetric algebra of $`E^{\vee\vee} \cong E \cong I/I^2`. -/
theorem normalSheafOverIsoTotalSpaceScheme_def (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) :
    i.normalSheafOverIsoTotalSpaceScheme E e = (relativeSpec X).mapIso
      ((symmetricAlgebra X).mapIso ((toQuasicoherent X).mapIso (evalIso E).symm ≪≫ e)).op :=
  (rfl)

/-- *Points of the normal sheaf are sections of the dual conormal sheaf.* If the conormal sheaf of
{lean}`i` is the finite locally free sheaf {lean}`E`, then for a scheme $`q : T \longrightarrow X`
over {lean}`X`, morphisms $`T \longrightarrow N_X Y` over {lean}`X` are global sections
$`\mathcal{O}_T \longrightarrow q^* E^\vee` of the pullback of the dual conormal sheaf $`E^\vee`. -/
def normalSheafHomEquiv (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj i.normalSheafOver) ≃
      (𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj (dual E).obj) :=
  ((Iso.refl T).homCongr
    ((MorphismProperty.Over.forget _ _ X).mapIso (i.normalSheafOverIsoTotalSpaceScheme E e))).trans
    (totalSpaceHomEquiv (dual E) T)

/-- The section of a {lean}`T`-point $`t : T \longrightarrow N_X Y` over {lean}`X` is the section of
its image in the total space of $`E^\vee`. -/
theorem normalSheafHomEquiv_apply (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj i.normalSheafOver) :
    i.normalSheafHomEquiv E e T t = totalSpaceHomEquiv (dual E) T
      (t ≫ (MorphismProperty.Over.forget _ _ X).map
        (i.normalSheafOverIsoTotalSpaceScheme E e).hom) := by
  simp [normalSheafHomEquiv]

/-- The {lean}`T`-point over {lean}`X` of a section {lean}`s` of $`q^* E^\vee` is the point of the
total space of $`E^\vee` given by {lean}`s`, followed by the inverse of the comparison isomorphism.
-/
theorem normalSheafHomEquiv_symm_apply (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) (T : Over X)
    (s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj (dual E).obj) :
    (i.normalSheafHomEquiv E e T).symm s = (totalSpaceHomEquiv (dual E) T).symm s ≫
      (MorphismProperty.Over.forget _ _ X).map (i.normalSheafOverIsoTotalSpaceScheme E e).inv := by
  simp [normalSheafHomEquiv]

/-- *Naturality of the section correspondence in the scheme over {lean}`X`.* For a morphism
$`g : T' \longrightarrow T` over {lean}`X`, the section of the {lean}`T'`-point $`g \gg t` of the
normal sheaf is the pullback along {lean}`g` of the section of {lean}`t`: the section
$`\mathcal{O}_{T'} \cong g^* \mathcal{O}_T \longrightarrow g^* q^* E^\vee \cong q'^* E^\vee`,
through the identification of the pulled-back structure sheaf and the composition isomorphism of
pullback. -/
theorem normalSheafHomEquiv_comp (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) {T' T : Over X} (g : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj i.normalSheafOver) :
    i.normalSheafHomEquiv E e T' (g ≫ t) =
      (Scheme.Modules.pullbackObjUnitIso g.left).inv ≫
        (Scheme.Modules.pullback g.left).map (i.normalSheafHomEquiv E e T t) ≫
          (Scheme.Modules.pullbackComp g.left T.hom).hom.app (dual E).obj ≫
            (Scheme.Modules.pullbackCongr (Over.w g)).hom.app (dual E).obj := by
  rw [normalSheafHomEquiv_apply, normalSheafHomEquiv_apply, Category.assoc,
    totalSpaceHomEquiv_comp]

/-- The point of the pulled-back section: precomposing the {lean}`T`-point of a section {lean}`s` of
$`q^* E^\vee` with $`g : T' \longrightarrow T` over {lean}`X` gives the {lean}`T'`-point of the
section
$`\mathcal{O}_{T'} \cong g^* \mathcal{O}_T \longrightarrow g^* q^* E^\vee \cong q'^* E^\vee`. -/
theorem comp_normalSheafHomEquiv_symm_apply (E : FiniteLocallyFreeSheaf X)
    (e : (toQuasicoherent X).obj E ≅ i.conormal) {T' T : Over X} (g : T' ⟶ T)
    (s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj (dual E).obj) :
    g ≫ (i.normalSheafHomEquiv E e T).symm s =
      (i.normalSheafHomEquiv E e T').symm ((Scheme.Modules.pullbackObjUnitIso g.left).inv ≫
        (Scheme.Modules.pullback g.left).map s ≫
          (Scheme.Modules.pullbackComp g.left T.hom).hom.app (dual E).obj ≫
            (Scheme.Modules.pullbackCongr (Over.w g)).hom.app (dual E).obj) := by
  rw [Equiv.eq_symm_apply, normalSheafHomEquiv_comp, Equiv.apply_symm_apply]

end

end AlgebraicGeometry.Scheme.Hom
