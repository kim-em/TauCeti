/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal cones under base change

Let $`i : X \longrightarrow Y` be an immersion, let $`f : Y' \longrightarrow Y` be any morphism, and
let $`i' : X' \longrightarrow Y'` be the base change of $`i` along $`f`, with projection
$`g : X' \longrightarrow X`. We first describe the comparison when $`i` is a closed immersion, with
ideal sheaf $`I`; the last paragraph below reduces the general case to this one. The ideal sheaf of
$`i'` is the inverse image {name (full := AlgebraicGeometry.Scheme.IdealSheafData.comap)}`comap` of
$`I` along $`f`
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback)}`IdealSheafData.ker_eq_comap_of_isPullback`),
so the comparison
$`f^* \left(\bigoplus_n I^n\right) \longrightarrow \bigoplus_n \operatorname{comap}(I, f)^n` of Rees
algebras
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.reesAlgebraPullbackHom)}`IdealSheafData.reesAlgebraPullbackHom`),
pulled back along $`i'`, is a morphism

$`g^* \left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \bigoplus_n I'^n/I'^{n+1}`

from the pullback of the normal cone algebra of $`i` to the normal cone algebra of $`i'`, using
$`g^* i^* \cong (g \gg i)^* = (i' \gg f)^* \cong i'^* f^*`. It is an epimorphism in every degree,
since the Rees comparison is. Taking relative spectra and using that relative spectra commute with
base change
({name (full := TauCeti.AlgebraicGeometry.isPullback_relativeSpecPullbackFst)}`isPullback_relativeSpecPullbackFst`)
gives the closed immersion of normal cones

$`C_{X'} Y' \longrightarrow X' \times_X C_X Y`

over $`X'` (Fulton, _Intersection Theory_, §6.1). For a regular immersion, $`C_X Y` is the normal
bundle and this is the embedding of the normal cone into the pulled-back normal bundle used by
refined Gysin maps.

For flat $`f`, pullback of modules along $`f` preserves the inclusions
$`I^n \longrightarrow \mathcal{O}_Y`, so the Rees comparison is an isomorphism
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.isIso_reesAlgebraPullbackHom)}`IdealSheafData.isIso_reesAlgebraPullbackHom`),
and so are the comparison of normal cone algebras and $`C_{X'} Y' \longrightarrow X' \times_X C_X Y`
({forward (full := AlgebraicGeometry.Scheme.Hom.isIso_normalConeToPullback)}`isIso_normalConeToPullback`):
normal cones commute with flat base change.

Normal cones in Tau Ceti are defined for immersions through the closed immersion
{name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`liftCoborder` of $`i` into the open $`U`
= {name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of $`i`, the largest
open in which $`X` is closed, and the comparison holds for every immersion $`i`, with $`I` the ideal
sheaf of {name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`liftCoborder` of $`i` in $`U`.
The base change $`i'` is closed in the open $`f^{-1}(U)`
({name (full := AlgebraicGeometry.Scheme.Hom.liftPreimageCoborder)}`liftPreimageCoborder`, the base
change of {name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`liftCoborder` of $`i` along
{forward_lean}`f ∣_ U`, in
{module}`TauCeti.AlgebraicGeometry.Morphisms.Immersion`), which may be smaller than
{name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of $`i'`
({name (full := AlgebraicGeometry.Scheme.Hom.preimage_coborderRange_le)}`preimage_coborderRange_le`).
The comparison along {forward_lean}`f ∣_ U` lands in the algebra of $`X'` computed in $`f^{-1}(U)`,
which is that computed in {name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange`
of $`i'`: comparison along the open immersion $`f^{-1}(U)` into the
{name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of $`i'` is an
isomorphism, as open immersions are flat
({name (full := AlgebraicGeometry.Scheme.Hom.isPullback_liftPreimageCoborder_homOfLE)}`isPullback_liftPreimageCoborder_homOfLE`).
For a closed immersion, $`U` is all of $`Y`
({name (full := AlgebraicGeometry.Scheme.Hom.coborderRange_eq_top)}`coborderRange_eq_top`).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.reesAlgebraPullbackHomOfIsPullback` applied to $`h`: for a
  pullback square $`h` of a closed immersion $`j : X \longrightarrow U` along
  $`fU : U' \longrightarrow U`, with base change $`j' : X' \longrightarrow U'` and projection
  $`g : X' \longrightarrow X`, the morphism of graded quasi-coherent algebras
  $`g^* j^* \left(\bigoplus_n (\ker j)^n\right) \longrightarrow j'^* \left(\bigoplus_n (\ker j')^n\right)`,
  an epimorphism in every degree
  ({forward (full := AlgebraicGeometry.Scheme.Hom.epi_reesAlgebraPullbackHomOfIsPullback_hom_hom_hom)}`epi_reesAlgebraPullbackHomOfIsPullback_hom_hom_hom`).
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeAlgebraPullbackHom` applied to $`h`: for a
  pullback square $`h` of an immersion $`i` along $`f`, the comparison
  $`g^* \left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \bigoplus_n I'^n/I'^{n+1}` of normal
  cone algebras, an epimorphism in every degree
  ({forward (full := AlgebraicGeometry.Scheme.Hom.epi_normalConeAlgebraPullbackHom_hom_hom_hom)}`epi_normalConeAlgebraPullbackHom_hom_hom_hom`)
  and an isomorphism when $`f` is flat
  ({forward (full := AlgebraicGeometry.Scheme.Hom.isIso_normalConeAlgebraPullbackHom)}`isIso_normalConeAlgebraPullbackHom`).
* {forward}`AlgebraicGeometry.Scheme.Hom.conormalPullbackHom` applied to $`i` and $`h`: the
  comparison of conormal sheaves in degree one. It is an epimorphism and is an isomorphism for flat
  base change.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeToPullback` applied to $`h`: the morphism of
  normal cones $`C_{X'} Y' \longrightarrow X' \times_X C_X Y`, over $`X'`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.normalConeToPullback_snd)}`normalConeToPullback_snd`),
  with
  {forward (full := AlgebraicGeometry.Scheme.Hom.isClosedImmersion_normalConeToPullback)}`isClosedImmersion_normalConeToPullback`:
  it is a closed immersion.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_normalConeToPullback`: for flat $`f` it is an
  isomorphism, so normal cones commute with flat base change.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeIsoOfIsOpenImmersion`: for an immersion
  $`j : X \longrightarrow V` and an open immersion $`o : V \longrightarrow Y`, the normal cones of
  $`j` and $`j \gg o` agree, over $`X`.

## References

* W. Fulton, _Intersection Theory_, 2nd ed., §6.1.
* [The Stacks Project, Lemma 29.32.4](https://stacks.math.columbia.edu/tag/0473).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

noncomputable section

section Rees

variable {X X' U U' : Scheme.{u}} {j : X ⟶ U} {j' : X' ⟶ U'} {g : X' ⟶ X} {fU : U' ⟶ U}
  [IsClosedImmersion j]

/-- For a pullback square {lean}`h` exhibiting $`j' : X' \longrightarrow U'` as the base change of a
closed immersion $`j : X \longrightarrow U` along {lean}`fU : U' ⟶ U`, with projection
$`g : X' \longrightarrow X`, the morphism of graded quasi-coherent algebras
$`g^* j^* \left(\bigoplus_n (\ker j)^n\right) \longrightarrow j'^* \left(\bigoplus_n (\ker j')^n\right)`:
the composite $`g^* j^* \cong (g \gg j)^* = (j' \gg fU)^* \cong j'^* fU^*` followed by the pullback
along {lean}`j'` of the Rees algebra comparison
$`fU^* \left(\bigoplus_n (\ker j)^n\right) \longrightarrow \bigoplus_n \operatorname{comap}(\ker j, fU)^n`,
and the identification {lean}`(ker j).comap fU = ker j'`
({name}`IdealSheafData.ker_eq_comap_of_isPullback`). -/
def reesAlgebraPullbackHomOfIsPullback (h : IsPullback j' g fU j) :
    (GradedQuasicoherentAlgebra.pullback g).obj
        ((GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra) ⟶
      (GradedQuasicoherentAlgebra.pullback j').obj j'.ker.reesAlgebra :=
  (GradedQuasicoherentAlgebra.pullbackComp g j).hom.app _ ≫ eqToHom (by rw [h.w]) ≫
    (GradedQuasicoherentAlgebra.pullbackComp j' fU).inv.app _ ≫
      (GradedQuasicoherentAlgebra.pullback j').map (j.ker.reesAlgebraPullbackHom fU) ≫
        eqToHom (by rw [IdealSheafData.ker_eq_comap_of_isPullback j h])

/-- The comparison {lean}`reesAlgebraPullbackHomOfIsPullback h` is the pullback along {lean}`j'` of
the Rees algebra comparison, between the identifications of the pullbacks and of the ideal sheaves.
-/
theorem reesAlgebraPullbackHomOfIsPullback_def (h : IsPullback j' g fU j) :
    reesAlgebraPullbackHomOfIsPullback h =
      (GradedQuasicoherentAlgebra.pullbackComp g j).hom.app _ ≫ eqToHom (by rw [h.w]) ≫
        (GradedQuasicoherentAlgebra.pullbackComp j' fU).inv.app _ ≫
          (GradedQuasicoherentAlgebra.pullback j').map (j.ker.reesAlgebraPullbackHom fU) ≫
            eqToHom (by rw [IdealSheafData.ker_eq_comap_of_isPullback j h]) :=
  (rfl)

/-- The comparison {lean}`reesAlgebraPullbackHomOfIsPullback h` is an epimorphism in every degree:
the Rees algebra comparison is, pullback of modules preserves epimorphisms, and the other factors
are isomorphisms. -/
instance epi_reesAlgebraPullbackHomOfIsPullback_hom_hom_hom (h : IsPullback j' g fU j) (n : ℕ) :
    Epi ((reesAlgebraPullbackHomOfIsPullback h).hom.hom.hom n) := by
  have hmap : Epi (((GradedQuasicoherentAlgebra.pullback j').map
      (j.ker.reesAlgebraPullbackHom fU)).hom.hom.hom n) := by
    rw [GradedQuasicoherentAlgebra.pullback_map_hom_hom_hom]
    have : Epi ((j.ker.reesAlgebraPullbackHom fU).hom.hom.hom n) :=
      IdealSheafData.epi_reesAlgebraPullbackHom_hom_hom_hom j.ker fU n
    exact epi_comp'
      (IsIso.epi_of_iso (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X j' _ n)).hom)
      (epi_comp' (@Functor.map_epi _ _ _ _ (Scheme.Modules.pullback j') _ _ _ _ this)
        (IsIso.epi_of_iso
          (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X j' _ n).symm).hom))
  rw [reesAlgebraPullbackHomOfIsPullback_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom,
    GradedObject.categoryOfGradedObjects_comp]
  infer_instance

/-- For a flat {lean}`fU`, the comparison {lean}`reesAlgebraPullbackHomOfIsPullback h` is an
isomorphism: the Rees algebra comparison is ({name}`IdealSheafData.isIso_reesAlgebraPullbackHom`),
and the other factors are isomorphisms. -/
instance isIso_reesAlgebraPullbackHomOfIsPullback (h : IsPullback j' g fU j) [Flat fU] :
    IsIso (reesAlgebraPullbackHomOfIsPullback h) := by
  rw [reesAlgebraPullbackHomOfIsPullback_def]
  infer_instance

end Rees

section Immersion

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsImmersion i]

variable [IsImmersion i']

/-- *Normal cone algebras under base change.* For a pullback square {lean}`h` exhibiting the
immersion $`i' : X' \longrightarrow Y'` as the base change of the immersion
$`i : X \longrightarrow Y` along $`f : Y' \longrightarrow Y`, with projection
$`g : X' \longrightarrow X`, the morphism
$`g^* \left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \bigoplus_n I'^n/I'^{n+1}` from the
pullback of the normal cone algebra of {lean}`i` to that of {lean}`i'`. With $`U` =
{name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of $`i`, it is the
comparison of Rees algebras ({name}`reesAlgebraPullbackHomOfIsPullback`) for the closed immersion
{lean}`i.liftCoborder` along $`f|_U : f^{-1}(U) \longrightarrow U`, followed by the inverse of the
comparison along the open immersion $`f^{-1}(U)` into the
{name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of $`i'`, an isomorphism
since open immersions are flat: the normal cone algebra of {lean}`i'` may be computed in the smaller
open $`f^{-1}(U)`. -/
def normalConeAlgebraPullbackHom (h : IsPullback i' g f i) :
    (GradedQuasicoherentAlgebra.pullback g).obj i.normalConeAlgebra ⟶ i'.normalConeAlgebra :=
  eqToHom (by rw [normalConeAlgebra_def]) ≫
    reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder h) ≫
      inv (reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder_homOfLE h)) ≫
        (GradedQuasicoherentAlgebra.pullbackId X').hom.app _ ≫
          eqToHom (by rw [Functor.id_obj, normalConeAlgebra_def])

/-- The comparison of normal cone algebras is the comparison of Rees algebras along
{forward_lean}`f ∣_ U`, followed by the inverse of the comparison along the open immersion
$`f^{-1}(U)` into the {name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of
$`i'`. -/
theorem normalConeAlgebraPullbackHom_def (h : IsPullback i' g f i) :
    normalConeAlgebraPullbackHom h =
      eqToHom (by rw [normalConeAlgebra_def]) ≫
        reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder h) ≫
          inv (reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder_homOfLE h)) ≫
            (GradedQuasicoherentAlgebra.pullbackId X').hom.app _ ≫
              eqToHom (by rw [Functor.id_obj, normalConeAlgebra_def]) :=
  (rfl)

/-- The comparison of normal cone algebras is an epimorphism in every degree. -/
instance epi_normalConeAlgebraPullbackHom_hom_hom_hom (h : IsPullback i' g f i) (n : ℕ) :
    Epi ((normalConeAlgebraPullbackHom h).hom.hom.hom n) := by
  rw [normalConeAlgebraPullbackHom_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom,
    GradedObject.categoryOfGradedObjects_comp]
  infer_instance

variable (i g) in
private def conormalPullbackSourceIso :
    (Scheme.Modules.pullback g).obj i.conormal.obj ≅
      ((GradedQuasicoherentAlgebra.pullback g ⋙ GradedQuasicoherentAlgebra.degree 1).obj
        i.normalConeAlgebra).obj :=
  eqToIso (QuasicoherentSheaf.pullback_obj_obj g i.conormal).symm ≪≫
    (SheafOfModules.isQuasicoherent X'.ringCatSheaf).ι.mapIso
      ((QuasicoherentSheaf.pullback g).mapIso (eqToIso i.conormal_eq_degreeOne) ≪≫
        ((GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).app i.normalConeAlgebra).symm)

variable (i) in
/-- The canonical comparison of conormal sheaves for a cartesian square of immersions.
This is the degree-one component of the normal cone algebra comparison. -/
def conormalPullbackHom (h : IsPullback i' g f i) :
    (Scheme.Modules.pullback g).obj i.conormal.obj ⟶ i'.conormal.obj :=
  (conormalPullbackSourceIso i g).hom ≫
    ((GradedQuasicoherentAlgebra.degree 1).map (normalConeAlgebraPullbackHom h)).hom ≫
    eqToHom (congrArg (fun M : QuasicoherentSheaf X' ↦ M.obj) i'.conormal_eq_degreeOne.symm)

variable (i) in
/-- The comparison of conormal sheaves is the degree-one component of the comparison of normal cone
algebras {lean}`normalConeAlgebraPullbackHom h`, between the identifications of the conormal sheaves
with the degree-one parts of the normal cone algebras ({name}`conormal_eq_degreeOne`) and the
identification $`g^* (A_1) \cong (g^* A)_1` ({name}`GradedQuasicoherentAlgebra.pullbackDegreeIso`).
-/
theorem conormalPullbackHom_def (h : IsPullback i' g f i) :
    i.conormalPullbackHom h =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g i.conormal).symm ≫
        ((QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne)).hom ≫
          ((GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app i.normalConeAlgebra).hom ≫
            ((GradedQuasicoherentAlgebra.degree 1).map (normalConeAlgebraPullbackHom h)).hom ≫
              eqToHom (congrArg (fun M : QuasicoherentSheaf X' ↦ M.obj)
                i'.conormal_eq_degreeOne.symm) :=
  (rfl)

variable (i) in
/-- The comparison of conormal sheaves is an epimorphism for every base change. -/
instance epi_conormalPullbackHom (h : IsPullback i' g f i) : Epi (i.conormalPullbackHom h) := by
  -- Instance search fails on the `eqToHom` and `eqToIso` factors of the unfolded composites, so
  -- the isomorphisms are named.
  have hdegree : Epi (((GradedQuasicoherentAlgebra.degree 1).map
      (normalConeAlgebraPullbackHom h)).hom) := by
    rw [GradedQuasicoherentAlgebra.degree_map_hom]
    let e₁ := eqToIso (GradedQuasicoherentAlgebra.degree_obj_obj
      ((GradedQuasicoherentAlgebra.pullback g).obj i.normalConeAlgebra) 1)
    let e₂ := eqToIso (GradedQuasicoherentAlgebra.degree_obj_obj i'.normalConeAlgebra 1).symm
    exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ e₁.hom e₁.isIso_hom)
      (epi_comp' (epi_normalConeAlgebraPullbackHom_hom_hom_hom h 1)
        (@IsIso.epi_of_iso _ _ _ _ e₂.hom e₂.isIso_hom))
  unfold conormalPullbackHom
  let e₁ := conormalPullbackSourceIso i g
  let e₂ := eqToIso (congrArg (fun M : QuasicoherentSheaf X' ↦ M.obj) i'.conormal_eq_degreeOne.symm)
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ e₁.hom e₁.isIso_hom)
    (epi_comp' hdegree (@IsIso.epi_of_iso _ _ _ _ e₂.hom e₂.isIso_hom))

/-- The comparison of normal cone algebras on the underlying quasi-coherent algebras
$`g^* \left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \bigoplus_n I'^n/I'^{n+1}`, where the
pullback of the direct sum is identified with the direct sum of the pullbacks. -/
def normalConeQuasicoherentAlgebraPullbackHom (h : IsPullback i' g f i) :
    (QuasicoherentAlgebra.pullback g).obj
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i.normalConeAlgebra) ⟶
      GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i'.normalConeAlgebra :=
  (GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso g).hom.app i.normalConeAlgebra ≫
    GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (normalConeAlgebraPullbackHom h)

/-- The comparison on the underlying quasi-coherent algebras is the direct sum of the graded
comparison, preceded by $`g^* \left(\bigoplus_n A_n\right) \cong \bigoplus_n g^* A_n`. -/
theorem normalConeQuasicoherentAlgebraPullbackHom_def (h : IsPullback i' g f i) :
    normalConeQuasicoherentAlgebraPullbackHom h =
      (GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso g).hom.app
          i.normalConeAlgebra ≫
        GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (normalConeAlgebraPullbackHom h) :=
  (rfl)

/-- The comparison of normal cone algebras is a surjection of quasi-coherent algebras. -/
instance epi_normalConeQuasicoherentAlgebraPullbackHom (h : IsPullback i' g f i) :
    Epi (normalConeQuasicoherentAlgebraPullbackHom h).hom.hom.hom := by
  have : Epi (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
      (normalConeAlgebraPullbackHom h)).hom.hom.hom :=
    GradedQuasicoherentAlgebra.epi_toQuasicoherentAlgebra_map _ fun n _ ↦ inferInstance
  rw [normalConeQuasicoherentAlgebraPullbackHom_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom]
  infer_instance

/-- *Normal cones under base change.* For a pullback square {lean}`h` exhibiting the immersion
$`i' : X' \longrightarrow Y'` as the base change of the immersion $`i : X \longrightarrow Y` along
$`f : Y' \longrightarrow Y`, with projection $`g : X' \longrightarrow X`, the morphism
$`C_{X'} Y' \longrightarrow X' \times_X C_X Y` of normal cones: the relative spectrum of the
comparison $`g^* \left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \bigoplus_n I'^n/I'^{n+1}`,
followed by the identification of the relative spectrum of the pullback with the fibre product. It
is a closed immersion ({forward}`isClosedImmersion_normalConeToPullback`) over {lean}`X'`
({forward}`normalConeToPullback_snd`). -/
def normalConeToPullback (h : IsPullback i' g f i) :
    i'.normalCone ⟶ pullback i.normalConeToBase g :=
  CommMon.relativeSpecMap (normalConeQuasicoherentAlgebraPullbackHom h).hom ≫
    (isPullback_relativeSpecPullbackFst _ g).isoPullback.hom

/-- The morphism of normal cones is the relative spectrum of the comparison of algebras, followed
by the identification of the relative spectrum of the pullback with the fibre product. -/
theorem normalConeToPullback_def (h : IsPullback i' g f i) :
    normalConeToPullback h =
      CommMon.relativeSpecMap (normalConeQuasicoherentAlgebraPullbackHom h).hom ≫
        (isPullback_relativeSpecPullbackFst _ g).isoPullback.hom :=
  (rfl)

/-- The morphism of normal cones, followed by the projection to $`C_X Y`, is the relative spectrum
of the comparison of algebras followed by the projection
$`\operatorname{Spec}_{X'} \left(g^* \left(\bigoplus_n I^n/I^{n+1}\right)\right) \longrightarrow C_X Y`.
-/
@[reassoc]
theorem normalConeToPullback_fst (h : IsPullback i' g f i) :
    normalConeToPullback h ≫ pullback.fst _ _ =
      CommMon.relativeSpecMap (normalConeQuasicoherentAlgebraPullbackHom h).hom ≫
        relativeSpecPullbackFst _ g := by
  exact (Category.assoc _ _ _).trans (congrArg _ (IsPullback.isoPullback_hom_fst _))

/-- The morphism of normal cones lies over {lean}`X'`: followed by the projection to {lean}`X'` it
is the projection $`C_{X'} Y' \longrightarrow X'`. -/
@[reassoc (attr := simp)]
theorem normalConeToPullback_snd (h : IsPullback i' g f i) :
    normalConeToPullback h ≫ pullback.snd _ _ = i'.normalConeToBase := by
  exact (Category.assoc _ _ _).trans ((congrArg _ (IsPullback.isoPullback_hom_snd _)).trans
    (CommMon.relativeSpecMap_relativeSpecToBase _))

/-- *The normal cone of a base change embeds in the base change of the normal cone.* For a pullback
square of immersions, $`C_{X'} Y' \longrightarrow X' \times_X C_X Y` is a closed immersion, since
$`g^* \left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \bigoplus_n I'^n/I'^{n+1}` is surjective.
-/
instance isClosedImmersion_normalConeToPullback (h : IsPullback i' g f i) :
    IsClosedImmersion (normalConeToPullback h) := by
  rw [normalConeToPullback_def]
  have := CommMon.isClosedImmersion_relativeSpecMap_of_epi
    (normalConeQuasicoherentAlgebraPullbackHom h).hom
  -- Instance search fails on the iso factor of the unfolded composite, so both factors are named.
  have hI : IsClosedImmersion (isPullback_relativeSpecPullbackFst
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i.normalConeAlgebra)
        g).isoPullback.hom :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ _ this hI

section Flat

variable [Flat f]

/-- Along a flat morphism the comparison of normal cone algebras is an isomorphism. -/
instance isIso_normalConeAlgebraPullbackHom (h : IsPullback i' g f i) :
    IsIso (normalConeAlgebraPullbackHom h) := by
  rw [normalConeAlgebraPullbackHom_def]
  infer_instance

/-- Along a flat morphism the comparison of the underlying quasi-coherent algebras of the normal
cone algebras is an isomorphism. -/
instance isIso_normalConeQuasicoherentAlgebraPullbackHom (h : IsPullback i' g f i) :
    IsIso (normalConeQuasicoherentAlgebraPullbackHom h) := by
  rw [normalConeQuasicoherentAlgebraPullbackHom_def]
  infer_instance

variable (i) in
/-- The comparison of conormal sheaves is an isomorphism along a flat morphism. -/
instance isIso_conormalPullbackHom (h : IsPullback i' g f i) :
    IsIso (i.conormalPullbackHom h) := by
  have hdegree : IsIso (((GradedQuasicoherentAlgebra.degree 1).map
      (normalConeAlgebraPullbackHom h)).hom) := by
    rw [← ObjectProperty.ι_map]
    infer_instance
  -- Instance search fails on the `eqToIso` factors of the unfolded composite, so they are named.
  unfold conormalPullbackHom
  let e := eqToIso (congrArg (fun M : QuasicoherentSheaf X' ↦ M.obj) i'.conormal_eq_degreeOne.symm)
  exact IsIso.comp_isIso' (conormalPullbackSourceIso i g).isIso_hom
    (IsIso.comp_isIso' hdegree e.isIso_hom)

/-- *Normal cones commute with flat base change.* For a pullback square of immersions along a flat
morphism $`f : Y' \longrightarrow Y`, the closed immersion
$`C_{X'} Y' \longrightarrow X' \times_X C_X Y` is an isomorphism. -/
instance isIso_normalConeToPullback (h : IsPullback i' g f i) :
    IsIso (normalConeToPullback h) := by
  rw [normalConeToPullback_def]
  -- Instance search fails on the unfolded composite, so both factors are named.
  exact IsIso.comp_isIso' (CommMon.isIso_relativeSpecMap _) (Iso.isIso_hom _)

end Flat

section OpenImmersion

variable {X V Y : Scheme.{u}} (j : X ⟶ V) (o : V ⟶ Y) [IsOpenImmersion o] [IsImmersion j]

/-- *The normal cone does not change under shrinking the ambient scheme to an open.* For an
immersion $`j : X \longrightarrow V` and an open immersion $`o : V \longrightarrow Y`, the normal
cone of {lean}`j` is that of $`j \gg o`: {lean}`j` is the base change of $`j \gg o` along the flat
monomorphism {lean}`o`, with the identity of {lean}`X` as projection
({name}`IsPullback.of_id_snd_comp_mono`), so $`C_X V \longrightarrow X \times_X C_X Y` is an
isomorphism ({name}`isIso_normalConeToPullback`), followed by the projection
$`X \times_X C_X Y \longrightarrow C_X Y`. -/
def normalConeIsoOfIsOpenImmersion : j.normalCone ≅ (j ≫ o).normalCone :=
  asIso (normalConeToPullback (.of_id_snd_comp_mono j o)) ≪≫
    asIso (pullback.fst (j ≫ o).normalConeToBase (𝟙 X))

/-- The isomorphism {name}`normalConeIsoOfIsOpenImmersion` is {name}`normalConeToPullback` followed
by the first projection. -/
theorem normalConeIsoOfIsOpenImmersion_hom :
    (normalConeIsoOfIsOpenImmersion j o).hom =
      normalConeToPullback (.of_id_snd_comp_mono j o) ≫ pullback.fst _ _ :=
  (rfl)

/-- The isomorphism {name}`normalConeIsoOfIsOpenImmersion` lies over {lean}`X`. -/
@[reassoc (attr := simp)]
theorem normalConeIsoOfIsOpenImmersion_hom_normalConeToBase :
    (normalConeIsoOfIsOpenImmersion j o).hom ≫ (j ≫ o).normalConeToBase = j.normalConeToBase := by
  rw [normalConeIsoOfIsOpenImmersion_hom, Category.assoc, pullback.condition, Category.comp_id,
    normalConeToPullback_snd]

end OpenImmersion

end Immersion

end

end AlgebraicGeometry.Scheme.Hom
