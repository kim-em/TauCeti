/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.HopfIdeal
public import TauCeti.AlgebraicGeometry.Grassmannian.UniversalSubgroup
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal subgroup over the Hopf-ideal locus of a pulled-back Hopf algebra

Let $`H` be a Hopf algebra over a commutative ring $`R`, $`k` a natural number and
$`f : X \longrightarrow \operatorname{Spec} R` a morphism of schemes. Over the affine base
$`\operatorname{Spec} R`, the closed subscheme $`L` of Hopf ideals of the Grassmannian scheme
$`G(k, H)` ({name}`Module.Grassmannian.schemeHopfIdealLocus`) carries the universal subgroup
{name}`Module.Grassmannian.universalSubgroup` of $`R`, $`H` and $`k`, a closed subgroup scheme of
$`\operatorname{Spec} H \times_{\operatorname{Spec} R} L`, finite locally free of rank $`k` over
$`L`. Over $`X`, the relative Grassmannian $`G(k, f^* \widetilde{H})` of the pullback of
$`\widetilde{H}` has its closed subscheme of Hopf ideals $`L_X`
({name}`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocus`), glued from the
Hopf-ideal loci of the Hopf algebras $`\Gamma(X, U) \otimes_{R} H` over the affine opens $`U` of
$`X`.

This file proves that $`L_X` is the base change of $`L` along $`f`, and transports the universal
subgroup to it. The relative Grassmannian $`G(k, f^* \widetilde{H})` is the base change of
$`G(k, H)` along $`f`
({name}`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHom`). Over an affine open
$`U` of $`X` the comparison $`G(k, f^* \widetilde{H}) \longrightarrow G(k, H)` is the projection
from the Grassmannian of the base change $`\Gamma(X, U) \otimes_{R} H`, along which the Hopf-ideal
locus pulls back to the Hopf-ideal locus
({name}`Module.Grassmannian.comap_baseChangeHom_schemeHopfIdealLocus`). So the inverse image of $`L`
is $`L_X` on each part over an affine open, hence everywhere
({forward}`AlgebraicGeometry.Scheme.Hom.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus`),
and the square formed by $`L_X \longrightarrow L` and $`f` is cartesian
({forward}`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom`).

The *universal subgroup over $`L_X`*
({forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup`) is the base change along
$`L_X \longrightarrow L` of the universal subgroup over $`L`
({name}`TauCeti.ClosedSubgroupScheme.baseChange`). Its ambient group scheme, the base change of
$`\operatorname{Spec} H \times_{\operatorname{Spec} R} L` along $`L_X \longrightarrow L`, is
identified with the base change
$`(\operatorname{Spec} H \times_{\operatorname{Spec} R} X) \times_X L_X` of the group scheme
$`\operatorname{Spec} H \times_{\operatorname{Spec} R} X` to $`L_X`, since both are base changes of
$`\operatorname{Spec} H` along the same morphism $`L_X \longrightarrow \operatorname{Spec} R`. Being
finite, flat and locally of finite presentation, and the rank, are stable under base change, so the
universal subgroup over $`L_X` is finite locally free of rank $`k`.

The relative version of the universal subgroup for a finite locally free group scheme over a
general base, not pulled back from an affine one, is not treated here.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocusHom` of $`f`, $`H`
  and $`k`: the morphism $`L_X \longrightarrow L` of Hopf-ideal loci.
* {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocusGrp` of $`f`, $`H`
  and $`k`: the group scheme
  $`(\operatorname{Spec} H \times_{\operatorname{Spec} R} X) \times_X L_X` over $`L_X`, and
  {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocusGrpIso` of $`f`,
  $`H` and $`k`: its identification with the base change of
  $`\operatorname{Spec} H \times_{\operatorname{Spec} R} L` along $`L_X \longrightarrow L`.
* {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup` of $`f`, $`H` and $`k`: the
  universal subgroup over $`L_X`, with
  {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroupIso` of $`f`, $`H` and $`k`
  identifying it with the base change of the universal subgroup over $`L`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus`:
  the inverse image of $`L` in $`G(k, f^* \widetilde{H})` is $`L_X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom`:
  $`L_X` is the base change of $`L` along $`f`.
* {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup_eq_mapIso_baseChange`: the
  universal subgroup over $`L_X` is the base change of the universal subgroup over $`L`, transported
  to $`(\operatorname{Spec} H \times_{\operatorname{Spec} R} X) \times_X L_X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeUniversalSubgroup`: its underlying
  scheme is the fibre product of the universal subgroup over $`L` with $`L_X` over $`L`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isFinite_pullbackTildeUniversalSubgroup`,
  {forward}`AlgebraicGeometry.Scheme.Hom.flat_pullbackTildeUniversalSubgroup`,
  {forward}`AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_pullbackTildeUniversalSubgroup`
  and {forward}`AlgebraicGeometry.Scheme.Hom.finrank_pullbackTildeUniversalSubgroup`: it is finite
  locally free of constant rank $`k` over $`L_X`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7, for
  the Grassmannian and closed conditions on it.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

section HopfIdealLocus

variable (H : Type u) [Ring H] [HopfAlgebra R H] (k : ℕ)

/-- *The Hopf-ideal locus of a pulled-back Hopf algebra is the inverse image of the affine one.* For
a Hopf algebra {lean}`H` over {lean}`R` and {lean}`f : X ⟶ Spec R`, the inverse image of the closed
subscheme of Hopf ideals of $`G(k, H)` along the comparison
$`G(k, f^* \widetilde{H}) \longrightarrow G(k, H)` is the closed subscheme of Hopf ideals of the
relative Grassmannian $`G(k, f^* \widetilde{H})`. -/
@[simp]
theorem comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus :
    (schemeHopfIdealLocus R H k).comap (f.pullbackTildeGrassmannianHom (.of R H) k) =
      f.pullbackTildeGrassmannianHopfIdealLocus H k := by
  -- compare the inverse images on the parts over the affine opens of `X`
  have key (U : X.affineOpens) :
      (schemeHopfIdealLocus R H k).comap
          (Modules.grassmannianι _ k U ≫ f.pullbackTildeGrassmannianHom (.of R H) k) =
        (f.pullbackTildeGrassmannianHopfIdealLocus H k).comap (Modules.grassmannianι _ k U) := by
    let := f.sectionsAlgebra U.val
    rw [grassmannianι_pullbackTildeGrassmannianHom_eq_comp_baseChangeHom, comap_comp,
      comap_baseChangeHom_schemeHopfIdealLocus,
      pullbackTildeGrassmannianHopfIdealLocus_def,
      Modules.comap_grassmannianι_grassmannianHopfIdealLocus]
  exact ext_of_comap_openCover (Modules.grassmannianOpenCover _ k) fun U ↦
    (comap_comp _ _ _).symm.trans (key U)

/-- The morphism from the closed subscheme of Hopf ideals of $`G(k, f^* \widetilde{H})` to the
closed subscheme of Hopf ideals of $`G(k, H)`, induced by the comparison
$`G(k, f^* \widetilde{H}) \longrightarrow G(k, H)`. It exhibits the former as the base change of the
latter along {lean}`f`
({forward}`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom`). -/
noncomputable def pullbackTildeGrassmannianHopfIdealLocusHom :
    (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme ⟶
      (schemeHopfIdealLocus R H k).subscheme :=
  subschemeMap _ _ (f.pullbackTildeGrassmannianHom (.of R H) k)
    (le_map_iff_comap_le.2 (f.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus H k).le)

/-- The morphism of Hopf-ideal loci is the restriction of the comparison of Grassmannians. -/
@[reassoc (attr := simp)]
theorem pullbackTildeGrassmannianHopfIdealLocusHom_subschemeι :
    f.pullbackTildeGrassmannianHopfIdealLocusHom H k ≫ (schemeHopfIdealLocus R H k).subschemeι =
      (f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
        f.pullbackTildeGrassmannianHom (.of R H) k :=
  subschemeMap_subschemeι _ _ _ _

/-- *Base change of the Hopf-ideal locus to an arbitrary scheme.* For a Hopf algebra {lean}`H` over
{lean}`R` and {lean}`f : X ⟶ Spec R`, the closed subscheme of Hopf ideals of the relative
Grassmannian $`G(k, f^* \widetilde{H})`, as a scheme over {lean}`X`, is the base change along
{lean}`f` of the closed subscheme of Hopf ideals of $`G(k, H)`, as a scheme over {lean}`Spec R`. -/
theorem isPullback_pullbackTildeGrassmannianHopfIdealLocusHom :
    IsPullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)
      ((f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
        Modules.grassmannianToBase _ k)
      ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k) f :=
  isPullback_subschemeMap_of_eq
    (f.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus H k).symm
    (f.isPullback_pullbackTildeGrassmannianHom (.of R H) k).flip

end HopfIdealLocus

section UniversalSubgroup

open TauCeti Opposite

variable (H : Type u) [CommRing H] [HopfAlgebra R H] (k : ℕ)

/-- The base change of the group scheme $`\operatorname{Spec} H \times_{\operatorname{Spec} R} X`
over {lean}`X` to the closed subscheme $`L_X` of Hopf ideals of the relative Grassmannian
$`G(k, f^* \widetilde{H})`. It is the ambient group scheme of the universal subgroup
{forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup`. -/
@[expose] noncomputable def pullbackTildeGrassmannianHopfIdealLocusGrp :
    Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme) :=
  (Over.pullback ((f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
      Modules.grassmannianToBase _ k)).mapGrp.obj
    ((Over.pullback f).mapGrp.obj ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))))

/-- The base change along $`L_X \longrightarrow L` of the ambient group scheme
$`\operatorname{Spec} H \times_{\operatorname{Spec} R} L` of the affine universal subgroup is the
ambient group scheme $`(\operatorname{Spec} H \times_{\operatorname{Spec} R} X) \times_X L_X` of the
relative one: both are base changes of $`\operatorname{Spec} H` along the same morphism
$`L_X \longrightarrow \operatorname{Spec} R`. -/
noncomputable def pullbackTildeGrassmannianHopfIdealLocusGrpIso :
    (Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.obj
        (schemeHopfIdealLocusGrp R H k) ≅
      f.pullbackTildeGrassmannianHopfIdealLocusGrp H k :=
  (Over.mapGrpPullbackCompOfEq _
      (f.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom H k).w).app
      ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))) ≪≫
    ((Over.mapGrpPullbackCompOfEq _ rfl).app
      ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H)))).symm

/-- The identification of ambient group schemes is compatible with the projections to
$`\operatorname{Spec} H`. -/
@[reassoc (attr := simp)]
theorem pullbackTildeGrassmannianHopfIdealLocusGrpIso_hom_hom_hom_left_fst_fst :
    (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom.hom.hom.left ≫
        pullback.fst (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R H))) f)
          ((f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
            Modules.grassmannianToBase _ k) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R H))) f =
      pullback.fst (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R H)))
          ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k))
          (f.pullbackTildeGrassmannianHopfIdealLocusHom H k) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R H)))
          ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k) := by
  let G := (hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))
  have w := (f.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom H k).w
  -- Unfolding the definition, `h` is `Iso.trans_hom`, `Iso.symm_hom`, `Iso.app_hom`,
  -- `Iso.app_inv`, `Grp.comp'`, `Mon.comp_hom'` and `Over.comp_left`, each of which holds by
  -- `rfl`. They cannot be applied by `rw` or `simp`: the source of the first factor is the
  -- `Functor.comp` object `((Over.pullback _).mapGrp ⋙ (Over.pullback _).mapGrp).obj G`, which
  -- agrees with `(Over.pullback _).mapGrp.obj (schemeHopfIdealLocusGrp R H k)` only after
  -- unfolding `schemeHopfIdealLocusGrp`.
  have h : (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom.hom.hom.left =
      ((Over.mapGrpPullbackCompOfEq _ w).hom.app G).hom.hom.left ≫
        ((Over.mapGrpPullbackCompOfEq _ (rfl : _ ≫ f = _)).inv.app G).hom.hom.left :=
    (rfl)
  rw [h, Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app,
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  -- For the same reason the intermediate objects of this composite match those of the
  -- projection lemmas only up to unfolding, so we compose the lemmas rather than rewrite.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ G.X)).trans
      (Over.pullbackCompIsoOfEq_hom_app_left_fst w G.X))

/-- *The universal subgroup over the Hopf-ideal locus of a pulled-back Hopf algebra.* For a
commutative Hopf algebra {lean}`H` over {lean}`R` and {lean}`f : X ⟶ Spec R`, write $`L_X` for the
closed subscheme of Hopf ideals of the relative Grassmannian $`G(k, f^* \widetilde{H})` and $`L` for
that of $`G(k, H)`. This is the closed subgroup scheme of the base change
$`(\operatorname{Spec} H \times_{\operatorname{Spec} R} X) \times_X L_X` of the group scheme
$`\operatorname{Spec} H \times_{\operatorname{Spec} R} X` to $`L_X` obtained by base change along
$`L_X \longrightarrow L` from the universal subgroup
{lean}`Module.Grassmannian.universalSubgroup R H k`
({forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup_eq_mapIso_baseChange`). It is
finite locally free of rank {lean}`k` over $`L_X`. -/
noncomputable def pullbackTildeUniversalSubgroup :
    ClosedSubgroupScheme (f.pullbackTildeGrassmannianHopfIdealLocusGrp H k) :=
  ClosedSubgroupScheme.mk
    ((Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.map
        (universalSubgroup R H k).val.arrow ≫
      (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom)

/-- The universal subgroup over the Hopf-ideal locus of $`f^* \widetilde{H}` is the base change of
the universal subgroup over the Hopf-ideal locus of {lean}`H` along $`L_X \longrightarrow L`,
transported to the ambient group scheme
$`(\operatorname{Spec} H \times_{\operatorname{Spec} R} X) \times_X L_X`. -/
theorem pullbackTildeUniversalSubgroup_eq_mapIso_baseChange :
    f.pullbackTildeUniversalSubgroup H k =
      ClosedSubgroupScheme.mapIso (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k)
        ((universalSubgroup R H k).baseChange
          (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)) := by
  rw [ClosedSubgroupScheme.baseChange_def, ClosedSubgroupScheme.mapIso_mk,
    pullbackTildeUniversalSubgroup]

/-- The universal subgroup over the Hopf-ideal locus of $`f^* \widetilde{H}` is the base change
along $`L_X \longrightarrow L` of the universal subgroup over the Hopf-ideal locus of {lean}`H`, as
a group scheme over $`L_X`. -/
noncomputable def pullbackTildeUniversalSubgroupIso :
    ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)) ≅
      (Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.obj
        ((universalSubgroup R H k).val : Grp (Over (schemeHopfIdealLocus R H k).subscheme)) :=
  ClosedSubgroupScheme.mkIso _

/-- Under {name}`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroupIso`, the inclusion of
the universal subgroup over $`L_X` is the base change of the inclusion of the universal subgroup
over $`L`, followed by the identification of the ambient group schemes. -/
@[reassoc (attr := simp)]
theorem pullbackTildeUniversalSubgroupIso_inv_arrow :
    (f.pullbackTildeUniversalSubgroupIso H k).inv ≫
        (f.pullbackTildeUniversalSubgroup H k).val.arrow =
      (Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.map
          (universalSubgroup R H k).val.arrow ≫
        (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom :=
  ClosedSubgroupScheme.mkIso_inv_comp_arrow _

/-- *The universal subgroup over $`L_X` is the base change of the one over $`L`.* The underlying
scheme of the universal subgroup over the Hopf-ideal locus $`L_X` of $`f^* \widetilde{H}` is the
fibre product over the Hopf-ideal locus $`L` of {lean}`H` of the universal subgroup over $`L` and
$`L_X \longrightarrow L`. -/
theorem isPullback_pullbackTildeUniversalSubgroup :
    IsPullback
      ((f.pullbackTildeUniversalSubgroupIso H k).hom.hom.hom.left ≫ pullback.fst _ _)
      ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom
      ((universalSubgroup R H k).val : Grp (Over (schemeHopfIdealLocus R H k).subscheme)).X.hom
      (f.pullbackTildeGrassmannianHopfIdealLocusHom H k) := by
  let e := (Grp.forget _ ⋙ Over.forget _).mapIso (f.pullbackTildeUniversalSubgroupIso H k)
  refine (IsPullback.of_hasPullback _ _).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    exact (e.inv_hom_id_assoc _).symm
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
      ← (f.pullbackTildeUniversalSubgroupIso H k).hom.hom.hom.w]
    exact (e.inv_hom_id_assoc _).symm

/-- The universal subgroup over $`L_X` is finite locally free of rank {lean}`k`: it is the base
change of the universal subgroup over $`L`, which is. -/
private theorem finiteLocallyFree_pullbackTildeUniversalSubgroup :
    IsFinite ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom ∧
      AlgebraicGeometry.Flat ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom ∧
      LocallyOfFinitePresentation ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom ∧
      ∀ s, (((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom).finrank s =
          k := by
  refine (finiteLocallyFree_iff_of_iso ((Grp.forget _).mapIso
    (f.pullbackTildeUniversalSubgroupIso H k))).2 ⟨?_, ?_, ?_, fun s ↦ ?_⟩
  · exact inferInstanceAs (IsFinite (pullback.snd _ _))
  · exact inferInstanceAs (AlgebraicGeometry.Flat (pullback.snd _ _))
  · exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  · exact (Scheme.Hom.finrank_pullback_snd _ _ s).trans (finrank_universalSubgroup _)

/-- The universal subgroup over the Hopf-ideal locus of $`f^* \widetilde{H}` is finite over it. -/
instance isFinite_pullbackTildeUniversalSubgroup :
    IsFinite ((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).1

/-- The universal subgroup over the Hopf-ideal locus of $`f^* \widetilde{H}` is flat over it. -/
instance flat_pullbackTildeUniversalSubgroup :
    AlgebraicGeometry.Flat ((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).2.1

/-- The universal subgroup over the Hopf-ideal locus of $`f^* \widetilde{H}` is locally of finite
presentation over it. -/
instance locallyOfFinitePresentation_pullbackTildeUniversalSubgroup :
    LocallyOfFinitePresentation ((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).2.2.1

/-- The universal subgroup over the Hopf-ideal locus of $`f^* \widetilde{H}` has constant rank
{lean}`k`. -/
theorem finrank_pullbackTildeUniversalSubgroup
    (s : (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme) :
    (((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom).finrank s = k :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).2.2.2 s

end UniversalSubgroup

end AlgebraicGeometry.Scheme.Hom
