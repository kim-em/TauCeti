/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
public import TauCeti.AlgebraicGeometry.Cohomology.PuncturedPlane
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Column
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.Topology.Sheaves.Functors
import scripts.DocRoles

set_option doc.verso true

/-!
# The first higher direct image of the punctured plane

Let $`R` be a nonzero commutative ring and
$`f \colon \mathbb{A}^2_R \setminus \{0\} \to \operatorname{Spec} R` the structure morphism of the
punctured plane. It is quasi-compact and quasi-separated (its source is a quasi-compact open of
$`\mathbb{A}^2_R`, {name}`TauCeti.PuncturedAffineSpace.instCompactSpace`), so over the affine base
$`\operatorname{Spec} R` the global sections of $`R^1 f_* \mathcal{O}` are
$`H^1(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O})`
({name}`AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv`), which is nonzero
({name}`TauCeti.PuncturedAffineSpace.nontrivial_cohomology_one_puncturedPlane`). Hence
$`R^1 f_* \mathcal{O} \neq 0`, so a quasi-compact quasi-separated morphism to an affine base can
have a nonzero first higher direct image of the structure sheaf.

* {forward}`TauCeti.PuncturedAffineSpace.nontrivial_higherDirectImage_one_puncturedPlane`: the
  global sections of $`R^1 f_* \mathcal{O}` are nonzero.
* {forward}`TauCeti.PuncturedAffineSpace.not_isZero_higherDirectImage_one_puncturedPlane`:
  $`R^1 f_* \mathcal{O}` is not the zero module.

The same holds for the direct image $`f_*` of abelian sheaves on the small Zariski sites, and then
the Leray spectral sequence
$`E_2^{p,q} = H^p(\operatorname{Spec} R, R^q f_* \mathcal{O}) \Rightarrow H^{p+q}(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O})`
({name}`CategoryTheory.Functor.leraySpectralSequence`) has a nonzero term $`E_2^{0,1}`. Since
$`f_* \mathcal{O}` is quasi-coherent on the affine scheme $`\operatorname{Spec} R`,
$`H^1(\operatorname{Spec} R, f_* \mathcal{O}) = 0`, so the edge map
$`H^1(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O}) \to H^0(\operatorname{Spec} R, R^1 f_* \mathcal{O}) = E_2^{0,1}`
is injective ({name}`CategoryTheory.Sheaf.H.lerayColumnEdge_injective`), and its source is nonzero.
This holds over every nonzero ring, in particular for
$`\mathbb{A}^2_k \setminus \{0\} \to \operatorname{Spec} k` over a field $`k`. A nonzero term on
page two is not evidence of a nonzero differential.

* {forward}`TauCeti.PuncturedAffineSpace.nontrivial_H_zero_rightDerived_one_puncturedPlane`:
  $`H^0(\operatorname{Spec} R, R^1 f_* \mathcal{O})` is nonzero for abelian sheaves.
* {forward}`TauCeti.PuncturedAffineSpace.not_isZero_rightDerived_one_puncturedPlane`:
  $`R^1 f_* \mathcal{O}` is not the zero abelian sheaf.
* {forward}`TauCeti.PuncturedAffineSpace.not_isZero_leraySpectralSequence_page_two_X_zero_one`: the
  term $`E_2^{0,1}` of the Leray spectral sequence of $`f` and $`\mathcal{O}` is nonzero.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732), for the
  Leray spectral sequence and its edge maps.
* R. Hartshorne, _Algebraic Geometry_, Exercise III.4.3, for
  $`H^1(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O}) \neq 0`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.PuncturedAffineSpace

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- *The punctured plane has a nonzero first higher direct image.* Over a nonzero ring {lean}`R`,
the global sections of $`R^1 f_* \mathcal{O}` for the structure morphism
$`f \colon \mathbb{A}^2_R \setminus \{0\} \to \operatorname{Spec} R` are nonzero: they are
$`H^1(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O})`. -/
theorem nontrivial_higherDirectImage_one_puncturedPlane :
    Nontrivial Γ(((puncturedAffineSpace R (Fin 2)).hom.higherDirectImage 1).obj
      (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf), ⊤) := by
  have := nontrivial_cohomology_one_puncturedPlane (R := R)
  let f := (puncturedAffineSpace R (Fin 2)).hom
  let M := SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf
  have e := (f.higherDirectImageSectionsAddEquiv M 1 (isAffineOpen_top (Spec (.of R)))).symm.trans
    (eqToIso (congrArg (cohomologyOn M 1) (Scheme.Hom.preimage_top f)) ≪≫
      cohomologyOnTopIso M 1).addCommGroupIsoToAddEquiv
  exact e.toEquiv.nontrivial

/-- *$`R^1 f_* \mathcal{O} \neq 0` for the punctured plane.* Over a nonzero ring {lean}`R`, the
first higher direct image of the structure sheaf along
$`f \colon \mathbb{A}^2_R \setminus \{0\} \to \operatorname{Spec} R` is not the zero module. -/
theorem not_isZero_higherDirectImage_one_puncturedPlane :
    ¬ IsZero (((puncturedAffineSpace R (Fin 2)).hom.higherDirectImage 1).obj
      (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf)) := fun h ↦ by
  have := nontrivial_higherDirectImage_one_puncturedPlane R
  -- `Γ(M, ⊤)` is the value at `⊤` of the abelian presheaf `(Scheme.Modules.toPresheaf _).obj M`.
  exact not_subsingleton _ (AddCommGrpCat.subsingleton_of_isZero (G := Γ(_, ⊤))
    (((Scheme.Modules.toPresheaf _).map_isZero h).obj (.op ⊤)))

section Leray

open TopologicalSpace

/-- *$`H^0(\operatorname{Spec} R, R^1 f_* \mathcal{O}) \neq 0` for the punctured plane, for abelian
sheaves.* Over a nonzero ring {lean}`R`, let $`f_*` be the direct image of abelian sheaves along the
structure morphism $`f \colon \mathbb{A}^2_R \setminus \{0\} \to \operatorname{Spec} R` and
$`\mathcal{O}` the structure sheaf of $`\mathbb{A}^2_R \setminus \{0\}` as an abelian sheaf. Then
$`H^0(\operatorname{Spec} R, R^1 f_* \mathcal{O})` is nonzero: the edge map
$`H^1(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O}) \to H^0(\operatorname{Spec} R, R^1 f_* \mathcal{O})`
of the Leray spectral sequence is injective, since
$`H^1(\operatorname{Spec} R, f_* \mathcal{O}) = 0` for the quasi-coherent $`f_* \mathcal{O}` on the
affine $`\operatorname{Spec} R`, and its source is nonzero. -/
theorem nontrivial_H_zero_rightDerived_one_puncturedPlane :
    Nontrivial (Sheaf.H.{u} (((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (puncturedAffineSpace R (Fin 2)).hom.base).rightDerived 1).obj
        ((SheafOfModules.toSheaf (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf).obj
          (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf))) 0) := by
  let f := (puncturedAffineSpace R (Fin 2)).hom
  let 𝒪 := SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf
  have : ((Scheme.Modules.pushforward f).obj 𝒪).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward 𝒪 f
  have : Nontrivial ((Sheaf.functorH _ 1).obj ((SheafOfModules.toSheaf _).obj 𝒪)) :=
    nontrivial_cohomology_one_puncturedPlane (R := R)
  -- the underlying abelian sheaf of `f_* 𝒪` is, by definition, the direct image of the abelian
  -- sheaf of `𝒪` (`TauCeti.AlgebraicGeometry.pushforward_comp_toSheaf`, proved by `rfl`), so the
  -- vanishing of `H¹(Spec R, f_* 𝒪)` applies to the latter
  exact (Sheaf.H.lerayColumnEdge_injective
    ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)
    ((Opens.map f.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).symm
    ((SheafOfModules.toSheaf _).obj 𝒪) (fun q hq hq' ↦ absurd hq' (by lia))
    (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine ((Scheme.Modules.pushforward f).obj 𝒪)
      0)).nontrivial

/-- *$`R^1 f_* \mathcal{O} \neq 0` for the punctured plane, for abelian sheaves.* Over a nonzero
ring {lean}`R`, the first right derived functor of the direct image $`f_*` of abelian sheaves along
the structure morphism $`f \colon \mathbb{A}^2_R \setminus \{0\} \to \operatorname{Spec} R` does not
vanish on the structure sheaf of $`\mathbb{A}^2_R \setminus \{0\}`. -/
theorem not_isZero_rightDerived_one_puncturedPlane :
    ¬ IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (puncturedAffineSpace R (Fin 2)).hom.base).rightDerived 1).obj
        ((SheafOfModules.toSheaf (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf).obj
          (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf))) := fun h ↦ by
  have := nontrivial_H_zero_rightDerived_one_puncturedPlane R
  exact not_subsingleton _ (Sheaf.subsingleton_H_of_isZero h 0)

/-- *The Leray spectral sequence of the punctured plane has a nonzero term $`E_2^{0,1}`.* Over a
nonzero ring {lean}`R`, for the direct image $`f_*` of abelian sheaves along the structure morphism
$`f \colon \mathbb{A}^2_R \setminus \{0\} \to \operatorname{Spec} R` and the structure sheaf
$`\mathcal{O}` of $`\mathbb{A}^2_R \setminus \{0\}`, the term
$`E_2^{0,1} = H^0(\operatorname{Spec} R, R^1 f_* \mathcal{O})` of the Leray spectral sequence
$`E_2^{p,q} = H^p(\operatorname{Spec} R, R^q f_* \mathcal{O}) \Rightarrow H^{p+q}(\mathbb{A}^2_R \setminus \{0\}, \mathcal{O})`
is nonzero. -/
theorem not_isZero_leraySpectralSequence_page_two_X_zero_one :
    ¬ IsZero (((((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (puncturedAffineSpace R (Fin 2)).hom.base).leraySpectralSequence
        ((SheafOfModules.toSheaf (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf).obj
          (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf))).page 2).X
            (0, 1) : AddCommGrpCat.{u})) := fun h ↦
  -- `E₂^{0,1}` is `H⁰(Spec R, R¹ f_* 𝒪)`
  @not_subsingleton _ (nontrivial_H_zero_rightDerived_one_puncturedPlane R)
    (AddCommGrpCat.subsingleton_of_isZero
      (h.of_iso (Functor.leraySpectralSequenceSecondPageXIso
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (puncturedAffineSpace R (Fin 2)).hom.base)
        _ 0 1).symm))

end Leray

end TauCeti.PuncturedAffineSpace
