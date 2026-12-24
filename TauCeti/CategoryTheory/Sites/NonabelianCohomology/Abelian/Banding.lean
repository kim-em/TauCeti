/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.Descent.Banding
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical banding of the stack of torsors under an abelian sheaf

Let $`A` be a sheaf of abelian groups on a site $`(C, J)`, viewed as a sheaf of groups $`G` by
{name}`CategoryTheory.abelianSheafToGrpSheaf`. The stack of torsors
{name}`CategoryTheory.Sheaf.torsorPseudofunctor` of $`G` has over $`U` the torsors under the
restriction $`\operatorname{over}(G, U)` of $`G` to the slice site over $`U`. This file equips it
with its canonical $`A`-banding {forward}`CategoryTheory.Sheaf.torsorPseudofunctorAbelianBanding` of
$`A`: a section $`a` of $`A` over $`U` acts on a torsor $`P` over $`U` by translation by the
restrictions of $`a`.

Since $`A` is commutative, translation by a compatible family of sections of
$`\operatorname{over}(G, U)` is an equivariant automorphism of every torsor under
{name}`CategoryTheory.Sheaf.over` of $`G` to $`U`, and every automorphism is of this form
({name}`CategoryTheory.Sheaf.Torsor.translationEquiv`). A compatible family of sections of
$`\operatorname{over}(G, U)` is a section of $`G` over $`U`, because
{name}`CategoryTheory.Over.mk` of $`\mathrm{id}_U` is a terminal object of the slice
({name}`CategoryTheory.Sheaf.overSectionsMulEquiv`). No local trivialization of the torsor is used. Pullback of torsors along $`V \longrightarrow U` and conjugation by isomorphisms
of torsors commute with these translations, which are the two laws of a banding.

## Main declarations

* {forward}`CategoryTheory.Sheaf.torsorPseudofunctorAbelianBanding`: the $`A`-banding of the stack
  of torsors under $`A`, with
  {forward (full := CategoryTheory.Sheaf.torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app)}`torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app`
  computing its band automorphisms as translations.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Lemma 31.4
* [The Stacks project, Lemma 78.27.2 (06PD)](https://stacks.math.columbia.edu/tag/06PD)
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable (A : Sheaf J AddCommGrpCat.{w})

/-- The identification of $`A(U)` with the automorphisms of a torsor {lean}`P` under the restriction
of {lean}`A` to the slice site over {lean}`U`, by translation by the restrictions of a section. -/
private def bandMulEquiv (U : C) (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U)) :
    Multiplicative (A.obj.obj (op U)) ≃* Aut P :=
  ((abelianSheafToGrpSheafObjEquiv A (op U)).trans
    (overSectionsMulEquiv ((abelianSheafToGrpSheaf J).obj A) U).symm).trans
      (Torsor.translationEquiv P)

private lemma bandMulEquiv_apply (U : C) (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    bandMulEquiv A U P a =
      P.translation
        ((overSectionsMulEquiv _ U).symm (abelianSheafToGrpSheafObjEquiv A (op U) a)) := by
  rw [bandMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, Torsor.translationEquiv_apply]

private lemma mapAut_bandMulEquiv {U V : C} (f : V ⟶ U)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    (Torsor.overMapPullback f).mapAut P (bandMulEquiv A U P a) =
      bandMulEquiv A V ((Torsor.overMapPullback f).obj P) (.ofAdd (A.obj.map f.op a.toAdd)) := by
  rw [bandMulEquiv_apply, bandMulEquiv_apply]
  refine Aut.ext (Iso.ext ?_)
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, Torsor.translation_asIso_hom,
    Torsor.translation_asIso_hom]
  -- Pulling back a translation along `f` is the translation by the restricted family.
  exact (Torsor.overMapPullback_map_translationHom f P _).trans
    (congrArg (Torsor.translationHom _) (sectionsPrecomp_overSectionsMulEquiv_symm _ U f _))

private lemma autMulEquivOfIso_bandMulEquiv {U : C}
    {P Q : Torsor (((abelianSheafToGrpSheaf J).obj A).over U)} (e : P ≅ Q)
    (a : Multiplicative (A.obj.obj (op U))) :
    Aut.autMulEquivOfIso e (bandMulEquiv A U P a) = bandMulEquiv A U Q a := by
  rw [bandMulEquiv_apply, bandMulEquiv_apply, Torsor.autMulEquivOfIso_translation]

/-- *The canonical banding of the stack of torsors* under a sheaf of abelian groups {lean}`A`
(Olsson, Lemma 31.4): over $`U`, a section $`a` of {lean}`A` acts on a torsor $`P` under the
restriction of {lean}`A` to the slice site over $`U` by translation by the restrictions of $`a`.
This identifies $`A(U)` with $`\operatorname{Aut} P` ({name}`Torsor.translationEquiv`), without a
local trivialization of $`P`. -/
def torsorPseudofunctorAbelianBanding :
    (torsorPseudofunctor ((abelianSheafToGrpSheaf J).obj A)).AbelianBanding J A where
  mulEquiv U P := bandMulEquiv A U P
  mapAut_mulEquiv f P a := mapAut_bandMulEquiv A f P a
  autMulEquivOfIso_mulEquiv e a := autMulEquivOfIso_bandMulEquiv A e a

variable {A}

/-- The band automorphism of a section {lean}`a` of {lean}`A` over {lean}`U` is the translation by
the compatible family of the restrictions of {lean}`a`. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    (torsorPseudofunctorAbelianBanding A).mulEquiv U P a =
      P.translation
        ((overSectionsMulEquiv _ U).symm (abelianSheafToGrpSheafObjEquiv A (op U) a)) :=
  bandMulEquiv_apply A U P a

/-- The arrow underlying the band automorphism of a section {lean}`a` of {lean}`A` over {lean}`U` is
the translation by the compatible family of the restrictions of {lean}`a`. -/
@[simp]
lemma torsorPseudofunctorAbelianBanding_mulEquiv_asIso_hom (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U P a).asIso.hom =
      P.translationHom
        ((overSectionsMulEquiv _ U).symm (abelianSheafToGrpSheafObjEquiv A (op U) a)) :=
  (congrArg (fun g : Aut P ↦ g.asIso.hom) (torsorPseudofunctorAbelianBanding_mulEquiv U P a)).trans
    (Torsor.translation_asIso_hom _ _)

/-- The band automorphism of a section {lean}`a` of {lean}`A` over {lean}`U` acts on a section
{lean}`p` of {lean}`P` over {lean}`X : Over U` by the restriction of {lean}`a` to
{lean}`X.unop.left`. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) (X : (Over U)ᵒᵖ) (p : P.sheaf.obj.obj X) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U P a).asIso.hom.hom.hom.app X p =
      HSMul.hSMul (α := (((abelianSheafToGrpSheaf J).obj A).over U).obj.obj X)
        (abelianSheafToGrpSheafObjEquiv A (op X.unop.left)
          (.ofAdd (A.obj.map X.unop.hom.op a.toAdd))) p := by
  rw [torsorPseudofunctorAbelianBanding_mulEquiv_asIso_hom, Torsor.translationHom_hom_app,
    GrpCat.sectionsπMonoidHom_apply, overSectionsMulEquiv_symm_apply_val,
    abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]

/-- The band automorphism of the section $`0` is the identity of the torsor. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv_ofAdd_zero_asIso_hom (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U)) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U P (.ofAdd 0)).asIso.hom = 𝟙 P := by
  simp only [torsorPseudofunctorAbelianBanding_mulEquiv_asIso_hom, ofAdd_zero, map_one,
    Torsor.translationHom_one]
  -- The identities of the fibre of the stack and of the category of torsors agree by definition.
  rfl

/-- On the trivial torsor, the band automorphism of a section {lean}`a` of {lean}`A` over {lean}`U`
is the translation of the sections of {lean}`A` by {lean}`a`: it adds the restriction of {lean}`a`
to {lean}`X.unop.left` to a section of {lean}`A` over {lean}`X.unop.left`, for {lean}`X : Over U`.
-/
lemma torsorPseudofunctorAbelianBanding_mulEquiv_trivial_hom_hom_app (U : C)
    (a : Multiplicative (A.obj.obj (op U))) (X : (Over U)ᵒᵖ)
    (b : Multiplicative (A.obj.obj (op X.unop.left))) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U (Torsor.trivial _) a).asIso.hom.hom.hom.app X
        (abelianSheafToGrpSheafObjEquiv A (op X.unop.left) b) =
      abelianSheafToGrpSheafObjEquiv A (op X.unop.left)
        (.ofAdd (A.obj.map X.unop.hom.op a.toAdd + b.toAdd)) := by
  refine (torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app U (Torsor.trivial _) a X
    _).trans ?_
  refine (Torsor.trivial_smul _ _).trans ?_
  rw [← map_mul, ofAdd_add, ofAdd_toAdd]

end CategoryTheory.Sheaf
