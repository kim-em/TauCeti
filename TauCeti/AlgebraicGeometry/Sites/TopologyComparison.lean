/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.EtaleComparison
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.EtaleComparison
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.ZariskiComparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Composing the comparison morphisms between the topologies of a scheme

Let $`X` be a scheme. The comparison morphisms of topoi
$`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\text{ét}} \to X_{\mathrm{Nis}} \to X_{\mathrm{Zar}}` are
each induced by a continuous functor of sites: the inclusion
{forward_lean (ns := AlgebraicGeometry.Scheme)}`(Etale.forget X : CategoryTheory.Functor X.Etale (CategoryTheory.Over X))`
of étale $`X`-schemes (for $`a_X`), the identity of
{forward_lean (ns := AlgebraicGeometry.Scheme)}`(X : Scheme).Etale` (for
$`X_{\text{ét}} \to X_{\mathrm{Nis}}`), and
{forward_lean (ns := AlgebraicGeometry.Scheme)}`(opensToEtale X : CategoryTheory.Functor X.Opens X.Etale)`
(for $`X_{\mathrm{Nis}} \to X_{\mathrm{Zar}}`). This file composes them.

The functor {forward_lean (ns := AlgebraicGeometry.Scheme)}`opensToEtale X` is continuous from the
Zariski topology to the small étale topology, as the composite of
{forward_lean (ns := AlgebraicGeometry.Scheme)}`opensToEtale X` (Zariski to Nisnevich) and the
identity (Nisnevich to étale). This gives the comparison morphism
$`X_{\text{ét}} \to X_{\mathrm{Zar}}`, whose direct image
{forward}`AlgebraicGeometry.Scheme.etaleToZariskiPushforward` applied to $`X` and $`A` restricts an
étale sheaf to the open subschemes of $`X`. Its direct image is the composite of the direct images
through $`X_{\mathrm{Nis}}` ({forward}`AlgebraicGeometry.Scheme.etaleToZariskiPushforwardIsoComp`),
so its inverse image, when the étale and Nisnevich sheafifications exist, is the composite of the
two inverse images ({forward}`AlgebraicGeometry.Scheme.etaleToZariskiAdjunction`,
{forward}`AlgebraicGeometry.Scheme.etaleToZariskiPullbackIso`).

Likewise the restriction of a big fppf sheaf to the open subschemes of $`X`
({forward}`AlgebraicGeometry.Scheme.fppfToZariskiPushforward` applied to $`X` and $`A`, the direct
image along
{forward_lean (ns := AlgebraicGeometry.Scheme)}`CategoryTheory.Functor.comp (opensToEtale X) (Etale.forget X)`)
is the direct image of $`a_X` followed by the direct images through $`X_{\mathrm{Nis}}`
({forward}`AlgebraicGeometry.Scheme.fppfToZariskiPushforwardIsoComp`), and by
{name}`AlgebraicGeometry.Scheme.aXPushforwardIsoComp` also the direct image of
$`\varepsilon : (\mathrm{Sch}/X)_{\mathrm{fppf}} \to (\mathrm{Sch}/X)_{\text{ét}}` followed by
restriction to the small étale site and then to the open subschemes. When the inverse image of
$`a_X` exists, the inverse image of $`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\mathrm{Zar}}` is
therefore that of $`X_{\text{ét}} \to X_{\mathrm{Zar}}` followed by that of $`a_X`
({forward}`AlgebraicGeometry.Scheme.fppfToZariskiAdjunction`,
{forward}`AlgebraicGeometry.Scheme.fppfToZariskiPullbackIso`).

All these isomorphisms are identities: each direct image is restriction along a functor, and the
functors compose on the nose.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.etaleToZariskiPushforward`,
  {forward}`AlgebraicGeometry.Scheme.etaleToZariskiPullback`,
  {forward}`AlgebraicGeometry.Scheme.etaleToZariskiAdjunction`: the comparison morphism
  $`X_{\text{ét}} \to X_{\mathrm{Zar}}`.
* {forward}`AlgebraicGeometry.Scheme.etaleToZariskiPushforwardIsoComp`: it factors through
  $`X_{\mathrm{Nis}}`.
* {forward}`AlgebraicGeometry.Scheme.etaleToZariskiPullbackIso`: its inverse image is Mathlib's
  pullback of sheaves along {forward_lean (ns := AlgebraicGeometry.Scheme)}`opensToEtale X`.
* {forward}`AlgebraicGeometry.Scheme.fppfToZariskiPushforward`,
  {forward}`AlgebraicGeometry.Scheme.fppfToZariskiPushforwardIsoComp`: the comparison
  $`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\mathrm{Zar}}` factors through $`a_X`, $`X_{\text{ét}}`
  and $`X_{\mathrm{Nis}}`.
* {forward}`AlgebraicGeometry.Scheme.fppfToZariskiPullback`,
  {forward}`AlgebraicGeometry.Scheme.fppfToZariskiAdjunction`,
  {forward}`AlgebraicGeometry.Scheme.fppfToZariskiPullbackIso`: its inverse image, when that of
  $`a_X` exists, is the inverse image of $`X_{\text{ét}} \to X_{\mathrm{Zar}}` followed by that of
  $`a_X`, and is Mathlib's pullback of sheaves along
  {forward_lean (ns := AlgebraicGeometry.Scheme)}`CategoryTheory.Functor.comp (opensToEtale X) (Etale.forget X)`.

## References

* [Stacks Project, Section 59.100](https://stacks.math.columbia.edu/tag/0DDK), *Comparing
  fppf and étale topologies*.
-/

public section

universe v' u u'

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (A : Type u') [Category.{v'} A]

/-- The functor {lean}`opensToEtale X` is continuous from the Zariski topology to the small étale
topology: it is the composite of {lean}`opensToEtale X`, continuous to the small Nisnevich topology,
with the identity of {lean}`X.Etale`, continuous from the Nisnevich to the étale topology. -/
instance isContinuous_opensToEtale_smallEtaleTopology :
    (opensToEtale X).IsContinuous (Opens.grothendieckTopology X) (smallEtaleTopology X) :=
  Functor.isContinuous_comp' (F₁ := opensToEtale X) (F₂ := 𝟭 X.Etale)
    (Functor.rightUnitor _) (Opens.grothendieckTopology X) (smallNisnevichTopology X)
    (smallEtaleTopology X)

/-! ### The comparison morphism $`X_{\text{ét}} \to X_{\mathrm{Zar}}` -/

/-- The direct image of the comparison morphism of topoi $`X_{\text{ét}} \to X_{\mathrm{Zar}}`: the
restriction of an étale sheaf on {lean}`X` to the open subschemes of {lean}`X`. -/
noncomputable abbrev etaleToZariskiPushforward :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (Opens.grothendieckTopology X) A :=
  (opensToEtale X).sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    (smallEtaleTopology X)

/-- *The comparisons compose, direct images.* The direct image of
$`X_{\text{ét}} \to X_{\mathrm{Zar}}` is the direct image of $`X_{\text{ét}} \to X_{\mathrm{Nis}}`
followed by that of $`X_{\mathrm{Nis}} \to X_{\mathrm{Zar}}`. -/
noncomputable def etaleToZariskiPushforwardIsoComp :
    etaleToZariskiPushforward X A ≅
      etaleToNisnevichPushforward X A ⋙ nisnevichToZariskiPushforward X A :=
  -- Both sides send `F` to the sheaf with underlying presheaf `(opensToEtale X).op ⋙ F.obj`:
  -- composing with `(𝟭 X.Etale).op` is definitionally the identity, so `Iso.refl` typechecks.
  Iso.refl _

/-- The components of {name}`etaleToZariskiPushforwardIsoComp` are identities. -/
@[simp]
theorem etaleToZariskiPushforwardIsoComp_hom_app_hom (F : Sheaf (smallEtaleTopology X) A) :
    ((etaleToZariskiPushforwardIsoComp X A).hom.app F).hom = 𝟙 _ := by
  -- The iso is `Iso.refl _`; the two sides differ only in how the presheaf is written.
  ext; rfl

/-- The components of the inverse of {name}`etaleToZariskiPushforwardIsoComp` are identities. -/
@[simp]
theorem etaleToZariskiPushforwardIsoComp_inv_app_hom (F : Sheaf (smallEtaleTopology X) A) :
    ((etaleToZariskiPushforwardIsoComp X A).inv.app F).hom = 𝟙 _ := by
  -- As in `etaleToZariskiPushforwardIsoComp_hom_app_hom`.
  ext; rfl

section Pullback

variable [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallNisnevichTopology X) A]

/-- The inverse image of the comparison morphism of topoi $`X_{\text{ét}} \to X_{\mathrm{Zar}}`: the
inverse image of $`X_{\mathrm{Nis}} \to X_{\mathrm{Zar}}` followed by that of
$`X_{\text{ét}} \to X_{\mathrm{Nis}}`, that is, the étale sheafification of the Nisnevich
sheafification of the presheaf $`V \mapsto F(\text{image of } V)`. -/
noncomputable abbrev etaleToZariskiPullback :
    Sheaf (Opens.grothendieckTopology X) A ⥤ Sheaf (smallEtaleTopology X) A :=
  nisnevichToZariskiPullback X A ⋙ etaleToNisnevichPullback X A

/-- *The comparisons compose, inverse images.* The inverse image of
$`X_{\text{ét}} \to X_{\mathrm{Zar}}` is left adjoint to its direct image. -/
noncomputable def etaleToZariskiAdjunction :
    etaleToZariskiPullback X A ⊣ etaleToZariskiPushforward X A :=
  ((nisnevichToZariskiAdjunction X A).comp (etaleToNisnevichAdjunction X A)).ofNatIsoRight
    (etaleToZariskiPushforwardIsoComp X A).symm

noncomputable instance isRightAdjoint_etaleToZariskiPushforward :
    (etaleToZariskiPushforward X A).IsRightAdjoint :=
  (etaleToZariskiAdjunction X A).isRightAdjoint

/-- The inverse image {lean}`etaleToZariskiPullback X A` is the general pullback of sheaves along
the continuous functor {lean}`opensToEtale X`. -/
noncomputable def etaleToZariskiPullbackIso :
    (opensToEtale X).sheafPullback A (Opens.grothendieckTopology X) (smallEtaleTopology X) ≅
      etaleToZariskiPullback X A :=
  ((opensToEtale X).sheafAdjunctionContinuous A _ _).leftAdjointUniq
    (etaleToZariskiAdjunction X A)

/- The inverse image of `X_ét → X_Zar` is exact when `A` has finite limits and both
sheafifications preserve them. -/
example [HasFiniteLimits A] [HasSheafify (smallEtaleTopology X) A]
    [HasSheafify (smallNisnevichTopology X) A] :
    PreservesFiniteLimits (etaleToZariskiPullback X A) :=
  inferInstance

end Pullback

/-! ### The comparison $`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\mathrm{Zar}}` -/

/-- The functor {lean}`opensToEtale X ⋙ Etale.forget X`, viewing an open subscheme of {lean}`X` as
an {lean}`X`-scheme, is continuous from the Zariski topology to the big fppf topology. -/
instance isContinuous_opensToEtale_comp_forget :
    (opensToEtale X ⋙ Etale.forget X).IsContinuous (Opens.grothendieckTopology X)
      (fppfTopology.over X) :=
  Functor.isContinuous_comp _ _ _ (smallEtaleTopology X) _

/-- The direct image of the comparison morphism of topoi
$`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\mathrm{Zar}}`: the restriction of a big fppf sheaf on
{lean}`X`-schemes to the open subschemes of {lean}`X`. -/
noncomputable abbrev fppfToZariskiPushforward :
    Sheaf (fppfTopology.over X) A ⥤ Sheaf (Opens.grothendieckTopology X) A :=
  (opensToEtale X ⋙ Etale.forget X).sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    (fppfTopology.over X)

/-- *The comparisons compose, from the big fppf site.* Restricting a big fppf sheaf to the open
subschemes of {lean}`X` is the direct image of $`a_X`, followed by those of
$`X_{\text{ét}} \to X_{\mathrm{Nis}}` and $`X_{\mathrm{Nis}} \to X_{\mathrm{Zar}}`. -/
noncomputable def fppfToZariskiPushforwardIsoComp :
    fppfToZariskiPushforward X A ≅
      aXPushforward X A ⋙ etaleToNisnevichPushforward X A ⋙ nisnevichToZariskiPushforward X A :=
  -- Both sides send `F` to the sheaf with underlying presheaf
  -- `(opensToEtale X ⋙ Etale.forget X).op ⋙ F.obj`, up to the associativity of composition of
  -- functors and composition with `(𝟭 X.Etale).op`, which hold definitionally.
  Iso.refl _

/-- The components of {name}`fppfToZariskiPushforwardIsoComp` are identities. -/
@[simp]
theorem fppfToZariskiPushforwardIsoComp_hom_app_hom (F : Sheaf (fppfTopology.over X) A) :
    ((fppfToZariskiPushforwardIsoComp X A).hom.app F).hom = 𝟙 _ := by
  -- As in `etaleToZariskiPushforwardIsoComp_hom_app_hom`.
  ext; rfl

/-- The components of the inverse of {name}`fppfToZariskiPushforwardIsoComp` are identities. -/
@[simp]
theorem fppfToZariskiPushforwardIsoComp_inv_app_hom (F : Sheaf (fppfTopology.over X) A) :
    ((fppfToZariskiPushforwardIsoComp X A).inv.app F).hom = 𝟙 _ := by
  -- As in `etaleToZariskiPushforwardIsoComp_hom_app_hom`.
  ext; rfl

section FppfPullback

variable [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallNisnevichTopology X) A]
  [(aXPushforward X A).IsRightAdjoint]

/-- The inverse image of the comparison morphism of topoi
$`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\mathrm{Zar}}`: the inverse image of
$`X_{\text{ét}} \to X_{\mathrm{Zar}}` followed by that of $`a_X`. -/
noncomputable abbrev fppfToZariskiPullback :
    Sheaf (Opens.grothendieckTopology X) A ⥤ Sheaf (fppfTopology.over X) A :=
  etaleToZariskiPullback X A ⋙ aXPullback X A

/-- The inverse image of $`(\mathrm{Sch}/X)_{\mathrm{fppf}} \to X_{\mathrm{Zar}}` is left adjoint to
its direct image. -/
noncomputable def fppfToZariskiAdjunction :
    fppfToZariskiPullback X A ⊣ fppfToZariskiPushforward X A :=
  ((etaleToZariskiAdjunction X A).comp (aXAdjunction X A)).ofNatIsoRight
    (Functor.isoWhiskerLeft _ (etaleToZariskiPushforwardIsoComp X A) ≪≫
      (fppfToZariskiPushforwardIsoComp X A).symm)

noncomputable instance isRightAdjoint_fppfToZariskiPushforward :
    (fppfToZariskiPushforward X A).IsRightAdjoint :=
  (fppfToZariskiAdjunction X A).isRightAdjoint

/-- The inverse image {lean}`fppfToZariskiPullback X A` is the general pullback of sheaves along the
continuous functor {lean}`opensToEtale X ⋙ Etale.forget X`. -/
noncomputable def fppfToZariskiPullbackIso :
    (opensToEtale X ⋙ Etale.forget X).sheafPullback A (Opens.grothendieckTopology X)
        (fppfTopology.over X) ≅
      fppfToZariskiPullback X A :=
  ((opensToEtale X ⋙ Etale.forget X).sheafAdjunctionContinuous A _ _).leftAdjointUniq
    (fppfToZariskiAdjunction X A)

end FppfPullback

end AlgebraicGeometry.Scheme
