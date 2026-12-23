/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Base
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Gerbes over algebraic spaces and their base

A stack in groupoids $`X` over schemes _is a gerbe_ if it is a gerbe over some algebraic space:
there are an algebraic space $`F` and a morphism $`X \longrightarrow F` which is a relative gerbe
for the fppf topology, so that every section of $`F` lifts fppf-locally to an object of $`X` and any
two objects of $`X` with the same image are fppf-locally isomorphic, compatibly with any given
identification of their images (Stacks, Definition 101.28.1).

The algebraic space $`F` is determined by $`X`. Stacks defines the base $`X^\flat` of a gerbe as the
fppf sheafification of the presheaf of isomorphism classes $`T \mapsto \operatorname{Ob} X(T)/\cong`
and proves that it is an algebraic space over which $`X` is a gerbe (Stacks, Lemma 101.28.2). The
objects of the fibres of a stack in groupoids over {forward_lean}`AlgebraicGeometry.Scheme.{u}` live
in {forward_lean}`Type (u + 1)`, so that sheafification is a sheaf of {forward_lean}`Type (u + 1)`,
while algebraic spaces are sheaves of {forward_lean}`Type u`. Here the base
{forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.gerbeBase)}`StackInGroupoids.gerbeBase`
is therefore an algebraic space over which $`X` is a gerbe, chosen once and for all, and it is the
sheafified isomorphism classes of $`X` up to this change of universe
({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.moduliSheafIsoGerbeBase)}`StackInGroupoids.moduliSheafIsoGerbeBase`).
It is unique up to unique isomorphism under $`X`
({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.existsUnique_iso_nonempty_toGerbeBase_comp_ofSheafMap_iso)}`StackInGroupoids.existsUnique_iso_nonempty_toGerbeBase_comp_ofSheafMap_iso`),
and every morphism from $`X` to an fppf sheaf, in particular to an algebraic space, factors uniquely
through it
({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.existsUnique_nonempty_toGerbeBase_comp_ofSheafMap_iso)}`StackInGroupoids.existsUnique_nonempty_toGerbeBase_comp_ofSheafMap_iso`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.StackInGroupoids.IsGerbeOverSomeSpace`: a stack in groupoids
  which is a gerbe over some algebraic space. Algebraic spaces are gerbes over themselves
  ({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.isGerbeOverSomeSpace_ofSheaf)}`StackInGroupoids.isGerbeOverSomeSpace_ofSheaf`).
* {forward}`TauCeti.AlgebraicGeometry.StackInGroupoids.gerbeBase`,
  {forward}`TauCeti.AlgebraicGeometry.StackInGroupoids.toGerbeBase`: the base $`X^\flat` of a gerbe
  $`X`, an algebraic space, and the morphism $`X \longrightarrow X^\flat`, a relative gerbe for the
  fppf topology.

## References

* Stacks Project, Morphisms of Stacks, Definition 101.28.1 and Lemma 101.28.2
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public noncomputable section

open CategoryTheory Opposite Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

variable (X : StackInGroupoids.{u})

/-- A stack in groupoids {lean}`X` over schemes _is a gerbe_ if it is a gerbe over some algebraic
space $`F`: some morphism $`X \longrightarrow F` is a relative gerbe for the fppf topology (Stacks,
Definition 101.28.1). -/
def IsGerbeOverSomeSpace : Prop :=
  ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u)) (p : X.Hom (ofSheaf F)),
    Spaces.IsAlgebraicSpace F.obj ∧ p.IsRelativeGerbe Scheme.fppfTopology

/-- A stack in groupoids is a gerbe exactly when some morphism from it to an algebraic space is a
relative gerbe for the fppf topology. -/
theorem isGerbeOverSomeSpace_iff : X.IsGerbeOverSomeSpace ↔
    ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u)) (p : X.Hom (ofSheaf F)),
      Spaces.IsAlgebraicSpace F.obj ∧ p.IsRelativeGerbe Scheme.fppfTopology :=
  (Iff.rfl)

/-- The stack in setoids of an algebraic space is a gerbe over it, through its identity. -/
theorem isGerbeOverSomeSpace_ofSheaf {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hF : Spaces.IsAlgebraicSpace F.obj) : (ofSheaf F).IsGerbeOverSomeSpace :=
  ⟨F, StrongTrans.id _, hF, StrongTrans.isRelativeGerbe_id _⟩

variable {X}

/-- A stack in groupoids with a fiberwise equivalence to a gerbe is a gerbe. -/
theorem IsGerbeOverSomeSpace.of_isFiberwiseEquiv {X' : StackInGroupoids.{u}} {e : X'.Hom X}
    (he : e.IsFiberwiseEquiv) (h : X.IsGerbeOverSomeSpace) : X'.IsGerbeOverSomeSpace := by
  obtain ⟨F, p, hF, hp⟩ := h
  have := StrongTrans.isRelativeGerbe_of_isEquivalence (J := Scheme.fppfTopology) e
    ((Hom.isFiberwiseEquiv_iff e).1 he)
  refine ⟨F, (e ≫ p : X'.toSchPseudofunctor ⟶ (ofSheaf F).toSchPseudofunctor), hF, ?_⟩
  exact StrongTrans.isRelativeGerbe_comp e p

variable (h : X.IsGerbeOverSomeSpace)

/-- The _base_ $`X^\flat` of a gerbe {lean}`X`: an algebraic space over which {lean}`X` is a gerbe,
chosen once and for all. It is unique up to unique isomorphism under {lean}`X`
({forward}`StackInGroupoids.existsUnique_iso_nonempty_toGerbeBase_comp_ofSheafMap_iso`), and it is
the fppf sheafification of the isomorphism classes of {lean}`X` up to a change of universe
({forward}`StackInGroupoids.moduliSheafIsoGerbeBase`). -/
def gerbeBase : Sheaf Scheme.fppfTopology.{u} (Type u) :=
  h.choose

/-- The morphism from a gerbe {lean}`X` to its base $`X^\flat`. -/
def toGerbeBase : X.Hom (ofSheaf (gerbeBase h)) :=
  h.choose_spec.choose

/-- The base of a gerbe is an algebraic space. -/
theorem isAlgebraicSpace_gerbeBase : Spaces.IsAlgebraicSpace (gerbeBase h).obj :=
  h.choose_spec.choose_spec.1

/-- A gerbe is a gerbe over its base: the morphism $`X \longrightarrow X^\flat` is a relative gerbe
for the fppf topology. -/
instance isRelativeGerbe_toGerbeBase : (toGerbeBase h).IsRelativeGerbe Scheme.fppfTopology :=
  h.choose_spec.choose_spec.2

/-- *Universal property of the base of a gerbe.* Every morphism {lean}`g` from a gerbe {lean}`X` to
the stack in setoids of an fppf sheaf {lean}`G`, in particular of an algebraic space, factors
through the base: there is a unique morphism of sheaves $`\varphi : X^\flat \longrightarrow G` with
$`\operatorname{toGerbeBase}(h) \gg \operatorname{ofSheafMap}(\varphi) \cong g`. -/
theorem existsUnique_nonempty_toGerbeBase_comp_ofSheafMap_iso
    {G : Sheaf Scheme.fppfTopology.{u} (Type u)} (g : X.Hom (ofSheaf G)) :
    ∃! φ : gerbeBase h ⟶ G, Nonempty ((toGerbeBase h ≫ ofSheafMap φ :
      X.toSchPseudofunctor ⟶ (ofSheaf G).toSchPseudofunctor) ≅ g) := by
  refine (Sheaf.homEquiv.existsUnique_congr fun φ ↦ ?_).2
    (StrongTrans.existsUnique_nonempty_comp_ofPresheafMap_iso (toGerbeBase h)
      (hq := isRelativeGerbe_toGerbeBase h) G.property g)
  -- `ofSheafMap φ` is `ofPresheafMap φ.hom`, `Sheaf.homEquiv φ` is `φ.hom`, and `ofSheaf G` is by
  -- definition the discrete pseudofunctor `ofPresheaf G.obj` of the site-level statement.
  rw [ofSheafMap_def]
  rfl

/-- *Uniqueness of the base of a gerbe.* If {lean}`X` is also a gerbe over an fppf sheaf {lean}`F`
through $`p : X \longrightarrow F`, there is a unique isomorphism $`e : X^\flat \cong F` with
$`\operatorname{toGerbeBase}(h) \gg \operatorname{ofSheafMap}(e_{\mathrm{hom}}) \cong p`, where
$`e_{\mathrm{hom}}` is the forward morphism of $`e`. -/
theorem existsUnique_iso_nonempty_toGerbeBase_comp_ofSheafMap_iso
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (p : X.Hom (ofSheaf F))
    [hp : p.IsRelativeGerbe Scheme.fppfTopology] :
    ∃! e : gerbeBase h ≅ F, Nonempty ((toGerbeBase h ≫ ofSheafMap e.hom :
      X.toSchPseudofunctor ⟶ (ofSheaf F).toSchPseudofunctor) ≅ p) := by
  refine ((fullyFaithfulSheafToPresheaf _ _).isoEquiv.existsUnique_congr fun e ↦ ?_).2
    (StrongTrans.existsUnique_iso_nonempty_comp_ofPresheafMap_iso (toGerbeBase h) p
      (hq := isRelativeGerbe_toGerbeBase h) (hq' := hp) (gerbeBase h).property F.property)
  -- As above, the two sides agree once `ofSheaf F` is unfolded to `ofPresheaf F.obj`, and the
  -- image of `e` under the inclusion of sheaves into presheaves has underlying morphism
  -- `e.hom.hom`.
  rw [ofSheafMap_def]
  rfl

/-- *The base of a gerbe is its sheaf of isomorphism classes.* The fppf sheafification of the
presheaf $`T \mapsto \operatorname{Ob} X(T)/\cong` of a gerbe {lean}`X` is its base $`X^\flat`,
lifted to the universe of the objects of the fibres of {lean}`X` (Stacks, Lemma 101.28.2). -/
def moduliSheafIsoGerbeBase :
    X.toSchPseudofunctor.moduliSheaf Scheme.fppfTopology ≅
      (sheafCompose Scheme.fppfTopology uliftFunctor.{u + 1, u}).obj (gerbeBase h) :=
  StrongTrans.moduliSheafIsoOfIsRelativeGerbe (toGerbeBase h)
    (hq := isRelativeGerbe_toGerbeBase h)

/-- The isomorphism {name}`StackInGroupoids.moduliSheafIsoGerbeBase` sends the class of an object
$`x` of {lean}`X` to the section of $`X^\flat` underlying the image of $`x` under
$`X \longrightarrow X^\flat`. -/
@[reassoc (attr := simp)]
lemma toSheafify_moduliSheafIsoGerbeBase_hom_hom :
    toSheafify Scheme.fppfTopology X.toSchPseudofunctor.moduliFunctor ≫
        (moduliSheafIsoGerbeBase h).hom.hom = (toGerbeBase h).moduliToPresheaf :=
  StrongTrans.toSheafify_moduliSheafIsoOfIsRelativeGerbe_hom_hom (toGerbeBase h)
    (hq := isRelativeGerbe_toGerbeBase h)

end TauCeti.AlgebraicGeometry.StackInGroupoids
