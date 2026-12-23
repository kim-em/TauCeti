/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.LM
public import TauCeti.AlgebraicTopology.Quasicategory.Monoidal
import TauCeti.CategoryTheory.CategoryOfOperators.Nerve.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Left-tensored quasicategories

A left-tensored quasicategory is a coCartesian fibration of $`\infty`-operads
$`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})` over the $`\infty`-operad
{name}`TauCeti.LM` of left modules ({forward}`SSet.LeftTensoredQuasicategory`). Concretely, it is a
coCartesian fibration such that for every word $`w` of colors the functors
$`O_w \longrightarrow O_{w i}` associated to the projections {forward_lean}`TauCeti.LM.ρ i` together
give a categorical equivalence $`O_w \longrightarrow \prod_i O_{w i}`
({forward}`SSet.leftTensoredQuasicategory_iff`).

It has two underlying quasicategories, the fibres over the two colors of {name}`TauCeti.LM`.
Restricting $`p` along the inclusion
$`N(\mathrm{Assoc}^{\otimes}) \longrightarrow N(\mathrm{LM}^{\otimes})` of the algebra color $`a`
gives a monoidal quasicategory $`C^{\otimes} \longrightarrow N(\mathrm{Assoc}^{\otimes})`
({forward}`SSet.LeftTensoredQuasicategory.monoidalQuasicategory_of_isPullback`), with underlying
quasicategory the fibre over $`a`
({forward}`SSet.LeftTensoredQuasicategory.algebraFiberIsoOfIsPullback`). The fibre over the module
color $`m` is the quasicategory $`M` on which $`C` acts
({forward}`SSet.LeftTensoredQuasicategory.moduleFiber`): the functor associated to the active map
from the word $`(a, m)` to $`m` is the action $`C \times M \longrightarrow M`.

A monoidal quasicategory $`p \colon C^{\otimes} \longrightarrow N(\mathrm{Assoc}^{\otimes})` is
left-tensored over itself: its base change along the map
$`N(\mathrm{LM}^{\otimes}) \longrightarrow N(\mathrm{Assoc}^{\otimes})` forgetting colors is
left-tensored ({forward}`SSet.MonoidalQuasicategory.leftTensoredQuasicategory_of_isPullback`), its
module quasicategory is the underlying quasicategory $`C`
({forward}`SSet.MonoidalQuasicategory.moduleFiberIsoOfIsPullback`), and its restriction to
$`N(\mathrm{Assoc}^{\otimes})` is $`p` again
({forward}`SSet.MonoidalQuasicategory.isIso_comp_of_isPullback_of_isPullback`), since forgetting the
colors of the algebra color is the identity of $`\mathrm{Assoc}^{\otimes}`.

## Main definitions

* {forward_lean}`SSet.LeftTensoredQuasicategory p`: the map
  $`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})` is a left-tensored quasicategory.
* {forward_lean}`SSet.LeftTensoredQuasicategory.algebraFiber p`,
  {forward_lean}`SSet.LeftTensoredQuasicategory.moduleFiber p`: the fibres over the algebra color
  and over the module color.

## Main results

* {forward}`SSet.leftTensoredQuasicategory_iff`: the Segal condition for the projections of
  $`\mathrm{LM}^{\otimes}`.
* {forward}`SSet.LeftTensoredQuasicategory.monoidalQuasicategory_of_isPullback`: the monoidal
  quasicategory acting on a left-tensored quasicategory.
* {forward}`SSet.MonoidalQuasicategory.leftTensoredQuasicategory_of_isPullback`: a monoidal
  quasicategory is left-tensored over itself.

## References

* J. Lurie, _Higher Algebra_, §4.2.1 (Definitions 4.2.1.7 and 4.2.1.19).
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet

variable {X X' X'' : SSet.{u}}

/-- A left-tensored quasicategory: a coCartesian fibration of $`\infty`-operads
$`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})` over the $`\infty`-operad of left
modules. The fibre over the module color is left-tensored over the monoidal quasicategory obtained
by restriction to the algebra color. -/
abbrev LeftTensoredQuasicategory (p : X ⟶ nerve LM.{u}) : Prop :=
  OperadicCoCartesianFibration.{u} (nerveMap LM.toFinPointed.{u}) p

/-- *The Segal condition for left-tensored quasicategories*: a coCartesian fibration
$`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})` is a left-tensored quasicategory
exactly when, for every word $`w` of colors, the functors associated to the projections {name}`LM.ρ`
$`i \colon w \longrightarrow w i` give a categorical equivalence
$`O_w \longrightarrow \prod_i O_{w i}`. -/
theorem leftTensoredQuasicategory_iff (p : X ⟶ nerve LM.{u}) [CoCartesianFibration p] :
    LeftTensoredQuasicategory p ↔
      ∀ w : LM.{u}, IsSegalAlong p fun i : Fin w.len ↦ nerve.edgeMk (LM.ρ i) :=
  operadicCoCartesianFibration_nerveMap_iff LM.toFinPointed p (fun w (i : Fin w.len) ↦ LM.ρ i)
    (fun w (i : Fin w.len) ↦ LM.isCoCartesian_edgeMk_of_isInert _ (by
      rw [LM.ρ_toAssoc, Assoc.ρ_base]
      exact FinPointed.isInert_ρ (n := FinPointed.mk w.len) i))
    (fun w i ↦ congrArg Edge.edge (LM.edgeMk_ρ_map_toFinPointed w i))
    (fun _ i _ ↦ LM.edge_eq_edgeMk_ρ_of_map_edge i)

namespace LeftTensoredQuasicategory

/-- The fibre of $`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})` over the algebra
color $`a`. When {lean}`p` is left-tensored, it is the underlying quasicategory of the monoidal
quasicategory obtained by restriction to $`\mathrm{Assoc}^{\otimes}`
({forward}`LeftTensoredQuasicategory.algebraFiberIsoOfIsPullback`). -/
abbrev algebraFiber (p : X ⟶ nerve LM.{u}) : SSet.{u} :=
  fiber p LM.Color.a.vertex

/-- The module quasicategory of $`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})`:
the fibre over the module color $`m`. When {lean}`p` is left-tensored, it is left-tensored over the
monoidal quasicategory obtained by restriction to $`\mathrm{Assoc}^{\otimes}`. -/
abbrev moduleFiber (p : X ⟶ nerve LM.{u}) : SSet.{u} :=
  fiber p LM.Color.m.vertex

/-- *The monoidal quasicategory acting on a left-tensored quasicategory*: the base change of a
left-tensored quasicategory along the inclusion
$`N(\mathrm{Assoc}^{\otimes}) \longrightarrow N(\mathrm{LM}^{\otimes})` of the algebra color is a
monoidal quasicategory. -/
theorem monoidalQuasicategory_of_isPullback {p : X ⟶ nerve LM.{u}} [LeftTensoredQuasicategory p]
    {t : X' ⟶ X} {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    MonoidalQuasicategory p' :=
  .of_isPullback Assoc.toLMOperadHom (p := p) (t := t) (by rwa [Assoc.toLMOperadHom_hom])

/-- The underlying quasicategory of the restriction of
$`p \colon O^{\otimes} \longrightarrow N(\mathrm{LM}^{\otimes})` to $`N(\mathrm{Assoc}^{\otimes})`
is the fibre of {lean}`p` over the algebra color. -/
noncomputable def algebraFiberIsoOfIsPullback {p : X ⟶ nerve LM.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    (fiber p' (nerveEquiv.symm (Assoc.mk 1)) : SSet) ≅ algebraFiber p :=
  fiber.isoOfIsPullbackOfEq sq (nerveMap_app_nerveEquiv_symm _ _)

@[reassoc (attr := simp)]
lemma algebraFiberIsoOfIsPullback_hom_ι {p : X ⟶ nerve LM.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    (algebraFiberIsoOfIsPullback sq).hom ≫ (fiber p LM.Color.a.vertex).ι =
      (fiber p' (nerveEquiv.symm (Assoc.mk 1))).ι ≫ t :=
  fiber.isoOfIsPullbackOfEq_hom_ι sq _

@[reassoc (attr := simp)]
lemma algebraFiberIsoOfIsPullback_inv_ι {p : X ⟶ nerve LM.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    (algebraFiberIsoOfIsPullback sq).inv ≫ (fiber p' (nerveEquiv.symm (Assoc.mk 1))).ι =
      sq.lift (fiber p LM.Color.a.vertex).ι (const (nerveEquiv.symm (Assoc.mk 1)))
        ((fiber.ι_comp _ _).trans
          ((congrArg const (nerveMap_app_nerveEquiv_symm Assoc.toLM.{u} (Assoc.mk 1))).symm.trans
            (const_comp _ _).symm)) :=
  fiber.isoOfIsPullbackOfEq_inv_ι sq _

end LeftTensoredQuasicategory

/-! ### A monoidal quasicategory is left-tensored over itself -/

namespace MonoidalQuasicategory

/-- *A monoidal quasicategory is left-tensored over itself*: the base change of a monoidal
quasicategory along the map $`N(\mathrm{LM}^{\otimes}) \longrightarrow N(\mathrm{Assoc}^{\otimes})`
forgetting colors is a left-tensored quasicategory. -/
theorem leftTensoredQuasicategory_of_isPullback {p : X ⟶ nerve Assoc.{u}}
    [MonoidalQuasicategory p] {t : X' ⟶ X} {p' : X' ⟶ nerve LM.{u}}
    (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) : LeftTensoredQuasicategory p' :=
  .of_isPullback LM.toAssocOperadHom (p := p) (t := t) (by rwa [LM.toAssocOperadHom_hom])

/-- The module quasicategory of the base change of
$`p \colon C^{\otimes} \longrightarrow N(\mathrm{Assoc}^{\otimes})` along the map
$`N(\mathrm{LM}^{\otimes}) \longrightarrow N(\mathrm{Assoc}^{\otimes})` forgetting colors is the
underlying quasicategory of {lean}`p`. -/
noncomputable def moduleFiberIsoOfIsPullback {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) :
    LeftTensoredQuasicategory.moduleFiber p' ≅
      (fiber p (nerveEquiv.symm (Assoc.mk 1)) : SSet) :=
  fiber.isoOfIsPullbackOfEq sq (nerveMap_app_nerveEquiv_symm _ _)

@[reassoc (attr := simp)]
lemma moduleFiberIsoOfIsPullback_hom_ι {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) :
    (moduleFiberIsoOfIsPullback sq).hom ≫ (fiber p (nerveEquiv.symm (Assoc.mk 1))).ι =
      (fiber p' LM.Color.m.vertex).ι ≫ t :=
  fiber.isoOfIsPullbackOfEq_hom_ι sq _

@[reassoc (attr := simp)]
lemma moduleFiberIsoOfIsPullback_inv_ι {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) :
    (moduleFiberIsoOfIsPullback sq).inv ≫ (fiber p' LM.Color.m.vertex).ι =
      sq.lift (fiber p (nerveEquiv.symm (Assoc.mk 1))).ι (const LM.Color.m.vertex)
        ((fiber.ι_comp _ _).trans
          ((congrArg const (nerveMap_app_nerveEquiv_symm LM.toAssoc.{u} ⟨1, fun _ ↦ .m⟩)).symm.trans
            (const_comp _ _).symm)) :=
  fiber.isoOfIsPullbackOfEq_inv_ι sq _

/-- *The monoidal quasicategory acting on a monoidal quasicategory {lean}`p` left-tensored over
itself is {lean}`p`*: restricting the base change of
$`p \colon C^{\otimes} \longrightarrow N(\mathrm{Assoc}^{\otimes})` along
$`N(\mathrm{LM}^{\otimes}) \longrightarrow N(\mathrm{Assoc}^{\otimes})` to the algebra color gives
back $`C^{\otimes}`, since the composite
$`N(\mathrm{Assoc}^{\otimes}) \longrightarrow N(\mathrm{LM}^{\otimes}) \longrightarrow N(\mathrm{Assoc}^{\otimes})`
is the identity. The isomorphism $`t' \gg t` lies over $`N(\mathrm{Assoc}^{\otimes})`, by the two
squares. -/
theorem isIso_comp_of_isPullback_of_isPullback {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u}))
    {t' : X'' ⟶ X'} {p'' : X'' ⟶ nerve Assoc.{u}}
    (sq' : IsPullback t' p'' p' (nerveMap Assoc.toLM.{u})) : IsIso (t' ≫ t) := by
  have h := sq'.paste_horiz sq
  rw [← Functor.nerveMap_comp, Assoc.toLM_comp_toAssoc, nerveMap_id] at h
  exact h.isIso_fst_of_isIso

end MonoidalQuasicategory

end SSet
