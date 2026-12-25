/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Subquotients along homomorphisms, subgroup inclusions, and boundary cases

This file develops canonical multiplicative and additive isomorphisms for group subquotients of
the form $`H` modulo {name}`Subgroup.subgroupOf` of $`K` in $`H`:

* *Pullback along a surjective homomorphism*: for $`f` a group homomorphism from $`G` to $`Q`
  surjective and $`K, H \le Q` with {name}`Subgroup.subgroupOf` of $`K` in $`H` normal,
  {forward}`MonoidHom.comapSubquotientEquivOfSurjective` identifies
  $`f^{-1}(H) / (f^{-1}(K) \cap f^{-1}(H))` with $`H` modulo {name}`Subgroup.subgroupOf` of $`K` in
  $`H`.
* *Pushforward along a subgroup inclusion*: for $`K, H \le M \le G` with {name}`Subgroup.subgroupOf`
  of $`K` in $`H` normal, {forward}`Subgroup.mapSubtypeSubquotientEquiv` identifies $`H` modulo
  {name}`Subgroup.subgroupOf` of $`K` in $`H` with the images of $`H` and $`K` in $`G` under
  {name}`Subgroup.subtype` of $`M`, forming the quotient of the image of $`H` by the image of $`K`
  in it.
* *Boundary case $`H = \top, K = \bot`*: {forward}`Subgroup.subquotientEquivOfEqTopOfEqBot`
  identifies $`H` modulo {name}`Subgroup.subgroupOf` of $`K` in $`H` with $`G`.

It also records how a subquotient is generated: when $`H = K \sqcup \operatorname{closure}(S)` for a
set $`S` of elements of $`H`, with {name}`Subgroup.subgroupOf` of $`K` in $`H` normal, the classes
of the elements of $`S` generate $`H` modulo {name}`Subgroup.subgroupOf` of $`K` in $`H`
({forward}`Subgroup.closure_image_mk_eq_top_of_eq_sup_closure`).

## Main definitions

* {forward}`MonoidHom.comapSubquotientEquivOfSurjective`: subquotient isomorphism for preimages
  under a surjective homomorphism.
* {forward}`Subgroup.mapSubtypeSubquotientEquiv`: subquotient isomorphism for images under a
  subgroup inclusion.
* {forward}`Subgroup.subquotientEquivOfEqTopOfEqBot`: subquotient isomorphism when $`H = \top` and
  $`K = \bot`.

## Main results

* {forward}`Subgroup.closure_image_mk_eq_top_of_eq_sup_closure`: if
  $`K = N \sqcup \operatorname{closure}(S)` with {name}`Subgroup.subgroupOf` of $`N` in $`K` normal,
  the classes of the elements of $`S` generate $`K` modulo {name}`Subgroup.subgroupOf` of $`N` in
  $`K`.
-/

public section

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

/-- Pulling back two subgroups along {lean}`f : G →* Q` and restricting one to the other agrees with
pulling back {lean}`K.subgroupOf H` along {lean}`f.subgroupComap H`. -/
@[to_additive /-- Pulling back two additive subgroups along {lean}`f : G →+ Q` and restricting one
to the other agrees with pulling back {lean}`K.addSubgroupOf H` along {lean}`f.addSubgroupComap H`.
-/]
theorem comap_subgroupOf (f : G →* Q) (K H : Subgroup Q) :
    (K.comap f).subgroupOf (H.comap f) = (K.subgroupOf H).comap (f.subgroupComap H) :=
  rfl

/-- Normality of {lean}`K.subgroupOf H` pulls back along any group homomorphism {lean}`f : G →* Q`.
-/
@[to_additive /-- Normality of {lean}`K.addSubgroupOf H` pulls back along any additive group
homomorphism {lean}`f : G →+ Q`. -/]
instance normal_comap_subgroupOf (f : G →* Q) (K H : Subgroup Q)
    [hN : (K.subgroupOf H).Normal] :
    ((K.comap f).subgroupOf (H.comap f)).Normal := by
  rw [comap_subgroupOf]; exact hN.comap _

/-- The kernel of $`x \mapsto f(x) \bmod` {lean}`K.subgroupOf H` on {lean}`H.comap f` is
{lean}`(K.comap f).subgroupOf (H.comap f)`. -/
@[to_additive /-- The kernel of $`x \mapsto f(x) \bmod (K \cap H)` on {lean}`H.comap f` is
{lean}`(K.comap f).addSubgroupOf (H.comap f)`. -/]
theorem _root_.MonoidHom.ker_mk'_comp_subgroupComap (f : G →* Q) (K H : Subgroup Q)
    [(K.subgroupOf H).Normal] :
    ((QuotientGroup.mk' (K.subgroupOf H)).comp (f.subgroupComap H)).ker =
      (K.comap f).subgroupOf (H.comap f) := by
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← comap_subgroupOf]

/-- *A surjective group homomorphism identifies subquotients.* Given {lean}`f : G →* Q` surjective
and subgroups $`K, H` of {lean}`Q` with {lean}`K.subgroupOf H` normal, the subquotient of their
preimages is canonically isomorphic to {lean}`H ⧸ K.subgroupOf H`. -/
@[to_additive /-- *A surjective additive group homomorphism identifies subquotients.* Given
{lean}`f : G →+ Q` surjective and additive subgroups $`K, H` of {lean}`Q` with
{lean}`K.addSubgroupOf H` normal, the subquotient of their preimages
{lean}`(H.comap f) ⧸ (K.comap f).addSubgroupOf (H.comap f)` is canonically isomorphic to
{lean}`H ⧸ K.addSubgroupOf H`. -/]
noncomputable def _root_.MonoidHom.comapSubquotientEquivOfSurjective (f : G →* Q)
    (hf : Function.Surjective f) (K H : Subgroup Q) [(K.subgroupOf H).Normal] :
    ((H.comap f) ⧸ (K.comap f).subgroupOf (H.comap f)) ≃* (H ⧸ K.subgroupOf H) :=
  QuotientGroup.liftEquiv ((K.comap f).subgroupOf (H.comap f))
    ((QuotientGroup.mk'_surjective _).comp (f.subgroupComap_surjective H hf))
    (f.ker_mk'_comp_subgroupComap K H).symm

/-- Evaluation of {name}`MonoidHom.comapSubquotientEquivOfSurjective` on coset representatives. -/
@[to_additive (attr := simp) /-- Evaluation of
{name}`AddMonoidHom.comapSubquotientEquivOfSurjective` on coset representatives. -/]
theorem _root_.MonoidHom.comapSubquotientEquivOfSurjective_mk (f : G →* Q)
    (hf : Function.Surjective f) (K H : Subgroup Q) [(K.subgroupOf H).Normal]
    (x : H.comap f) :
    f.comapSubquotientEquivOfSurjective hf K H (QuotientGroup.mk x) =
      QuotientGroup.mk (f.subgroupComap H x) :=
  QuotientGroup.liftEquiv_mk _ _ _ x

/-- Pushing forward {lean}`K.subgroupOf H` along
{lean}`H.equivMapOfInjective M.subtype M.subtype_injective` yields
{lean}`(K.map M.subtype).subgroupOf (H.map M.subtype)`. -/
@[to_additive /-- Pushing forward {lean}`K.addSubgroupOf H` along
{lean}`H.equivMapOfInjective M.subtype M.subtype_injective` yields
{lean}`(K.map M.subtype).addSubgroupOf (H.map M.subtype)`. -/]
theorem map_equivMapOfInjective_subgroupOf {M : Subgroup G} (K H : Subgroup M) :
    (K.subgroupOf H).map (H.equivMapOfInjective M.subtype M.subtype_injective).toMonoidHom =
      (K.map M.subtype).subgroupOf (H.map M.subtype) := by
  let e := H.equivMapOfInjective M.subtype M.subtype_injective
  have hcomap : ((K.map M.subtype).subgroupOf (H.map M.subtype)).comap e.toMonoidHom =
      K.subgroupOf H := by
    rw [Subgroup.subgroupOf, Subgroup.comap_comap]
    have hcomp : (H.map M.subtype).subtype.comp e.toMonoidHom = M.subtype.comp H.subtype := rfl
    rw [hcomp, ← Subgroup.comap_comap,
      Subgroup.comap_map_eq_self_of_injective M.subtype_injective, Subgroup.comap_subtype]
  rw [← hcomap, Subgroup.map_comap_eq_self_of_surjective e.surjective]

/-- Mapping two subgroups of $`M \le G` into {lean}`G` via {lean}`M.subtype` preserves normality of
their relative subgroup. -/
@[to_additive /-- Mapping two additive subgroups of $`M \le G` into {lean}`G` via {lean}`M.subtype`
preserves normality of their relative additive subgroup. -/]
instance normal_map_subtype_subgroupOf {M : Subgroup G} (K H : Subgroup M)
    [hN : (K.subgroupOf H).Normal] :
    ((K.map M.subtype).subgroupOf (H.map M.subtype)).Normal := by
  let e := H.equivMapOfInjective M.subtype M.subtype_injective
  exact map_equivMapOfInjective_subgroupOf K H ▸ hN.map e.toMonoidHom e.surjective

/-- Mapping subgroups $`K, H \le M` to {lean}`G` along {lean}`M.subtype` identifies their
subquotient in {lean}`G` with {lean}`H ⧸ K.subgroupOf H`. -/
@[to_additive /-- Mapping additive subgroups $`K, H \le M` to {lean}`G` along {lean}`M.subtype`
identifies their subquotient in {lean}`G` with {lean}`H ⧸ K.addSubgroupOf H`. -/]
noncomputable def mapSubtypeSubquotientEquiv {M : Subgroup G} (K H : Subgroup M)
    [(K.subgroupOf H).Normal] :
    (H ⧸ K.subgroupOf H) ≃*
      ((H.map M.subtype) ⧸ (K.map M.subtype).subgroupOf (H.map M.subtype)) :=
  QuotientGroup.congr (K.subgroupOf H) ((K.map M.subtype).subgroupOf (H.map M.subtype))
    (H.equivMapOfInjective M.subtype M.subtype_injective)
    (map_equivMapOfInjective_subgroupOf K H)

/-- Evaluation of {name}`AddSubgroup.mapSubtypeSubquotientEquiv` on coset representatives. -/
@[simp]
theorem _root_.AddSubgroup.mapSubtypeSubquotientEquiv_mk {A : Type*} [AddGroup A]
    {M : AddSubgroup A} (K H : AddSubgroup M) [(K.addSubgroupOf H).Normal] (x : H) :
    AddSubgroup.mapSubtypeSubquotientEquiv K H (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (H.equivMapOfInjective M.subtype M.subtype_injective x) := by
  -- Mathlib's `QuotientGroup.congr_mk` is `rfl` and lacks `@[to_additive]`; `rw` unfolds our
  -- unexposed `mapSubtypeSubquotientEquiv` wrapper so `rfl` closes `QuotientAddGroup.congr`.
  rw [AddSubgroup.mapSubtypeSubquotientEquiv]
  rfl

/-- Evaluation of {name}`Subgroup.mapSubtypeSubquotientEquiv` on coset representatives. -/
@[to_additive existing (attr := simp)]
theorem mapSubtypeSubquotientEquiv_mk {M : Subgroup G} (K H : Subgroup M)
    [(K.subgroupOf H).Normal] (x : H) :
    mapSubtypeSubquotientEquiv K H (QuotientGroup.mk x) =
      QuotientGroup.mk (H.equivMapOfInjective M.subtype M.subtype_injective x) :=
  QuotientGroup.congr_mk _ _ _ _ x

/-- For $`H = \top` and $`K = \bot`, the subquotient {lean}`H ⧸ K.subgroupOf H` is canonically
isomorphic to {lean}`G`. -/
@[to_additive /-- For $`H = \top` and $`K = \bot`, the additive subquotient
{lean}`H ⧸ K.addSubgroupOf H` is canonically isomorphic to {lean}`G`. -/]
noncomputable def subquotientEquivOfEqTopOfEqBot {H K : Subgroup G} [(K.subgroupOf H).Normal]
    (hH : H = ⊤) (hK : K = ⊥) : (H ⧸ K.subgroupOf H) ≃* G := by
  subst hH hK
  exact (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf (⊤ : Subgroup G))).trans
    ((QuotientGroup.quotientBot (G := ↥(⊤ : Subgroup G))).trans Subgroup.topEquiv)

/-- Evaluation of {name}`Subgroup.subquotientEquivOfEqTopOfEqBot` on coset representatives. -/
@[to_additive (attr := simp) /-- Evaluation of {name}`AddSubgroup.subquotientEquivOfEqTopOfEqBot` on
coset representatives. -/]
theorem subquotientEquivOfEqTopOfEqBot_mk {H K : Subgroup G} [(K.subgroupOf H).Normal]
    (hH : H = ⊤) (hK : K = ⊥) (x : H) :
    subquotientEquivOfEqTopOfEqBot hH hK (QuotientGroup.mk x) = (x : G) := by
  subst hH hK
  simp only [subquotientEquivOfEqTopOfEqBot, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, Subgroup.topEquiv_apply,
    ← QuotientGroup.quotientBot_symm_apply, MulEquiv.apply_symm_apply]

/-- If $`K = N \sqcup \operatorname{closure}(S)` with {lean}`N` normal in {lean}`K`, then the
classes of the elements of {lean}`S` generate the quotient {lean}`K ⧸ N.subgroupOf K`. -/
@[to_additive
  /-- If `K = N ⊔ closure S` with `N` normal in `K`, then the classes of the elements of `S`
  generate the quotient `K ⧸ N.addSubgroupOf K`. -/]
theorem closure_image_mk_eq_top_of_eq_sup_closure (K : Subgroup G) {N : Subgroup G}
    [(N.subgroupOf K).Normal] {S : Set K} (hgen : K = N ⊔ closure (Subtype.val '' S)) :
    closure (QuotientGroup.mk '' S : Set (K ⧸ N.subgroupOf K)) = ⊤ := by
  have htop : N.subgroupOf K ⊔ closure S = ⊤ := by
    apply map_injective K.subtype_injective
    rw [map_sup, MonoidHom.map_closure, coe_subtype,
      map_subgroupOf_eq_of_le (le_sup_left.trans_eq hgen.symm), ← MonoidHom.range_eq_map,
      range_subtype]
    exact hgen.symm
  rw [← QuotientGroup.coe_mk', ← MonoidHom.map_closure]
  exact QuotientGroup.map_mk'_eq_top.mpr htop

end Subgroup
