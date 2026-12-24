/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Equivalence
public import TauCeti.CategoryTheory.Galois.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# The equivalence with finite continuous $`G`-sets for a fundamental group $`G`

For a fibre functor $`F` on a Galois category $`C`, Mathlib's
{name}`CategoryTheory.PreGaloisCategory.functorToContAction` applied to $`F` is an equivalence from
$`C` to finite sets with a continuous action of the fundamental group $`\operatorname{Aut} F`; it
sends $`X` to the fibre $`F(X)`, on which $`\operatorname{Aut} F` acts by evaluation. For any
fundamental group $`G` of $`F` ({name}`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`), such
as a Galois group, restricting along the isomorphism of topological groups
$`G \simeq_{\mathrm{t}*} \operatorname{Aut} F`
({name}`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`) gives an equivalence of $`C` with
finite continuous $`G`-sets in which $`G` acts on each fibre through its given action
({forward}`CategoryTheory.PreGaloisCategory.functorToContActionEquivOfIsFundamentalGroup`). This
file also compares the functors $`\operatorname{functorToContAction}(F)` for two fibre functors,
that is, for two base points.

A natural isomorphism $`\gamma : F \cong F'` (a path between the base points) identifies
$`\operatorname{Aut} F` with $`\operatorname{Aut} F'` by conjugation
({name}`CategoryTheory.Iso.continuousConjAut`), and the bijections $`\gamma_X : F(X) \cong F'(X)`
are equivariant for this identification. So $`\operatorname{functorToContAction}(F)` is isomorphic
to $`\operatorname{functorToContAction}(F')` followed by restriction along
$`\operatorname{continuousConjAut}(\gamma)` ({forward}`CategoryTheory.Iso.functorToContActionIso`).
Since any two fibre functors are isomorphic, the equivalence does not depend on the base point up to
this conjugation. The construction uses neither the Galois category nor the fibre functor axioms, so
it is stated for arbitrary functors $`F, F'` from $`C` to {name}`FintypeCat`.

## Main definitions

* {forward}`CategoryTheory.PreGaloisCategory.functorToContActionEquivOfIsFundamentalGroup` applied
  to $`F` and $`G`: the equivalence
  $`C \simeq \operatorname{ContAction}(\operatorname{FintypeCat}, G)` for a fundamental group $`G`
  of $`F`.
* {forward}`CategoryTheory.Iso.functorToContActionIso` applied to $`\gamma : F \cong F'`: the
  natural isomorphism
  $`\operatorname{functorToContAction}(F) \cong \operatorname{functorToContAction}(F') \ggg \operatorname{ContAction.res}(\operatorname{continuousConjAut}(\gamma))`,
  with components $`\gamma_X`.

## References

* A. Grothendieck, _SGA 1_, Exposé V, §5.
* The Stacks Project, Section 58.3 (tag 0BMQ), _Galois categories_.
-/

public section

open CategoryTheory PreGaloisCategory FintypeCatDiscrete

universe u₁ u₂ w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F] (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [∀ X, MulAction G (F.obj X)] [IsFundamentalGroup F G]

/-- *The equivalence with finite continuous {lean}`G`-sets.* For a fibre functor {lean}`F` on a
Galois category {lean}`C` and a fundamental group {lean}`G` of {lean}`F`, {lean}`C` is equivalent to
finite sets with a continuous action of {lean}`G`. It is {lean}`functorToContAction F` followed by
restriction along {lean}`toAutContinuousMulEquiv F G : G ≃ₜ* Aut F`, so it sends $`X` to the fibre
$`F(X)`, on which {lean}`G` acts through its given action. -/
@[expose] noncomputable def functorToContActionEquivOfIsFundamentalGroup :
    C ≌ ContAction FintypeCat.{w} G :=
  (functorToContAction F).asEquivalence.trans (ContAction.resEquiv _ (toAutContinuousMulEquiv F G))

/-- In {lean}`functorToContActionEquivOfIsFundamentalGroup F G`, the finite {lean}`G`-set attached
to {lean}`X` has underlying set the fibre {lean}`F.obj X`. -/
@[simp]
theorem functorToContActionEquivOfIsFundamentalGroup_functor_obj_obj_V (X : C) :
    ((functorToContActionEquivOfIsFundamentalGroup F G).functor.obj X).obj.V = F.obj X :=
  (rfl)

variable {G} in
/-- In {lean}`functorToContActionEquivOfIsFundamentalGroup F G`, an element {lean}`g` of {lean}`G`
acts on the fibre {lean}`F.obj X` by its given action. -/
@[simp]
theorem functorToContActionEquivOfIsFundamentalGroup_functor_obj_obj_ρ_apply (X : C) (g : G)
    (a : F.obj X) :
    (((functorToContActionEquivOfIsFundamentalGroup F G).functor.obj X).obj.ρ g).asHom a = g • a :=
  -- `g` acts through `σ = toAutContinuousMulEquiv F G g` by its component at `X`, and `σ` is
  -- `toAut F G g`.
  (congrArg (fun σ : Aut F ↦ σ.asIso.hom.app X a) (toAutContinuousMulEquiv_apply F g)).trans
    (toAut_hom_app_apply _ g a)

/-- On a morphism {lean}`f`, the functor of {lean}`functorToContActionEquivOfIsFundamentalGroup F G`
is the induced map {lean}`F.map f` of fibres. -/
@[simp]
theorem functorToContActionEquivOfIsFundamentalGroup_functor_map_hom_hom {X Y : C} (f : X ⟶ Y) :
    ((functorToContActionEquivOfIsFundamentalGroup F G).functor.map f).hom.hom = F.map f :=
  (rfl)

end CategoryTheory.PreGaloisCategory

namespace CategoryTheory.Iso

variable {C : Type u₁} [Category.{u₂} C] {F F' : C ⥤ FintypeCat.{w}}

/-- *Change of base point.* A natural isomorphism $`\gamma : F \cong F'` of functors to finite sets,
such as a path between two fibre functors, identifies {lean}`functorToContAction F` with
{lean}`functorToContAction F'` followed by restriction along conjugation by {lean}`γ`,
{lean}`Aut F ≃ₜ* Aut F'`. The component at $`X` is the bijection $`\gamma_X` of fibres, which is
equivariant because $`\operatorname{conjAut}(\gamma, \sigma)` has component
$`\gamma_X^{-1} \gg \sigma_X \gg \gamma_X` at $`X`. -/
noncomputable def functorToContActionIso (γ : F ≅ F') :
    functorToContAction F ≅
      functorToContAction F' ⋙ ContAction.res _ γ.continuousConjAut.toContinuousMonoidHom :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _ (Action.mkIso (γ.app X) fun σ ↦ by
      -- Mathlib's `functorToAction` has no lemma for the action of `σ` on a fibre, which is
      -- `σ.asIso.hom.app X` by definition; `ContAction.res` acts through `γ.continuousConjAut`.
      change σ.asIso.hom.app X ≫ γ.hom.app X =
        γ.hom.app X ≫ (γ.continuousConjAut σ).asIso.hom.app X
      simp [conjAut_apply]))
    fun f ↦ by
      ext : 2
      exact γ.hom.naturality f

/-- The component of {lean}`γ.functorToContActionIso` at {lean}`X` is {lean}`γ.app X` on the fibres.
-/
@[simp]
lemma functorToContActionIso_hom_app_hom_hom (γ : F ≅ F') (X : C) :
    (γ.functorToContActionIso.hom.app X).hom.hom = γ.hom.app X :=
  (rfl)

/-- The inverse component of {lean}`γ.functorToContActionIso` at {lean}`X` is {lean}`γ.inv.app X` on
the fibres. -/
@[simp]
lemma functorToContActionIso_inv_app_hom_hom (γ : F ≅ F') (X : C) :
    (γ.functorToContActionIso.inv.app X).hom.hom = γ.inv.app X :=
  (rfl)

end CategoryTheory.Iso
