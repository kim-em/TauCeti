/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.CategoryTheory.Action.Cartesian
public import TauCeti.CategoryTheory.Galois.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# The monodromy equivalence for finite étale covers of a connected scheme

Let $`S` be a connected scheme and $`x : \operatorname{Spec} \Omega \longrightarrow S` a geometric
point, with $`\Omega` separably closed. Finite étale $`S`-schemes form a Galois category with fibre
functor {name}`TauCeti.FiniteEtaleScheme.fiber` at $`x`
({module}`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category`), so Mathlib's
{name}`CategoryTheory.PreGaloisCategory.functorToContAction` is an equivalence from finite étale
$`S`-schemes to finite sets with a continuous action of the étale fundamental group
$`\pi_1(S, x) = \operatorname{Aut}(\operatorname{fiber}(x))`. This file names that equivalence
({forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalence`) and develops the parts of the monodromy
correspondence that live on the side of covers (SGA 1, Exposé V, §§4–7):

* For any profinite group $`G` with
  {name (full := CategoryTheory.PreGaloisCategory.IsFundamentalGroup)}`PreGaloisCategory.IsFundamentalGroup`
  for $`\operatorname{fiber}(x)` and $`G`, such as a Galois group or a chosen small model of
  $`\pi_1(S, x)`, the same correspondence lands in finite continuous $`G`-sets, with $`G` acting on
  each geometric fibre through its given action. This is the general
  {name}`CategoryTheory.PreGaloisCategory.functorToContActionEquivOfIsFundamentalGroup` applied to
  the fibre functor $`\operatorname{fiber}(x)`: it restricts along the isomorphism of topological
  groups $`G \simeq_{t*} \operatorname{Aut}(\operatorname{fiber}(x))` of
  {name}`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`, and its simp lemmas apply
  directly.
* Both categories are cartesian monoidal and the equivalence preserves finite products, so it
  carries group objects to group objects. Finite étale group schemes over $`S` therefore correspond
  to finite groups with a continuous action of $`\pi_1(S, x)` by automorphisms
  ({forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalenceGrp`), and finite étale commutative group
  schemes to finite continuous $`\pi_1(S, x)`-modules
  ({forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalenceCommGrp`). This is the lisse monodromy
  correspondence for $`\mathbb{Z}`-coefficients on the side of the representing covers. The
  construction follows the field case,
  {name (scope := "TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic")}`TauCeti.FiniteEtaleScheme.galoisEquivalenceGrp`
  and
  {name (scope := "TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic")}`TauCeti.FiniteEtaleScheme.galoisEquivalenceCommGrp`
  in {module -checked}`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic`, applying Mathlib's
  {name}`CategoryTheory.Equivalence.mapGrp` and {name}`CategoryTheory.Equivalence.mapCommGrp`.
* An étale path $`\gamma : \operatorname{fiber}(x) \cong \operatorname{fiber}(y)` changes the base
  point: the monodromy functor at $`y`, restricted along conjugation by $`\gamma`
  ({name}`CategoryTheory.Iso.continuousConjAut`), is isomorphic to the monodromy functor at $`x`,
  with components the bijections $`\gamma_X` of geometric fibres. This is the general
  $`\operatorname{functorToContActionIso}(\gamma)` for fibre functors, since
  the functor of {forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalence` at $`x` is
  $`\operatorname{functorToContAction}(\operatorname{fiber}(x))`
  ({forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalence_functor`).

For the field case, with $`\operatorname{Gal}(\Omega/K)` in place of $`\pi_1`, see
{name (scope := "TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic")}`TauCeti.FiniteEtaleScheme.galoisEquivalence`.
There $`\operatorname{Gal}(\Omega/K)` is a fundamental group of the fibre functor
({name (scope := "TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup")}`TauCeti.FiniteEtaleScheme.instIsFundamentalGroupFiber`),
so
{name (full := CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv)}`toAutContinuousMulEquiv`
identifies it with $`\pi_1(\operatorname{Spec} K, x)`.

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalence` at $`x`:
  $`\operatorname{FiniteEtaleScheme}(S) \simeq \operatorname{ContAction}(\operatorname{FintypeCat}, \operatorname{Aut}(\operatorname{fiber}(x)))`
  for connected $`S`.
* {forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalenceGrp` at $`x` and
  {forward}`TauCeti.FiniteEtaleScheme.monodromyEquivalenceCommGrp` at $`x`: the induced equivalences
  of group objects and of commutative group objects.

## References

* A. Grothendieck, _SGA 1_, Exposé V, §§4–7.
* H. W. Lenstra, _Galois theory for schemes_, Section 3.
* The Stacks Project, Section 58.6 (tag 0BND), _Fundamental groups of schemes_.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} [ConnectedSpace S] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- *The monodromy equivalence.* For a connected scheme {lean}`S` and a geometric point
$`x : \operatorname{Spec} \Omega \longrightarrow S`, finite étale {lean}`S`-schemes are equivalent
to finite sets with a continuous action of the étale fundamental group {lean}`Aut (fiber x)`. A
cover $`X` goes to its geometric fibre at {lean}`x`, on which {lean}`Aut (fiber x)` acts by
evaluation. -/
@[expose] noncomputable def monodromyEquivalence (x : Spec (.of Ω) ⟶ S) :
    FiniteEtaleScheme S ≌ ContAction FintypeCat.{u} (Aut (fiber x)) :=
  (functorToContAction (fiber x)).asEquivalence

variable (x : Spec (.of Ω) ⟶ S)

/-- The functor of {lean}`monodromyEquivalence x` is Mathlib's {name}`functorToContAction` for the
geometric fibre functor at {lean}`x`, so general facts about {name}`functorToContAction` (such as
the change of base point {name}`CategoryTheory.Iso.functorToContActionIso`) apply to it. -/
theorem monodromyEquivalence_functor :
    (monodromyEquivalence x).functor = functorToContAction (fiber x) :=
  (rfl)

/-- The finite continuous {lean}`Aut (fiber x)`-set attached to a finite étale {lean}`S`-scheme
{lean}`X` has underlying finite set the geometric fibre of {lean}`X` at {lean}`x`. -/
@[simp]
theorem monodromyEquivalence_functor_obj_obj_V (X : FiniteEtaleScheme S) :
    ((monodromyEquivalence x).functor.obj X).obj.V = (fiber x).obj X :=
  (rfl)

/-- An automorphism {lean}`σ` of the fibre functor acts on the geometric fibre of {lean}`X` by its
component at {lean}`X`. -/
@[simp]
theorem monodromyEquivalence_functor_obj_obj_ρ_apply (X : FiniteEtaleScheme S)
    (σ : Aut (fiber x)) (a : (fiber x).obj X) :
    (((monodromyEquivalence x).functor.obj X).obj.ρ σ).asHom a = σ.asIso.hom.app X a :=
  (rfl)

/-- On a morphism of covers, the functor of {lean}`monodromyEquivalence x` is the induced map of
geometric fibres. -/
@[simp]
theorem monodromyEquivalence_functor_map_hom_hom {X Y : FiniteEtaleScheme S} (f : X ⟶ Y) :
    ((monodromyEquivalence x).functor.map f).hom.hom = (fiber x).map f :=
  (rfl)

section GroupObjects

/-- The functor of {lean}`monodromyEquivalence x` is braided, hence monoidal, for the cartesian
monoidal structures, as it preserves finite products. -/
noncomputable instance instBraidedFunctorMonodromyEquivalence :
    (monodromyEquivalence x).functor.Braided :=
  .ofChosenFiniteProducts _

/-- The inverse of {lean}`monodromyEquivalence x` is braided, hence monoidal, for the cartesian
monoidal structures, as it preserves finite products. -/
noncomputable instance instBraidedInverseMonodromyEquivalence :
    (monodromyEquivalence x).inverse.Braided :=
  .ofChosenFiniteProducts _

/-- *Finite étale group schemes over a connected scheme are finite $`\pi_1`-groups.* Group objects
in finite étale {lean}`S`-schemes are equivalent to group objects in finite continuous
{lean}`Aut (fiber x)`-sets, that is, to finite groups on which the étale fundamental group acts
continuously by group automorphisms. -/
noncomputable def monodromyEquivalenceGrp :
    Grp (FiniteEtaleScheme S) ≌ Grp (ContAction FintypeCat.{u} (Aut (fiber x))) :=
  (monodromyEquivalence x).mapGrp

/-- On underlying objects, {lean}`monodromyEquivalenceGrp x` is {lean}`monodromyEquivalence x`. -/
@[simp]
theorem monodromyEquivalenceGrp_functor_comp_forget :
    (monodromyEquivalenceGrp x).functor ⋙ Grp.forget _ =
      Grp.forget _ ⋙ (monodromyEquivalence x).functor :=
  (rfl)

/-- On underlying objects, the inverse of {lean}`monodromyEquivalenceGrp x` is the inverse of
{lean}`monodromyEquivalence x`. -/
@[simp]
theorem monodromyEquivalenceGrp_inverse_comp_forget :
    (monodromyEquivalenceGrp x).inverse ⋙ Grp.forget _ =
      Grp.forget _ ⋙ (monodromyEquivalence x).inverse :=
  (rfl)

/-- *Finite étale commutative group schemes over a connected scheme are finite $`\pi_1`-modules.*
Commutative group objects in finite étale {lean}`S`-schemes are equivalent to commutative group
objects in finite continuous {lean}`Aut (fiber x)`-sets, that is, to finite abelian groups with a
continuous action of the étale fundamental group by automorphisms. -/
noncomputable def monodromyEquivalenceCommGrp :
    CommGrp (FiniteEtaleScheme S) ≌ CommGrp (ContAction FintypeCat.{u} (Aut (fiber x))) :=
  (monodromyEquivalence x).mapCommGrp

/-- On underlying objects, {lean}`monodromyEquivalenceCommGrp x` is {lean}`monodromyEquivalence x`.
-/
@[simp]
theorem monodromyEquivalenceCommGrp_functor_comp_forget :
    (monodromyEquivalenceCommGrp x).functor ⋙ CommGrp.forget _ =
      CommGrp.forget _ ⋙ (monodromyEquivalence x).functor :=
  (rfl)

/-- On underlying objects, the inverse of {lean}`monodromyEquivalenceCommGrp x` is the inverse of
{lean}`monodromyEquivalence x`. -/
@[simp]
theorem monodromyEquivalenceCommGrp_inverse_comp_forget :
    (monodromyEquivalenceCommGrp x).inverse ⋙ CommGrp.forget _ =
      CommGrp.forget _ ⋙ (monodromyEquivalence x).inverse :=
  (rfl)

end GroupObjects

end TauCeti.FiniteEtaleScheme
