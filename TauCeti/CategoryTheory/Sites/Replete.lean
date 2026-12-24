/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Replete
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.CoversTop
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Repleteness of sheaf categories and descent along site covers

Let $`J` be a Grothendieck topology on $`C`. This file connects repleteness of sheaf categories with
coefficient change and with covers of the base site:

* {forward}`TauCeti.isReplete_sheaf` and {forward}`TauCeti.countableAB4Star_sheaf`: if the topos
  $`\operatorname{Sheaf}(J, \operatorname{Type} w)` is replete and $`A` is a concrete category whose
  forgetful functor preserves sequential limits (under the standard hypotheses identifying
  epimorphisms of $`A`-valued sheaves with locally surjective morphisms), then
  $`\operatorname{Sheaf}(J, A)` is replete and (when abelian) satisfies
  {name (full := CategoryTheory.CountableAB4Star)}`CountableAB4Star`.
* {forward}`TauCeti.isReplete_sheaf_types_of_coversTop` and
  {forward}`TauCeti.isReplete_sheaf_of_coversTop` (Bhatt–Scholze, Lemma 3.1.3): if $`X : I \to C`
  covers the terminal object for $`J` and every slice sheaf category, the category of
  {forward_lean}`Type w`-valued sheaves for the topology
  {name}`CategoryTheory.GrothendieckTopology.over` of $`J` at $`X(i)` (when $`J` admits
  sheafification of {forward_lean}`Type w`-valued presheaves) or the category of $`A`-valued
  sheaves for that topology (when $`A` is a concrete category with sequential limits such that each
  slice topology satisfies {name}`CategoryTheory.GrothendieckTopology.HasSheafCompose` for the
  forgetful functor {name}`CategoryTheory.forget` of $`A`, and the standard hypotheses identifying
  epimorphisms in $`\operatorname{Sheaf}(J, A)` with locally surjective morphisms) is replete, then
  $`\operatorname{Sheaf}(J, \operatorname{Type} w)` (respectively $`\operatorname{Sheaf}(J, A)`) is
  replete, by descending along the jointly faithful family of restriction functors
  {name}`CategoryTheory.GrothendieckTopology.overPullback` of $`J`.

Because {module}`TauCeti.CategoryTheory.Sites.EpiMono` registers that epimorphisms in
$`\operatorname{Sheaf}(J, \operatorname{Type} w)` are stable under base change
({name}`CategoryTheory.MorphismProperty.epimorphisms`,
{name}`CategoryTheory.MorphismProperty.IsStableUnderBaseChange`), categorical slice descent
({name (scope := "TauCeti.CategoryTheory.Comma.Over.Replete")}`TauCeti.IsReplete.of_over_epi` and
{name (scope := "TauCeti.CategoryTheory.Comma.Over.Replete")}`TauCeti.isReplete_over_iff` for
$`\operatorname{Over}(F)` inside $`\operatorname{Sheaf}(J, \operatorname{Type} w)`) also applies
directly without extra base-change hypotheses.

## References

* B. Bhatt and P. Scholze, _The pro-étale topology for schemes_, Astérisque 369 (2015),
  Lemma 3.1.3 and Proposition 3.1.9.
-/

public section

universe w v u

open CategoryTheory Limits

namespace TauCeti

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- *Sheaves on a replete topos form a replete category.* If the topos {lean}`Sheaf J (Type w)` is
replete, then so is the category of sheaves with values in a concrete category {lean}`A` whose
forgetful functor preserves sequential limits. -/
theorem isReplete_sheaf [IsReplete (Sheaf J (Type w))] (A : Type*) [Category* A]
    {FA : A → A → Type*} {CA : A → Type w} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory.{w} A FA] [J.HasSheafCompose (forget A)] [HasSheafify J A]
    [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A] [J.WEqualsLocallyBijective A]
    [Balanced (Sheaf J A)] [HasLimitsOfShape ℕᵒᵖ A] [PreservesLimitsOfShape ℕᵒᵖ (forget A)] :
    IsReplete (Sheaf J A) :=
  IsReplete.of_reflectsEpimorphisms (sheafCompose J (forget A))

/-- *Countable products of abelian sheaves on a replete topos are exact* (Bhatt–Scholze, Proposition
3.1.9). If the topos {lean}`Sheaf J (Type w)` is replete, then the abelian category of sheaves with
values in a concrete category {lean}`A` whose forgetful functor preserves sequential limits, such as
a category of modules, satisfies {name}`CountableAB4Star`. -/
theorem countableAB4Star_sheaf [IsReplete (Sheaf J (Type w))] (A : Type*) [Category* A]
    {FA : A → A → Type*} {CA : A → Type w} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory.{w} A FA] [J.HasSheafCompose (forget A)] [HasSheafify J A]
    [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A] [J.WEqualsLocallyBijective A]
    [HasLimitsOfShape ℕᵒᵖ A] [PreservesLimitsOfShape ℕᵒᵖ (forget A)] [Abelian (Sheaf J A)]
    [HasCountableProducts (Sheaf J A)] :
    CountableAB4Star (Sheaf J A) :=
  have := isReplete_sheaf J A
  inferInstance

variable {J} in
/-- *Repleteness of a topos is local on a site cover* (Bhatt–Scholze, Lemma 3.1.3). If {lean}`J`
admits sheafification of {lean}`Type w`-valued presheaves ({lean}`[HasSheafify J (Type w)]`),
$`X : I \to C` covers the terminal object for {lean}`J`, and every slice topos the category of
{lean}`Type w`-valued sheaves for the topology {name}`CategoryTheory.GrothendieckTopology.over` of
$`J` at $`X(i)` is replete, then {lean}`Sheaf J (Type w)` is replete. -/
theorem isReplete_sheaf_types_of_coversTop {I : Type*} {X : I → C} (hX : J.CoversTop X)
    [HasSheafify J (Type w)] [∀ i, IsReplete (Sheaf (J.over (X i)) (Type w))] :
    IsReplete (Sheaf J (Type w)) :=
  IsReplete.of_jointlyReflectEpimorphisms (hX.jointlyReflectEpimorphisms_overPullback (Type w))

variable {J} in
/-- *Repleteness of concrete-category-valued sheaves is local on a site cover.* If $`X : I \to C`
covers the terminal object for {lean}`J`, {lean}`A` is a concrete category with sequential limits
satisfying {lean}`[∀ i, (J.over (X i)).HasSheafCompose (forget A)]` together with the standard
hypotheses identifying epimorphisms in {lean}`Sheaf J A` with locally surjective morphisms
({lean}`[HasSheafify J A]`, {lean}`[J.HasSheafCompose (forget A)]`,
{lean}`[J.WEqualsLocallyBijective A]`,
{lean}`[ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A]`, and
{lean}`[Balanced (Sheaf J A)]`), and every slice sheaf category is replete
({lean}`[∀ i, IsReplete (Sheaf (J.over (X i)) A)]`), then {lean}`Sheaf J A` is replete. -/
theorem isReplete_sheaf_of_coversTop {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (A : Type*) [Category* A] {FA : A → A → Type*} {CA : A → Type w}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
    [HasLimitsOfShape ℕᵒᵖ A] [HasSheafify J A] [J.HasSheafCompose (forget A)]
    [∀ i, (J.over (X i)).HasSheafCompose (forget A)] [J.WEqualsLocallyBijective A]
    [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A] [Balanced (Sheaf J A)]
    [∀ i, IsReplete (Sheaf (J.over (X i)) A)] :
    IsReplete (Sheaf J A) :=
  IsReplete.of_jointlyReflectEpimorphisms (hX.jointlyReflectEpimorphisms_overPullback A)

end TauCeti
