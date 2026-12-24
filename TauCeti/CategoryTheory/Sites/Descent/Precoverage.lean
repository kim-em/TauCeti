/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import scripts.DocRoles

set_option doc.verso true

/-!
# Characterization of (pre)stacks for a small precoverage

Let $`F : \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \to \mathbf{Cat}` be a pseudofunctor and
$`J` : {name}`CategoryTheory.Precoverage` $`C` a $`t`-small precoverage
({name}`CategoryTheory.Precoverage.Small` at universe $`t` for $`J`) satisfying
{name}`CategoryTheory.Precoverage.HasPullbacks` for $`J` and
{name}`CategoryTheory.Precoverage.IsStableUnderBaseChange` for $`J`. This file proves that to show
$`F` is a prestack (resp. a stack) for {name}`CategoryTheory.Precoverage.toGrothendieck` of $`J`, it
suffices to check {name}`CategoryTheory.Pseudofunctor.IsPrestackFor` for $`F` and the presieve
{name}`CategoryTheory.PreZeroHypercover.presieve₀` of $`E` (resp.
{name}`CategoryTheory.Pseudofunctor.IsStackFor` for $`F` and the presieve
{name}`CategoryTheory.PreZeroHypercover.presieve₀` of $`E`) on $`t`-small $`0`-hypercovers $`E` of
$`J`.

These are the prestack and stack versions of Christian Merten's sheaf criterion
{name (full := CategoryTheory.Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small)}`Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small`
({module}`Mathlib.CategoryTheory.Sites.Coverage`), and refine Joël Riou's
{name (full := CategoryTheory.Pseudofunctor.IsPrestack.of_precoverage)}`IsPrestack.of_precoverage`
and {name (full := CategoryTheory.Pseudofunctor.IsStack.of_precoverage)}`IsStack.of_precoverage`
({module}`Mathlib.CategoryTheory.Sites.Descent.Precoverage`) both to $`t`-small $`0`-hypercovers and
by dropping the {name}`CategoryTheory.Limits.HasPullbacks` on $`C`,
{name}`CategoryTheory.Precoverage.HasIsos` on $`J`, and
{name}`CategoryTheory.Precoverage.IsStableUnderComposition` on $`J` assumptions.

## Main results

* {forward}`CategoryTheory.Pseudofunctor.IsPrestack.of_precoverage_of_small`: for a $`t`-small
  precoverage $`J` with {name}`CategoryTheory.Precoverage.HasPullbacks` for $`J` and
  {name}`CategoryTheory.Precoverage.IsStableUnderBaseChange` for $`J`, checking
  {name}`CategoryTheory.Pseudofunctor.IsPrestackFor` for $`F` and the presieve
  {name}`CategoryTheory.PreZeroHypercover.presieve₀` of $`E` on $`t`-small $`0`-hypercovers $`E` of
  $`J` implies {name}`CategoryTheory.Pseudofunctor.IsPrestack` for $`F` and
  {name}`CategoryTheory.Precoverage.toGrothendieck` of $`J`.
* {forward}`CategoryTheory.Pseudofunctor.IsStack.of_precoverage_of_small`: for a $`t`-small
  precoverage $`J` with {name}`CategoryTheory.Precoverage.HasPullbacks` for $`J` and
  {name}`CategoryTheory.Precoverage.IsStableUnderBaseChange` for $`J`, checking
  {name}`CategoryTheory.Pseudofunctor.IsStackFor` for $`F` and the presieve
  {name}`CategoryTheory.PreZeroHypercover.presieve₀` of $`E` on $`t`-small $`0`-hypercovers $`E` of
  $`J` implies {name}`CategoryTheory.Pseudofunctor.IsStack` for $`F` and
  {name}`CategoryTheory.Precoverage.toGrothendieck` of $`J`.

## References

* Christian Merten,
  {name (full := CategoryTheory.Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small)}`Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small`
  in {module}`Mathlib.CategoryTheory.Sites.Coverage`.
* Joël Riou,
  {name (full := CategoryTheory.Pseudofunctor.IsPrestack.of_precoverage)}`IsPrestack.of_precoverage`
  and {name (full := CategoryTheory.Pseudofunctor.IsStack.of_precoverage)}`IsStack.of_precoverage`
  in {module}`Mathlib.CategoryTheory.Sites.Descent.Precoverage`.
* The Stacks Project, Section 8.4, _Stacks_, Tag 026F.
-/

public section

universe t v' v u' u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- If {lean}`J` is a $`t`-small precoverage satisfying {lean}`J.HasPullbacks` and
{lean}`J.IsStableUnderBaseChange`, then to show that {lean}`F` is a prestack for
{lean}`J.toGrothendieck` it suffices to check {name}`CategoryTheory.Pseudofunctor.IsPrestackFor` for
$`F` and the presieve {name}`CategoryTheory.PreZeroHypercover.presieve₀` of $`E` on $`t`-small
$`0`-hypercovers $`E` of {lean}`J`. -/
theorem IsPrestack.of_precoverage_of_small {J : Precoverage C}
    [J.HasPullbacks] [J.IsStableUnderBaseChange] [Precoverage.Small.{t} J]
    (hF : ∀ (X : C) (E : Precoverage.ZeroHypercover.{t} J X), F.IsPrestackFor E.presieve₀) :
    F.IsPrestack J.toGrothendieck where
  isSheaf {S} M N := by
    rw [isSheaf_iff_isSheaf_of_type, over_toGrothendieck_eq_toGrothendieck_comap_forget,
      Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{t}]
    intro X E
    rw [Presieve.isSheafFor_iff_generate]
    refine IsPrestackFor.isSheafFor' X ?_ M N
    rw [PreZeroHypercover.presieve₀, ← Sieve.ofArrows, Sieve.overEquiv_ofArrows,
      Sieve.ofArrows, IsPrestackFor_generate_iff]
    exact hF X.left (E.map (Over.forget S) le_rfl)

/-- If {lean}`J` is a $`t`-small precoverage satisfying {lean}`J.HasPullbacks` and
{lean}`J.IsStableUnderBaseChange`, then to show that {lean}`F` is a stack for
{lean}`J.toGrothendieck` it suffices to check {name}`CategoryTheory.Pseudofunctor.IsStackFor` for
$`F` and the presieve {name}`CategoryTheory.PreZeroHypercover.presieve₀` of $`E` on $`t`-small
$`0`-hypercovers $`E` of {lean}`J`. -/
theorem IsStack.of_precoverage_of_small {J : Precoverage C}
    [J.HasPullbacks] [J.IsStableUnderBaseChange] [Precoverage.Small.{t} J]
    (hF : ∀ (X : C) (E : Precoverage.ZeroHypercover.{t} J X), F.IsStackFor E.presieve₀) :
    F.IsStack J.toGrothendieck := by
  have : F.IsPrestack J.toGrothendieck :=
    IsPrestack.of_precoverage_of_small fun X E ↦ (hF X E).isPrestackFor
  refine .of_isStackFor fun X R hR ↦ ?_
  rw [← Precoverage.toGrothendieck_toCoverage, Coverage.mem_toGrothendieck] at hR
  induction hR with
  | of X S hS =>
    obtain ⟨E₀, rfl⟩ := S.exists_eq_preZeroHypercover
    let E : Precoverage.ZeroHypercover J X := ⟨E₀, hS⟩
    let E' := E.restrictIndexOfSmall.{t}
    rw [IsStackFor_generate_iff]
    exact (hF X E').of_le F (Precoverage.generate_mem_toGrothendieck E'.mem₀) (by simp [E, E'])
  | top X =>
    exact F.isStackFor_top X
  | transitive X R S hR hS ihR ihS =>
    have hR' : R ∈ J.toGrothendieck X := by
      rwa [← Precoverage.toGrothendieck_toCoverage, Coverage.mem_toGrothendieck]
    have hS' : S ∈ J.toGrothendieck X := by
      rw [← Precoverage.toGrothendieck_toCoverage, Coverage.mem_toGrothendieck]
      exact .transitive X R S hR hS
    refine IsStackFor.of_pullback' (J := J.toGrothendieck) hS'
      (v := fun g : R.arrows.category ↦ g.obj.hom)
      (by rwa [Sieve.ofArrows_category]) (by rwa [Presieve.ofArrows_category])
      fun g ↦ ihS g.property

end CategoryTheory.Pseudofunctor
