/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The functor of crossed cocycles with values in a group-valued functor

Let $`P` be a functor from a category $`C` to groups, and let a monoid $`\Gamma` act on each group
$`P(X)` by automorphisms $`\varphi_X`, a monoid homomorphism from $`\Gamma` to {name}`MulAut` of
$`P(X)`, compatibly with the maps of $`P`: $`P(f) (\varphi_X \gamma n) = \varphi_Y \gamma (P(f) n)`
for $`f : X \longrightarrow Y`. Then $`X \mapsto \operatorname{CrossedCocycle}(\varphi_X)` is a
functor from $`C` to types, acting on a morphism $`f` by change of coefficients along $`P(f)`. For
$`C` a category of algebras and $`P` the points of an affine group, this is the functor of points of
the scheme of crossed cocycles.

Restriction along a monoid homomorphism $`\eta` from $`\Delta` to $`\Gamma` is a natural
transformation to the functor of crossed cocycles for the pulled-back actions
$`\varphi_X \circ \eta`, with its value on a cocycle as a simp lemma.

## Main definitions

* {forward}`TauCeti.crossedCocycleFunctor`: the functor
  $`X \mapsto \operatorname{CrossedCocycle}(\varphi X)`.
* {forward}`TauCeti.crossedCocycleFunctorComap`: restriction along $`\eta` from $`\Delta` to
  $`\Gamma`, as a natural transformation.

## Main results

* {forward}`TauCeti.crossedCocycleFunctor_obj`: the value of the functor at $`X` is the type of
  crossed cocycles for $`\varphi X`.
* {forward}`TauCeti.crossedCocycleFunctor_map_eq_map`: a morphism $`f` acts by the change of
  coefficients along $`P(f)`.
* {forward}`TauCeti.crossedCocycleFunctorComap_app_apply`: the restriction at $`X` sends $`c` to
  the restriction of $`c` along $`\eta`.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), §VIII.1 and §VIII.3.
-/

public section

open CategoryTheory

universe v u u₁ w

namespace TauCeti

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Monoid Γ] (P : C ⥤ _root_.GrpCat.{u₁})
  (φ : ∀ X, Γ →* MulAut (P.obj X))
  (hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X),
    P.map f (φ X γ n) = φ Y γ (P.map f n))

/-- The functor $`X \mapsto \operatorname{CrossedCocycle}(\varphi X)` of crossed cocycles with
values in {lean}`P`, for actions $`\varphi X` of {lean}`Γ` compatible with the maps of {lean}`P`. A
morphism $`f` acts by change of coefficients along $`P(f)`. -/
-- The objects must unfold, so that they are seen as types of crossed cocycles.
@[expose] def crossedCocycleFunctor : C ⥤ Type (max w u₁) where
  obj X := CrossedCocycle (φ X)
  map f := ↾fun c ↦ c.map (P.map f).hom (hφ f)
  map_id X := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
      -- As in `map_comp`, the `have` states the goal without the `↾` wrapper.
      have h : c.map (P.map (𝟙 X)).hom (hφ (𝟙 X)) γ = c γ := by simp
      exact h
  map_comp {X Y Z} f g := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
      -- The goal is about `(crossedCocycleFunctor ..).map` applied through the `↾` wrapper. The
      -- `have` states it with `CrossedCocycle.map`, to which `exact` is defeq, so that `simp`
      -- can use `map_map` and `P.map_comp`.
      have h : (c.map (P.map (f ≫ g)).hom (hφ (f ≫ g))) γ =
          ((c.map (P.map f).hom (hφ f)).map (P.map g).hom (hφ g)) γ := by
        simp [P.map_comp]
      exact h

/-- The value of the functor of crossed cocycles at {lean}`X` is the type of crossed cocycles for
{lean}`φ X`. -/
lemma crossedCocycleFunctor_obj (X : C) :
    (crossedCocycleFunctor P φ hφ).obj X = CrossedCocycle (φ X) :=
  (rfl)

/-- A morphism {lean}`f` acts on crossed cocycles by change of coefficients along $`P(f)`. -/
@[simp]
lemma crossedCocycleFunctor_map_eq_map {X Y : C} (f : X ⟶ Y) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctor P φ hφ).map f c = c.map (P.map f).hom (hφ f) :=
  (rfl)

section Comap

variable {Δ : Type w} [Monoid Δ] (η : Δ →* Γ)

/-- Restriction of crossed cocycles along {lean}`η : Δ →* Γ`, as a natural transformation from the
functor for {lean}`φ` to the functor for the pulled-back actions $`\varphi X \circ \eta`. -/
def crossedCocycleFunctorComap :
    crossedCocycleFunctor P φ hφ ⟶
      crossedCocycleFunctor P (fun X ↦ (φ X).comp η) (fun ⦃_ _⦄ f δ n ↦ hφ f (η δ) n) where
  app _ := ↾fun c ↦ c.comap η
  -- The goal is defeq to `CrossedCocycle.comap_map`, through the `↾` wrapper of the hom.
  naturality X _ f := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.comap_map c η (P.map f).hom (hφ f)

/-- Restriction along {lean}`η` sends {lean}`c` to {lean}`c.comap η`. -/
@[simp]
lemma crossedCocycleFunctorComap_app_apply (X : C) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctorComap P φ hφ η).app X c = c.comap η :=
  (rfl)

end Comap

end TauCeti
