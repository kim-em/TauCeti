/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.BalancedProduct.RightTranslation
public import TauCeti.CategoryTheory.Action.Basic
public import TauCeti.GroupTheory.GroupAction.Hom
public import Mathlib.CategoryTheory.Adjunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction of group actions is left adjoint to restriction

Let $`K` be a subgroup of a group $`G`. For a $`K`-set $`Z`, the balanced product $`G \times_K Z`
({name}`TauCeti.BalancedProduct` of $`Z` over $`K` acting on $`G` by right translation,
{name}`Subgroup.RightTranslation`), the quotient of $`G \times Z` by
$`(g, z) \sim (g h, h^{-1} \cdot z)`, is a $`G`-set with $`G` acting on the left factor,
$`k \cdot [g, z] = [k g, z]` ({name}`TauCeti.BalancedProduct.smul_mk_toRightTranslation`).

This file makes induction a functor from $`K`-sets to $`G`-sets, that is from the category
{name}`Action` of $`K` on types to the category {name}`Action` of $`G` on types
({forward}`TauCeti.BalancedProduct.indFunctor`), left adjoint to Mathlib's restriction
{name}`Action.res` along {name}`Subgroup.subtype`
({forward}`TauCeti.BalancedProduct.indResAdjunction`). The
hom-equivalence ({forward}`TauCeti.BalancedProduct.indResHomEquiv`) sends a map of $`G`-sets $`f`
out of $`G \times_K Z` to its restriction $`z \mapsto f [1, z]`, and a map of $`K`-sets $`\iota` to
$`[g, z] \mapsto g \cdot \iota z`. It is the universal property of the balanced product,
{name}`TauCeti.BalancedProduct.liftEquivRightTranslation`, read through the identifications of maps
of $`G`-sets and of maps into a restriction with equivariant maps
({name}`Action.homEquivMulActionHom`, {name}`Action.resHomEquiv`). Mathlib's
{name}`CategoryTheory.Adjunction.leftAdjointOfEquiv` and
{name}`CategoryTheory.Adjunction.adjunctionOfEquivLeft` assemble the functor and the adjunction from
it.

The unit is the inclusion $`z \mapsto [1, z]`
({forward}`TauCeti.BalancedProduct.indResAdjunction_unit_app_hom`) and the counit is the action map
$`[g, y] \mapsto g \cdot y` ({forward}`TauCeti.BalancedProduct.indResAdjunction_counit_app_hom_mk`).
That restriction has some left adjoint is already Mathlib's, by left Kan extension; the content here
is that the balanced product is that left adjoint.

## Main definitions

* {forward}`TauCeti.BalancedProduct.induced`: the induced $`G`-set $`G \times_K Z` of a $`K`-set
  $`Z`.
* {forward}`TauCeti.BalancedProduct.indResHomEquiv`: the hom-equivalence of the adjunction.
* {forward}`TauCeti.BalancedProduct.indFunctor`: induction, as a functor.
* {forward}`TauCeti.BalancedProduct.indResAdjunction`: *induction is left adjoint to restriction.*

## References

* G. E. Bredon, _Introduction to Compact Transformation Groups_, Academic Press, 1972,
  Section II.2 (twisted products $`G \times_K A`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti

namespace BalancedProduct

variable {G : Type u} [Group G] (K : Subgroup G)

/-! ### The induced $`G`-set -/

/-- The *induced {lean}`G`-set* $`G \times_K Z` of a {lean}`K`-set {lean}`Z`: the balanced product
{lean}`TauCeti.BalancedProduct K K.RightTranslation Z.V` with {lean}`G` acting on the left factor.
-/
-- Exposed so that the points of `induced K Z` are the classes `[g, z]` by definition: the
-- statements of `induced_ρ_mk` and of the apply lemmas below need it.
@[expose]
def induced (Z : Action (Type u) K) : Action (Type u) G :=
  Action.ofMulAction G (BalancedProduct K K.RightTranslation Z.V)

/-- {lean}`k` acts on the class $`[g, z]` of the induced {lean}`G`-set as $`[k g, z]`. -/
@[simp]
theorem induced_ρ_mk (Z : Action (Type u) K) (k g : G) (z : Z.V) :
    (induced K Z).ρ k (mk K (K.toRightTranslation g) z) = mk K (K.toRightTranslation (k * g)) z :=
  (rfl)

/-! ### The hom-equivalence -/

variable {K}

/-- *The hom-equivalence of induction and restriction*: maps of {lean}`G`-sets out of
$`G \times_K Z` are maps of {lean}`K`-sets into the restriction of {lean}`Y`, by restriction along
$`z \mapsto [1, z]`, with inverse $`\iota \mapsto ([g, z] \mapsto g \cdot \iota z)`. It is
{name}`TauCeti.BalancedProduct.liftEquivRightTranslation` read through
{name}`Action.homEquivMulActionHom` and {name}`Action.resHomEquiv`. -/
def indResHomEquiv (Z : Action (Type u) K) (Y : Action (Type u) G) :
    (induced K Z ⟶ Y) ≃ (Z ⟶ (Action.res (Type u) K.subtype).obj Y) :=
  Action.homEquivMulActionHom.trans
    ((liftEquivRightTranslation K Z.V Y.V).symm.trans
      ((MulActionHom.ofEqEquiv (Subgroup.coe_subtype K).symm).trans Action.resHomEquiv.symm))

variable {Z : Action (Type u) K} {Y : Action (Type u) G}

/-- The hom-equivalence restricts a map of {lean}`G`-sets along $`z \mapsto [1, z]`. -/
@[simp]
theorem indResHomEquiv_apply_hom (f : induced K Z ⟶ Y) (z : Z.V) :
    (indResHomEquiv Z Y f).hom z = f.hom (mk K (K.toRightTranslation 1) z) := by
  -- `erw` rather than `rw` or `simp`: the first equivalence of the composite has carrier
  -- `(induced K Z).V →[G] Y.V` and the second `BalancedProduct K K.RightTranslation Z.V →[G] Y.V`.
  -- These agree only after unfolding `induced` and Mathlib's `Action.ofMulAction`, so the
  -- composite is type-correct only up to that unfolding, and `Equiv.trans_apply` fails to rewrite
  -- under `rw` and `simp`.
  erw [indResHomEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Action.resHomEquiv_symm_apply_hom, MulActionHom.ofEqEquiv_apply,
    liftEquivRightTranslation_symm_apply_apply, Action.homEquivMulActionHom_apply,
    Action.Hom.toMulActionHom_apply]

/-- The inverse hom-equivalence sends a map of {lean}`K`-sets {lean}`ι` to
$`[g, z] \mapsto g \cdot \iota z`. -/
@[simp]
theorem indResHomEquiv_symm_apply_hom_mk (ι : Z ⟶ (Action.res (Type u) K.subtype).obj Y)
    (g : G) (z : Z.V) :
    ((indResHomEquiv Z Y).symm ι).hom (mk K (K.toRightTranslation g) z) = Y.ρ g (ι.hom z) := by
  -- A map of `G`-sets sends `[g, z] = g • [1, z]` to `g • f [1, z]`, and the restriction of
  -- `(indResHomEquiv Z Y).symm ι` along `z ↦ [1, z]` is `ι`.
  have h := congrArg (fun φ ↦ φ.hom z) ((indResHomEquiv Z Y).apply_symm_apply ι)
  simp only [indResHomEquiv_apply_hom] at h
  rw [← h]
  have hmk : (mk K (K.toRightTranslation g) z : (induced K Z).V) =
      (induced K Z).ρ g (mk K (K.toRightTranslation 1) z) := by
    rw [induced_ρ_mk, mul_one]
  exact (congrArg (fun x ↦ ((indResHomEquiv Z Y).symm ι).hom x) hmk).trans
    (Action.hom_comm_apply _ g _)

/-- The hom-equivalence is natural in the {lean}`G`-set. -/
theorem indResHomEquiv_naturality {Y' : Action (Type u) G} (g : Y ⟶ Y')
    (h : induced K Z ⟶ Y) :
    indResHomEquiv Z Y' (h ≫ g) =
      indResHomEquiv Z Y h ≫ (Action.res (Type u) K.subtype).map g :=
  Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun z ↦ by
    rw [indResHomEquiv_apply_hom, Action.comp_hom]
    -- Both sides are `g (h [1, z])`, composites of maps of types evaluating by definition.
    exact (congrArg (fun y ↦ g.hom y) (indResHomEquiv_apply_hom h z)).symm)

/-! ### The functor and the adjunction -/

variable (K) in
/-- *Induction of group actions*, as a functor from {lean}`K`-sets to {lean}`G`-sets: a
{lean}`K`-set $`Z` goes to $`G \times_K Z`, and a map of {lean}`K`-sets $`\varphi` to
$`[g, z] \mapsto [g, \varphi z]`. -/
-- Exposed so that the values of the functor are the induced `G`-sets by definition: the
-- statements of `indFunctor_obj` and the lemmas after it need it.
@[expose] def indFunctor : Action (Type u) K ⥤ Action (Type u) G :=
  Adjunction.leftAdjointOfEquiv (fun Z Y ↦ indResHomEquiv Z Y)
    fun _ _ _ g h ↦ indResHomEquiv_naturality g h

@[simp]
theorem indFunctor_obj (Z : Action (Type u) K) :
    (indFunctor K).obj Z = induced K Z :=
  (rfl)

/-- Induction sends a map of {lean}`K`-sets {lean}`φ` to $`[g, z] \mapsto [g, \varphi z]`. -/
@[simp]
theorem indFunctor_map_hom_mk {Z' : Action (Type u) K} (φ : Z ⟶ Z') (g : G) (z : Z.V) :
    ((indFunctor K).map φ).hom (mk K (K.toRightTranslation g) z) =
      mk K (K.toRightTranslation g) (φ.hom z) := by
  unfold indFunctor
  rw [Adjunction.leftAdjointOfEquiv_map]
  refine (indResHomEquiv_symm_apply_hom_mk _ g z).trans ?_
  -- The restriction of `φ` followed by the unit sends `z` to `[1, φ z]`
  -- (`indResHomEquiv_apply_hom`), on which `g` acts as `[g * 1, φ z]` (`induced_ρ_mk`).
  have h1 : (φ ≫ indResHomEquiv Z' (induced K Z') (𝟙 _)).hom z =
      mk K (K.toRightTranslation 1) (φ.hom z) := by
    rw [Action.comp_hom]
    exact indResHomEquiv_apply_hom (𝟙 _) (φ.hom z)
  refine (congrArg (fun y ↦ (induced K Z').ρ g y) h1).trans ?_
  rw [induced_ρ_mk, mul_one]

variable (K) in
/-- *Induction is left adjoint to restriction*: the balanced product functor is left adjoint to
Mathlib's restriction {lean}`Action.res (Type u) K.subtype`, with hom-equivalence
{name}`TauCeti.BalancedProduct.indResHomEquiv`. -/
def indResAdjunction : indFunctor K ⊣ Action.res (Type u) K.subtype :=
  Adjunction.adjunctionOfEquivLeft _ _

@[simp]
theorem indResAdjunction_homEquiv (Z : Action (Type u) K) (Y : Action (Type u) G) :
    (indResAdjunction K).homEquiv Z Y = indResHomEquiv Z Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) _) _

/-- The unit of the adjunction is the inclusion $`z \mapsto [1, z]`. Not {attr}`@[simp]`:
{tactic}`simp` first unfolds the unit through Mathlib's {name}`Adjunction.adjunctionOfEquivLeft`
lemmas. -/
theorem indResAdjunction_unit_app_hom (Z : Action (Type u) K) (z : Z.V) :
    ((indResAdjunction K).unit.app Z).hom z = mk K (K.toRightTranslation 1) z := by
  rw [indResAdjunction, Adjunction.adjunctionOfEquivLeft_unit_app]
  exact indResHomEquiv_apply_hom (𝟙 _) z

/-- The counit of the adjunction is the action map $`[g, y] \mapsto g \cdot y`. Not {attr}`@[simp]`,
for the same reason as {name}`indResAdjunction_unit_app_hom`. -/
theorem indResAdjunction_counit_app_hom_mk (Y : Action (Type u) G) (g : G) (y : Y.V) :
    ((indResAdjunction K).counit.app Y).hom (mk K (K.toRightTranslation g) y) = g • y := by
  rw [indResAdjunction, Adjunction.adjunctionOfEquivLeft_counit_app]
  -- `g • y` is `Y.ρ g y` by definition of `Action.instMulActionV`.
  exact indResHomEquiv_symm_apply_hom_mk (𝟙 _) g y

end BalancedProduct

end TauCeti
