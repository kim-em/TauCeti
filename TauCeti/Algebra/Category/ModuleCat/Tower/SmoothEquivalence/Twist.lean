/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting smooth modules and discrete modules over the completion

Let $`A` be a ring, $`J_0 \supseteq J_1 \supseteq \cdots` a decreasing family of left ideals with
the right-shift estimate, and $`\hat{A} = \lim A / J_n` the completion
({name}`TauCeti.ModuleTower.limRing`), with the canonical ring homomorphism $`\iota : A \to \hat{A}`
({name}`TauCeti.ModuleTower.toLimRingHom`). Smooth $`A`-modules are the same as discrete
{forward_lean}`Â`-modules ({name}`TauCeti.ModuleTower.smoothModulesEquivalence`).

Let a monoid $`H` act on $`A` and on {forward_lean}`Â` by ring automorphisms $`a(h)` and $`b(h)`,
compatibly with $`\iota`, $`b h \circ \iota = \iota \circ a h`, such that each $`(b h)^{-1}` is
continuous. Twisting modules by these actions ({name}`MonoidHom.restrictScalarsMonoidalLeftAction`)
gives coherent actions of $`H` on the discrete {forward_lean}`Â`-modules and on the smooth
$`A`-modules. For the latter, each $`(a h)^{-1}` must carry some $`J_m` into each $`J_n`; this
follows from the continuity of $`(b h)^{-1}`
({name}`TauCeti.ModuleTower.exists_forall_mem_of_continuous`), as the topology of {forward_lean}`Â`
induces the $`J`-adic topology on $`A`.

This file proves that the equivalence {name}`TauCeti.ModuleTower.smoothModulesEquivalence` is
equivariant for these two actions, in both directions, with lineators the identity maps of the
underlying abelian groups ({forward}`TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete`,
{forward}`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth`). Restriction along $`\iota` is
equivariant because $`\iota` intertwines the two actions. Extension to {forward_lean}`Â` is
equivariant because the action of {forward_lean}`Â` on a twisted smooth module is the action on the
module precomposed with $`(b h)^{-1}` ({name}`TauCeti.ModuleTower.limSmul_restrictScalars`): both
are locally constant extensions of the same action of $`A`, and such an extension is unique.

So a categorical action on discrete modules over the completion can be computed on smooth modules
over $`A`, and conversely.

## Main results

* {forward}`TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete`,
  {forward}`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth`: the two functors of
  {name}`TauCeti.ModuleTower.smoothModulesEquivalence` are equivariant for the twisting actions,
  with identity lineators.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §1.3.4–1.3.5 and §2.1.2, for the
  twisting action of a group of automorphisms on smooth modules and the identification of smooth
  modules with discrete modules over the completion.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

universe u w

variable {A : Type u} [Ring A] {J : ℕ → Submodule A A} {hJ : Antitone J}

section Twist

variable (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  {H : Type*} [Monoid H] (a : H →* RingAut A)

variable (b : letI := limRing (hJ := hJ) hJr; H →* RingAut (quotients J hJ).lim)
  (hab : letI := limRing (hJ := hJ) hJr
    ∀ h x, b h (toLimQuotients J hJ x) = toLimQuotients J hJ (a h x))
  (hb : letI := limRing (hJ := hJ) hJr; ∀ h, Continuous (b h).symm)

include hab in
/-- The inverses of compatible automorphisms are compatible. -/
private theorem symm_toLimQuotients (h : H) (x : A) :
    letI := limRing (hJ := hJ) hJr
    (b h).symm (toLimQuotients J hJ x) = toLimQuotients J hJ ((a h).symm x) := by
  let := limRing (hJ := hJ) hJr
  rw [RingEquiv.symm_apply_eq, hab, RingEquiv.apply_symm_apply]

include hab in
/-- The canonical ring homomorphism $`\iota` intertwines {lean}`a` and {lean}`b`. -/
private theorem toLimRingHom_compat (h : H) (x : A) :
    letI := limRing (hJ := hJ) hJr
    toLimRingHom hJr (a h x) = b h (toLimRingHom hJr x) := by
  rw [coe_toLimRingHom, hab]

include hab hb in
/-- If ring automorphisms {lean}`a h` of {lean}`A` and {lean}`b h` of the completion are compatible
with $`\iota`, and each {lean}`(b h)⁻¹` is continuous, then {lean}`(a h)⁻¹` pulls each $`J_n` back
to a superset of some $`J_m`. So the twists by {lean}`a` preserve smooth modules
({name}`MonoidHom.isStableUnderLeftAction_smoothModules`). -/
theorem exists_le_comap_symm (h : H) (n : ℕ) : ∃ m, J m ≤ Ideal.comap (a h).symm (J n) :=
  exists_forall_mem_of_continuous (map_zero _) (hb h) (symm_toLimQuotients hJr a b hab h) n

/-- *Restriction to {lean}`A` of discrete modules over the completion is equivariant* for the
twisting actions of {lean}`H` through {lean}`b` and through {lean}`a`: both twists of a module $`M`
are restriction of scalars along $`\iota \circ (a h)^{-1} = (b h)^{-1} \circ \iota`, and the
lineators are identity maps of $`M`. -/
@[instance_reducible]
def leftLinearDiscreteModulesToSmooth :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (discreteModulesToSmooth (hJ := hJ) hJr).LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := b.restrictScalarsMonoidalLeftAction.{w}
  letI := b.isStableUnderLeftAction_discreteModules.{w} hb
  letI := a.isStableUnderLeftAction_smoothModules.{w} J (exists_le_comap_symm hJr a b hab hb)
  letI := (toLimRingHom hJr).leftLinearRestrictScalars.{w} (a := a) (b := b)
    (toLimRingHom_compat hJr a b hab)
  inferInstanceAs (((smoothModules J).lift
    ((discreteModules _).ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr)) _).LeftLinear
      (Discrete H))

/-- The lax lineators of {name}`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth` are identity
maps. -/
lemma leftLinearDiscreteModulesToSmooth_μₗ_hom_apply (c : Discrete H)
    (M : letI := limRing (hJ := hJ) hJr; (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
    (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearDiscreteModulesToSmooth hJr a b hab hb
    (μₗ (discreteModulesToSmooth (hJ := hJ) hJr) c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  -- By definition the functor is `lift` of `ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr)`,
  -- whose lineators are those of `RingHom.leftLinearRestrictScalars`.
  (toLimRingHom hJr).leftLinearRestrictScalars_μₗ_apply (a := a) (b := b)
    (toLimRingHom_compat hJr a b hab) c M.obj x

/-- The oplax lineators of {name}`TauCeti.ModuleTower.leftLinearDiscreteModulesToSmooth` are
identity maps. -/
lemma leftLinearDiscreteModulesToSmooth_δₗ_hom_apply (c : Discrete H)
    (M : letI := limRing (hJ := hJ) hJr; (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
    (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearDiscreteModulesToSmooth hJr a b hab hb
    (δₗ (discreteModulesToSmooth (hJ := hJ) hJr) c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  -- By definition the functor is `lift` of `ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr)`,
  -- whose lineators are those of `RingHom.leftLinearRestrictScalars`.
  (toLimRingHom hJr).leftLinearRestrictScalars_δₗ_apply (a := a) (b := b)
    (toLimRingHom_compat hJr a b hab) c M.obj x

/-- The lax lineator of extension to the completion: the identity map of the underlying module,
from the twist of the extension of a smooth module to the extension of its twist. -/
private def smoothModulesToDiscreteμ (c : Discrete H) (M : (smoothModules.{w} J).FullSubcategory) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    c ⊙ₗ (smoothModulesToDiscrete hJr).obj M ⟶ (smoothModulesToDiscrete hJr).obj (c ⊙ₗ M) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  ObjectProperty.homMk <| ModuleCat.ofHom
    (X := (c ⊙ₗ (smoothModulesToDiscrete hJr).obj M).obj)
    (Y := ((smoothModulesToDiscrete hJr).obj (c ⊙ₗ M)).obj)
    { toFun := fun x ↦ x
      map_add' _ _ := rfl
      map_smul' x m := (limSmul_restrictScalars (f := ((a c.as).symm : A →+* A))
        (hb c.as)
        (symm_toLimQuotients hJr a b hab c.as) M.property
        (c ⊙ₗ M).property x m).symm }

/-- The oplax lineator of extension to the completion: the identity map of the underlying module,
from the extension of the twist of a smooth module to the twist of its extension. -/
private def smoothModulesToDiscreteδ (c : Discrete H) (M : (smoothModules.{w} J).FullSubcategory) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (smoothModulesToDiscrete hJr).obj (c ⊙ₗ M) ⟶ c ⊙ₗ (smoothModulesToDiscrete hJr).obj M :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  ObjectProperty.homMk <| ModuleCat.ofHom
    (X := ((smoothModulesToDiscrete hJr).obj (c ⊙ₗ M)).obj)
    (Y := (c ⊙ₗ (smoothModulesToDiscrete hJr).obj M).obj)
    { toFun := fun x ↦ x
      map_add' _ _ := rfl
      map_smul' x m := limSmul_restrictScalars (f := ((a c.as).symm : A →+* A))
        (hb c.as)
        (symm_toLimQuotients hJr a b hab c.as) M.property
        (c ⊙ₗ M).property x m }

/-- *Extension of smooth modules to the completion is equivariant* for the twisting actions of
{lean}`H` through {lean}`a` and through {lean}`b`: the completion acts on the extension of a twisted
smooth module $`T_h M` as it acts on the extension of $`M`, precomposed with $`(b h)^{-1}`
({name}`TauCeti.ModuleTower.limSmul_restrictScalars`). The lineators are the identity maps of the
underlying modules. -/
-- `Equivalence.inverseLeftLinear` also makes this inverse of `discreteModulesToSmooth`
-- equivariant, but with lineators built from the unit and counit of the equivalence; the direct
-- construction makes them identities by definition.
@[instance_reducible]
def leftLinearSmoothModulesToDiscrete :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    (smoothModulesToDiscrete (hJ := hJ) hJr).LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := b.discreteModulesMonoidalLeftAction.{w} hb
  letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
  { μₗ := smoothModulesToDiscreteμ hJr a b hab hb
    δₗ := smoothModulesToDiscreteδ hJr a b hab hb
    μₗ_naturality_left _ _ := by ext; rfl
    μₗ_naturality_right _ _ _ _ := by ext; rfl
    μₗ_associativity _ _ _ := by ext; rfl
    μₗ_unitality _ := by ext; rfl
    δₗ_naturality_left _ _ := by ext; rfl
    δₗ_naturality_right _ _ _ _ := by ext; rfl
    δₗ_associativity _ _ _ := by ext; rfl
    δₗ_unitality_inv _ := by ext; rfl
    μₗ_comp_δₗ _ _ := by ext; rfl
    δₗ_comp_μₗ _ _ := by ext; rfl }

/-- The lax lineators of {name}`TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` are identity
maps. -/
lemma leftLinearSmoothModulesToDiscrete_μₗ_hom_apply (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearSmoothModulesToDiscrete hJr a b hab hb
    (μₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M).hom x = x :=
  (rfl)

/-- The oplax lineators of {name}`TauCeti.ModuleTower.leftLinearSmoothModulesToDiscrete` are
identity maps. -/
lemma leftLinearSmoothModulesToDiscrete_δₗ_hom_apply (c : Discrete H)
    (M : (smoothModules.{w} J).FullSubcategory) (x : M.obj) :
    letI := limRing (hJ := hJ) hJr
    letI := b.discreteModulesMonoidalLeftAction.{w} hb
    letI := a.smoothModulesMonoidalLeftAction.{w} J (exists_le_comap_symm hJr a b hab hb)
    letI := leftLinearSmoothModulesToDiscrete hJr a b hab hb
    (δₗ (smoothModulesToDiscrete (hJ := hJ) hJr) c M).hom x = x :=
  (rfl)

end Twist

end TauCeti.ModuleTower
