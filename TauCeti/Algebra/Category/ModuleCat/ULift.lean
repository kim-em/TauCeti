/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Module.ULift
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RingTheory.Finiteness.Small
import scripts.DocRoles

set_option doc.verso true

/-!
# Universe lifts of modules

Every module $`M` over a ring $`R` carries a scalar action of the universe-lifted ring
{forward_lean}`ULift.{u} R` through {forward_lean}`(ULift.down : ULift.{u} R → R)`
({name}`ULift.module`). Restricting that {forward_lean}`ULift.{u} R`-module structure back to $`R`
along {name}`ULift.up`, viewed as a ring homomorphism from $`R` to {forward_lean}`ULift.{u} R`
recovers $`M` as an $`R`-module ({forward}`ModuleCat.restrictScalarsUliftIso`). Unlike
{name (scope := "TauCeti.Algebra.Category.ModuleCat.RestrictScalars")}`ModuleCat.restrictScalarsAlgebraMapIso`,
this identification needs no commutativity assumption on $`R`.

When $`R` is small in the universe $`w`, the universe lift functor {name}`ModuleCat.uliftFunctor`
from $`\operatorname{ModuleCat}_{w}(R)` to $`\operatorname{ModuleCat}_{\max(w, w')}(R)` preserves
and reflects projective and injective modules ({forward}`ModuleCat.projective_ulift_iff`,
{forward}`ModuleCat.injective_ulift_iff`), and every finitely generated module in the larger
universe is, up to isomorphism, the lift of one in universe $`w`
({forward}`ModuleCat.exists_uliftFunctor_obj_iso`). The lift also preserves limits of diagrams in
the larger universe when the ring and source modules are in the same universe, and it preserves
filtered colimits indexed in the universe of its source, with no constraint on the universe of the
ring ({forward}`ModuleCat.uliftFunctor_preservesFilteredColimitsOfSize`): followed by the forgetful
functor it is the forgetful functor followed by the universe lift of types
({name}`ModuleCat.uliftFunctorForgetIso`), and the forgetful functor of modules preserves filtered
colimits ({name}`ModuleCat.forget_preservesFilteredColimits`) and reflects them.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w w'

namespace ModuleCat

variable {R : Type v} [Ring R]

/-- Restricting the scalars of an {lean}`R`-module {lean}`M`, viewed as a {lean}`ULift.{u} R`-module
via {name}`ULift.module`, along {lean}`ULift.up : R →+* ULift.{u} R` recovers {lean}`M` as an
{lean}`R`-module. -/
def restrictScalarsUliftIso (M : Type w) [AddCommGroup M] [Module R M] :
    (restrictScalars.{w} ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
      (of (ULift.{u} R) M) ≅ of R M :=
  LinearEquiv.toModuleIso
    { __ := AddEquiv.refl M
      map_smul' := fun _ _ ↦ rfl }

/-- Evaluating the forward map of {name}`ModuleCat.restrictScalarsUliftIso` is the identity on
{lean}`M`. -/
@[simp]
theorem restrictScalarsUliftIso_hom_apply (M : Type w) [AddCommGroup M] [Module R M] (m : M) :
    (restrictScalarsUliftIso.{u} (R := R) M).hom m = m :=
  (rfl)

/-- Evaluating the inverse map of {name}`ModuleCat.restrictScalarsUliftIso` is the identity on
{lean}`M`. -/
@[simp]
theorem restrictScalarsUliftIso_inv_apply (M : Type w) [AddCommGroup M] [Module R M] (m : M) :
    (restrictScalarsUliftIso.{u} (R := R) M).inv m = m :=
  (rfl)

/-- A module is projective exactly when its universe lift {lean}`ModuleCat.of R (ULift M)` is, when
the ring is small in the universe of the module. The lift is stated in the form {tactic}`simp` puts
{lean}`(uliftFunctor R).obj M` in. -/
@[simp]
theorem projective_ulift_iff [Small.{w} R] (M : ModuleCat.{w} R) :
    Projective (ModuleCat.of R (ULift.{w'} M)) ↔ Projective M :=
  ⟨fun h ↦ (uliftFunctor.{w'} R).projective_of_map_projective h,
    fun h ↦ (uliftFunctor.{w'} R).projective_obj_of_projective h⟩

/-- A module is injective exactly when its universe lift {lean}`ModuleCat.of R (ULift M)` is, when
the ring is small in the universe of the module. The lift is stated in the form {tactic}`simp` puts
{lean}`(uliftFunctor R).obj M` in. -/
@[simp]
theorem injective_ulift_iff [Small.{w} R] (M : ModuleCat.{w} R) :
    Injective (ModuleCat.of R (ULift.{w'} M)) ↔ Injective M :=
  ⟨fun h ↦ (uliftFunctor.{w'} R).injective_of_map_injective h,
    fun h ↦ (uliftFunctor.{w'} R).injective_obj_of_injective h⟩

/-- When the ring is small in the universe $`w`, a finitely generated module in a larger universe
is the universe lift of a finitely generated module in universe $`w`. -/
theorem exists_uliftFunctor_obj_iso [Small.{w} R] (X : ModuleCat.{max w w'} R)
    [Module.Finite R X] :
    ∃ X₀ : ModuleCat.{w} R, Module.Finite R X₀ ∧ Nonempty ((uliftFunctor.{w'} R).obj X₀ ≅ X) := by
  have : Small.{w} X := Module.Finite.small R X
  exact ⟨of R (Shrink.{w} X), Module.Finite.equiv (Shrink.linearEquiv R X).symm,
    ⟨(ULift.moduleEquiv.trans (Shrink.linearEquiv R X)).toModuleIso⟩⟩

/-- For modules in the universe of the scalar ring, the universe lift preserves limits
indexed in the target universe. This applies to matching families on large sites. -/
noncomputable instance (priority := 100) uliftFunctor_preservesLimitsOfSize :
    PreservesLimitsOfSize.{w', max v w} (uliftFunctor.{w, v} R) where
  preservesLimitsOfShape := by
    intro J _
    have : PreservesLimitsOfShape J (uliftFunctor.{w, v} R ⋙ forget _) :=
      preservesLimitsOfShape_of_natIso (uliftFunctorForgetIso.{w} R).symm
    have : ReflectsLimitsOfShape J (forget (ModuleCat.{max v w} R)) :=
      ⟨by intro K; exact reflectsLimit_of_reflectsIsomorphisms K _⟩
    exact preservesLimitsOfShape_of_reflects_of_preserves (uliftFunctor.{w, v} R) (forget _)

/-- The universe lift of modules preserves filtered colimits indexed in the universe of its
source. -/
instance uliftFunctor_preservesFilteredColimitsOfSize :
    PreservesFilteredColimitsOfSize.{w', w'} (uliftFunctor.{w, w'} R) where
  preserves_filtered_colimits J _ _ := by
    have : PreservesColimitsOfShape J (uliftFunctor.{w, w'} R ⋙ forget _) :=
      preservesColimitsOfShape_of_natIso (uliftFunctorForgetIso.{w} R).symm
    have : PreservesFilteredColimitsOfSize.{w', w'} (forget (ModuleCat.{max w' w} R)) :=
      preservesFilteredColimitsOfSize_shrink.{w', max w' w, w', max w' w} _
    have : ReflectsColimitsOfShape J (forget (ModuleCat.{max w' w} R)) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves (uliftFunctor.{w, w'} R) (forget _)

end ModuleCat

end
