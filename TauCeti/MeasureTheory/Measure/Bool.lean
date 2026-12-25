/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Masses of the two points of {name}`Bool`

The singletons {lean}`({false} : Set Bool)` and {lean}`({true} : Set Bool)` are complementary in
{name}`Bool`, so under a finite measure the real mass of either point is the total mass minus the
mass of the other, and under a probability measure it is one minus the mass of the other. The same
holds for the two constant maps from a type with one element to {name}`Bool`.

## Main statements

* {forward}`MeasureTheory.measureReal_singleton_false`: under a finite measure, the mass at
  {name}`false` is the total mass minus the mass at {name}`true`;
* {forward}`MeasureTheory.probReal_singleton_true_eq_one_sub`: under a probability measure, the mass
  at {name}`true` is one minus the mass at {name}`false`;
* {forward}`MeasureTheory.measureReal_singleton_const_false`,
  {forward}`MeasureTheory.probReal_singleton_const_false_eq_one_sub`: the same for the constant maps
  {forward_lean}`ι → Bool`, $`\iota` with one element.
-/

public section

namespace MeasureTheory

/-- On {name}`Bool`, the mass of a finite measure at {name}`false` is its total mass minus its mass
at {name}`true`. -/
theorem measureReal_singleton_false {μ : Measure Bool} [IsFiniteMeasure μ] :
    μ.real {false} = μ.real Set.univ - μ.real {true} := by
  rw [← measureReal_compl (measurableSet_singleton true), Bool.compl_singleton, Bool.not_true]

/-- On {name}`Bool`, the mass of a probability measure at {name}`true` is one minus its mass at
{name}`false`. -/
theorem probReal_singleton_true_eq_one_sub {μ : Measure Bool} [IsProbabilityMeasure μ] :
    μ.real {true} = 1 - μ.real {false} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_singleton false), Bool.compl_singleton,
    Bool.not_false]

/-- On the maps from a type with one element to {name}`Bool`, the mass of a finite measure at the
constant map {name}`false` is its total mass minus its mass at the constant map {name}`true`. -/
theorem measureReal_singleton_const_false {ι : Type*} [Unique ι] {μ : Measure (ι → Bool)}
    [IsFiniteMeasure μ] :
    μ.real {fun _ ↦ false} = μ.real Set.univ - μ.real {fun _ ↦ true} := by
  rw [← measureReal_compl (measurableSet_singleton _),
    show ({fun _ ↦ true}ᶜ : Set (ι → Bool)) = {fun _ ↦ false} by
      ext v
      simp [funext_iff, Unique.forall_iff]]

/-- On the maps from a type with one element to {name}`Bool`, the mass of a probability measure at
the constant map {name}`false` is one minus its mass at the constant map {name}`true`. -/
theorem probReal_singleton_const_false_eq_one_sub {ι : Type*} [Unique ι]
    {μ : Measure (ι → Bool)} [IsProbabilityMeasure μ] :
    μ.real {fun _ ↦ false} = 1 - μ.real {fun _ ↦ true} := by
  rw [measureReal_singleton_const_false, probReal_univ]

end MeasureTheory
