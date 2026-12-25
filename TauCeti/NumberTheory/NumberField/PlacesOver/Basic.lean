/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FinitePlace.InfinitePlace
public import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
public import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic

import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibres of absolute values above a place of a number field

For an extension $`F / K` of number fields and an absolute value $`v` on $`K` that is either an
infinite place or a finite place
({lean}`∀ v : AbsoluteValue ℚ ℝ, NumberField.IsInfinitePlace v ∨ NumberField.IsFinitePlace v`), this
file combines the archimedean
({module}`TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic`) and nonarchimedean
({module}`TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace`) classifications into uniform
statements on the fibre
{lean}`fun (F : Type) [Field F] (v : AbsoluteValue ℚ ℝ) [Algebra ℚ F] => {w : AbsoluteValue F ℝ | w.LiesOver v}`:

* the fibre is finite ({forward}`NumberField.finite_setOf_liesOver`) and nonempty
  ({forward}`NumberField.nonempty_setOf_liesOver`);
* no absolute value on $`F` can simultaneously lie over an infinite place and a finite place of $`K`
  ({forward}`NumberField.not_liesOver_infinitePlace_and_finitePlace`), and an absolute value $`w` in
  the fibre over $`v` is nonarchimedean if and only if $`v` is a finite place
  ({forward}`NumberField.isNonarchimedean_iff_isFinitePlace_of_liesOver`).

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press, 2006,
  §1.3.
-/

public section

namespace NumberField

section Field

variable {K F : Type*} [Field K] [Field F] [NumberField K] [Algebra K F]

/-- No absolute value on {lean}`F` can simultaneously lie over an infinite place and a finite place
of {lean}`K`. -/
theorem not_liesOver_infinitePlace_and_finitePlace (v : InfinitePlace K) (u : FinitePlace K)
    (w : AbsoluteValue F ℝ) : ¬ (w.LiesOver v.val ∧ w.LiesOver u.val) := by
  rintro ⟨_, _⟩
  exact v.val_ne_finitePlace_val u
    ((AbsoluteValue.LiesOver.under_eq w v.val).symm.trans (AbsoluteValue.LiesOver.under_eq w u.val))

/-- An absolute value {lean}`w` on {lean}`F` lying over an infinite or finite place {lean}`v` of
{lean}`K` is nonarchimedean if and only if {lean}`v` is a finite place. -/
theorem isNonarchimedean_iff_isFinitePlace_of_liesOver {v : AbsoluteValue K ℝ}
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    IsNonarchimedean w ↔ IsFinitePlace v :=
  (AbsoluteValue.isNonarchimedean_iff_of_liesOver w v).trans (isNonarchimedean_iff_isFinitePlace hv)

end Field

section NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]

variable (F) in
/-- For an extension $`F / K` of number fields, only finitely many absolute values of {lean}`F` lie
over any given infinite or finite place of {lean}`K`. -/
theorem finite_setOf_liesOver {v : AbsoluteValue K ℝ}
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) :
    {w : AbsoluteValue F ℝ | w.LiesOver v}.Finite := by
  rcases hv with hinf | hfin
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp hinf
    have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
    exact finite_setOf_liesOver_infinitePlace F v'
  · obtain ⟨u, rfl⟩ := (isFinitePlace_iff v).mp hfin
    exact finite_setOf_liesOver_finitePlace F u

variable (F) in
/-- For an extension $`F / K` of number fields, every infinite or finite place of {lean}`K` has an
absolute value of {lean}`F` lying over it. -/
theorem nonempty_setOf_liesOver {v : AbsoluteValue K ℝ}
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) :
    {w : AbsoluteValue F ℝ | w.LiesOver v}.Nonempty := by
  rcases hv with hinf | hfin
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp hinf
    have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
    exact nonempty_setOf_liesOver_infinitePlace F v'
  · obtain ⟨u, rfl⟩ := (isFinitePlace_iff v).mp hfin
    exact nonempty_setOf_liesOver_finitePlace F u

end NumberField

end NumberField
