/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# Indicators of functions with locally finite support

If $`D : X \to Y` has locally finite support and $`s` is any subset of $`X`, then the indicator
{name}`Set.indicator` of $`s` applied to $`D`, which agrees with $`D` on $`s` and vanishes off $`s`,
has smaller support and so again has locally finite support. This is
{forward}`Function.locallyFinsupp.indicator`.

Unlike Mathlib's {name}`Function.locallyFinsuppWithin.restrict`, which lands in the functions with
locally finite support _within_ $`s`, the indicator stays in
{name}`Function.locallyFinsupp` (from $`X` to $`Y`). For algebraic cycles it keeps the components
of a cycle lying in a given set, as an algebraic cycle on the whole scheme, for instance the part
of a principal cycle lying off an open subscheme.
-/

public section

open Set Filter Topology

namespace Function.locallyFinsupp

variable {X Y : Type*} [TopologicalSpace X]

section Zero

variable [Zero Y]

/-- The function with locally finite support that agrees with {lean}`D` on {lean}`s` and vanishes
off {lean}`s`. -/
noncomputable def indicator (D : locallyFinsupp X Y) (s : Set X) : locallyFinsupp X Y where
  toFun := s.indicator D
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' z hz
    exact ⟨t, ht, hfin.subset <|
      inter_subset_inter_right _ (Set.support_indicator.trans_subset inter_subset_right)⟩

/-- The indicator is evaluated pointwise as {name}`Set.indicator`. -/
@[simp]
lemma indicator_apply (D : locallyFinsupp X Y) (s : Set X) (x : X) :
    D.indicator s x = s.indicator D x :=
  (rfl)

/-- The support of the indicator is the part of the support of {lean}`D` lying in {lean}`s`. -/
@[simp]
lemma support_indicator (D : locallyFinsupp X Y) (s : Set X) :
    (D.indicator s).support = s ∩ D.support :=
  Set.support_indicator

/-- The indicator of the zero function is zero. -/
@[simp]
lemma indicator_zero (s : Set X) : (0 : locallyFinsupp X Y).indicator s = 0 := by
  ext x
  -- The zero function with locally finite support is the zero function by definition.
  exact Set.indicator_apply_eq_zero.mpr fun _ ↦ rfl

/-- The indicator on a set containing the support of {lean}`D` is {lean}`D`. -/
lemma indicator_eq_self_of_support_subset {D : locallyFinsupp X Y} {s : Set X}
    (h : D.support ⊆ s) : D.indicator s = D :=
  Function.locallyFinsuppWithin.ext fun x ↦ by
    rw [indicator_apply, Set.indicator_eq_self.mpr h]

end Zero

end Function.locallyFinsupp
