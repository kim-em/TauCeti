/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Lemmas
import TauCeti.Algebra.Group.Submonoid.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of sums of multisets of rationals

For a multiset $`s` of rationals, {forward_lean (ns := Multiset)}`(s : Multiset ℚ).sum` is an
integer when {forward_lean (ns := Multiset)}`(s : Multiset ℚ).count q * q` is an integer for each
$`q \in s`. The hypothesis cannot be dropped: the multiset {lean}`({1/2} : Multiset ℚ)` has sum
$`1/2`, whereas {lean}`({1/2, 1/2} : Multiset ℚ)` has sum $`1`. Such multisets occur as the slope
multisets of isocrystals, where the sum of the slopes is the degree.

## Main results

* {forward}`Multiset.exists_sum_eq_intCast_of_count_mul_eq_intCast`: for a multiset $`s` of
  rationals, if each {forward_lean (ns := Multiset)}`(s : Multiset ℚ).count q * q` is an integer,
  then {forward_lean (ns := Multiset)}`(s : Multiset ℚ).sum` is an integer.

## References

* R. E. Kottwitz, _Isocrystals with additional structure_, Compositio Math. 56 (1985), §1.
* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021).
-/

public section

namespace Multiset

/-- *Integrality of the sum of a multiset of rationals*: if
{forward_lean (ns := Multiset)}`(s : Multiset ℚ).count q * q` is an integer for each $`q \in s`,
then {lean}`s.sum` is an integer. -/
theorem exists_sum_eq_intCast_of_count_mul_eq_intCast (s : Multiset ℚ)
    (h : ∀ q ∈ s, ∃ z : ℤ, (s.count q : ℚ) * q = z) : ∃ z : ℤ, s.sum = z := by
  have hs := multiset_sum_mem_of_count_nsmul_mem
    (S := AddMonoidHom.mrange (Int.castAddHom ℚ)) s fun q hq => by
      obtain ⟨z, hz⟩ := h q hq
      exact AddMonoidHom.mem_mrange.2 ⟨z, by simpa [nsmul_eq_mul] using hz.symm⟩
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_mrange.1 hs
  exact ⟨z, by simpa using hz.symm⟩

end Multiset
