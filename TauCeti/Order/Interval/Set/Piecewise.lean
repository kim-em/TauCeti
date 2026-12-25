/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Order.Interval.Set.LinearOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Functions pasted at a point of an order

For $`b` in an order, $`t \mapsto \text{if } t \le b \text{ then } f(t) \text{ else } g(t)` follows
$`f` up to $`b` and $`g` after it: on $`\operatorname{Iic}(b)` it is $`f` by {name}`ite_eq_left`, as
Mathlib's {name}`Set.piecewise_eqOn` says for {name}`Set.piecewise` applied to
$`\operatorname{Iic}(b)`, $`f` and $`g`. It agrees with $`g` on $`\operatorname{Ici}(b)` when $`f`
and $`g` agree at $`b` ({forward}`Set.eqOn_ite_le_Ici`), and in a linear order it maps
$`\operatorname{Icc}(a, c)` into a set into which $`f` maps $`\operatorname{Icc}(a, b)` and $`g`
maps $`\operatorname{Icc}(b, c)` ({forward}`Set.MapsTo.ite_le_Icc`).

For half-open intervals $`(a, b]`, restricting a value to $`a < x \land x \le b` decomposes as a
difference of initial cutoffs $`x \le b` and $`x \le a` ({forward}`TauCeti.ite_Ioc_eq_sub_ite_le`).
-/

public section

namespace Set

variable {α β : Type*}

/-- The function following {lean}`f` up to {lean}`b` and {lean}`g` after it agrees with {lean}`g` on
{lean}`Ici b` when {lean}`f` and {lean}`g` agree at {lean}`b`. -/
theorem eqOn_ite_le_Ici [PartialOrder α] [DecidableLE α] {f g : α → β} {b : α} (h : f b = g b) :
    EqOn (fun t ↦ if t ≤ b then f t else g t) g (Ici b) := fun t ht ↦ by
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | hlt
  · simp [h]
  · exact ite_eq_right hlt.not_ge

/-- The function following {lean}`f` up to {lean}`b` and {lean}`g` after it maps {lean}`Icc a c`
into {lean}`s` when {lean}`f` maps {lean}`Icc a b` and {lean}`g` maps {lean}`Icc b c` into
{lean}`s`. -/
theorem MapsTo.ite_le_Icc [LinearOrder α] {f g : α → β} {a b c : α} {s : Set β}
    (hf : MapsTo f (Icc a b) s) (hg : MapsTo g (Icc b c) s) :
    MapsTo (fun t ↦ if t ≤ b then f t else g t) (Icc a c) s :=
  fun t ht ↦ by
    by_cases htb : t ≤ b
    · simpa [htb] using hf ⟨ht.1, htb⟩
    · simpa [htb] using hg ⟨(not_le.1 htb).le, ht.2⟩

end Set

namespace TauCeti

open Set

/-- Restricting a value to a half-open interval $`(a, b]` equals subtracting its initial cutoff at
{lean}`a` from its initial cutoff at {lean}`b`, whenever $`a \le b`. -/
theorem ite_Ioc_eq_sub_ite_le {α G : Type*} [LinearOrder α] [AddGroup G]
    {a b x : α} (hab : a ≤ b) (r : G) :
    (if a < x ∧ x ≤ b then r else 0) = (if x ≤ b then r else 0) - (if x ≤ a then r else 0) := by
  have h1 := congrFun (Set.indicator_sdiff (Iic_subset_Iic.mpr hab) (fun _ : α ↦ r)) x
  simpa only [Iic_sdiff_Iic, Set.indicator_apply, mem_Ioc, mem_Iic, Pi.sub_apply] using h1

end TauCeti
