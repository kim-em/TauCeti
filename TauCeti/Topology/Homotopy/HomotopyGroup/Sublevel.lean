/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Order.Sublevel
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy groups of sublevels inside a globally bounded sublevel

Let $`f : X \to \beta` take values in a preorder $`\beta`, with $`a \le b` and $`f x \le b` for
every $`x : X`. Then {name}`TauCeti.sublevelHomeomorphUniv` identifies the upper sublevel
$`\{f \le b\}` homeomorphically with $`X`, carrying the inclusion
{name}`TauCeti.sublevelInclusion` $`\{f \le a\} \hookrightarrow \{f \le b\}`
to the subtype inclusion $`\{f \le a\} \hookrightarrow X`.
Consequently, $`\{f \le a\} \hookrightarrow X` and $`\{f \le a\} \hookrightarrow \{f \le b\}`
induce the same homotopy-group maps up to
{name}`HomotopyGroup.homeomorphEquiv`, and in particular one is surjective, injective, or bijective
at a base point $`x` if and only if the other is.

## Main results

* {forward}`HomotopyGroup.map_subtypeVal_eq_homeomorphEquivOfEq_comp_sublevelInclusion`: factors the
  $`\pi_N` map of $`\{f \le a\} \hookrightarrow X` through
  $`\{f \le a\} \hookrightarrow \{f \le b\}` and {name}`TauCeti.sublevelHomeomorphUniv`.
* {forward}`HomotopyGroup.surjective_map_subtypeVal_iff_sublevelInclusion`,
  {forward}`HomotopyGroup.injective_map_subtypeVal_iff_sublevelInclusion`,
  {forward}`HomotopyGroup.bijective_map_subtypeVal_iff_sublevelInclusion`: equivalence of
  surjectivity, injectivity, and bijectivity on $`\pi_N`.
-/

public section

open TauCeti
open scoped Topology Topology.Homotopy

namespace HomotopyGroup

variable {N X β : Type*} [TopologicalSpace X] [Preorder β] {f : X → β} {a b : β}

/-- When $`f \le b` everywhere on {lean}`X`, the map on $`\pi_N` induced by
$`\{f \le a\} \hookrightarrow X` is the map induced by {name}`TauCeti.sublevelInclusion` applied to
$`f`, $`a`, $`b` and hab, the map $`\{f \le a\} \hookrightarrow \{f \le b\}` followed by
{lean}`HomotopyGroup.homeomorphEquivOfEq (TauCeti.sublevelHomeomorphUniv hfb) _`. -/
theorem map_subtypeVal_eq_homeomorphEquivOfEq_comp_sublevelInclusion (hab : a ≤ b)
    (hfb : ∀ x, f x ≤ b) (x : {x | f x ≤ a}) :
    map (N := N) (x := x) (ContinuousMap.subtypeVal {x | f x ≤ a}) rfl =
      homeomorphEquivOfEq (sublevelHomeomorphUniv hfb) (by simp) ∘
        map (N := N) (x := x) (sublevelInclusion f a b hab) rfl := by
  funext p
  simp only [Function.comp_apply, homeomorphEquivOfEq_apply, map_comp_apply]
  exact map_congr (coe_sublevelHomeomorphUniv_comp_sublevelInclusion hab hfb).symm _ _ p

/-- When $`f \le b` everywhere on {lean}`X`, $`\{f \le a\} \hookrightarrow X` induces a surjection
on $`\pi_N` at {lean}`x` if and only if {name}`TauCeti.sublevelInclusion` applied to $`f`, $`a`,
$`b` and hab, the map $`\{f \le a\} \hookrightarrow \{f \le b\}` does. -/
theorem surjective_map_subtypeVal_iff_sublevelInclusion (hab : a ≤ b) (hfb : ∀ x, f x ≤ b)
    (x : {x | f x ≤ a}) :
    Function.Surjective (map (N := N) (x := x) (ContinuousMap.subtypeVal {x | f x ≤ a}) rfl) ↔
      Function.Surjective (map (N := N) (x := x) (sublevelInclusion f a b hab) rfl) := by
  rw [map_subtypeVal_eq_homeomorphEquivOfEq_comp_sublevelInclusion hab hfb x, Equiv.comp_surjective]

/-- When $`f \le b` everywhere on {lean}`X`, $`\{f \le a\} \hookrightarrow X` induces an injection
on $`\pi_N` at {lean}`x` if and only if {name}`TauCeti.sublevelInclusion` applied to $`f`, $`a`,
$`b` and hab, the map $`\{f \le a\} \hookrightarrow \{f \le b\}` does. -/
theorem injective_map_subtypeVal_iff_sublevelInclusion (hab : a ≤ b) (hfb : ∀ x, f x ≤ b)
    (x : {x | f x ≤ a}) :
    Function.Injective (map (N := N) (x := x) (ContinuousMap.subtypeVal {x | f x ≤ a}) rfl) ↔
      Function.Injective (map (N := N) (x := x) (sublevelInclusion f a b hab) rfl) := by
  rw [map_subtypeVal_eq_homeomorphEquivOfEq_comp_sublevelInclusion hab hfb x, Equiv.comp_injective]

/-- When $`f \le b` everywhere on {lean}`X`, $`\{f \le a\} \hookrightarrow X` induces a bijection on
$`\pi_N` at {lean}`x` if and only if {name}`TauCeti.sublevelInclusion` applied to $`f`, $`a`, $`b`
and hab, the map $`\{f \le a\} \hookrightarrow \{f \le b\}` does. -/
theorem bijective_map_subtypeVal_iff_sublevelInclusion (hab : a ≤ b) (hfb : ∀ x, f x ≤ b)
    (x : {x | f x ≤ a}) :
    Function.Bijective (map (N := N) (x := x) (ContinuousMap.subtypeVal {x | f x ≤ a}) rfl) ↔
      Function.Bijective (map (N := N) (x := x) (sublevelInclusion f a b hab) rfl) := by
  rw [map_subtypeVal_eq_homeomorphEquivOfEq_comp_sublevelInclusion hab hfb x, Equiv.comp_bijective]

end HomotopyGroup
