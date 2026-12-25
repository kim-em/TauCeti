/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of finite order and {forward_lean}`ZMod n`

An element $`g` of an additive monoid with $`n \cdot g = 0` has order dividing $`n`. Its order is
exactly $`n` as soon as some homomorphism to {forward_lean}`ZMod n` sends $`g` to $`1`, because the
order of the image of $`g` divides the order of $`g`. For a group given by a presentation, such a
homomorphism is a table of values in {forward_lean}`ZMod n` that satisfies the relations, so this
gives lower bounds for the orders of its elements.

An element $`p` of order $`n` generates a copy of {forward_lean}`ZMod n`: $`k \mapsto k \cdot p`
identifies {forward_lean}`ZMod n` with the subgroup $`\operatorname{zmultiples}(p)`. For elements of
infinite order the counterpart is
{name (scope := "TauCeti.Algebra.Group.ZMultiples")}`TauCeti.intEquivZMultiples`.

## Main results

* {forward}`TauCeti.addOrderOf_eq_of_map_eq_one`: an element killed by $`n` that some homomorphism
  sends to {forward_lean}`(1 : ZMod n)` has order $`n`.
* {forward}`TauCeti.zmodEquivZMultiples`:
  $`\operatorname{ZMod}(n) \simeq_{+} \operatorname{zmultiples}(p)` for an element $`p` of order
  $`n`, sending $`1` to $`p`.
-/

public section

namespace TauCeti

/-- An element {lean}`g` with $`n \cdot g = 0` that some homomorphism {lean}`φ` to {lean}`ZMod n`
sends to $`1` has order {lean}`n`. -/
theorem addOrderOf_eq_of_map_eq_one {G : Type*} [AddMonoid G] {g : G} {n : ℕ} (hn : n • g = 0)
    (φ : G →+ ZMod n) (hφ : φ g = 1) : addOrderOf g = n :=
  Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hn)
    (ZMod.addOrderOf_one n ▸ hφ ▸ addOrderOf_map_dvd φ g)

/-- An element {lean}`p` of order {lean}`n` generates a copy of {lean}`ZMod n`:
$`k \mapsto k \cdot p` identifies {lean}`ZMod n` with $`\operatorname{zmultiples}(p)`. -/
noncomputable def zmodEquivZMultiples {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) : ZMod n ≃+ AddSubgroup.zmultiples p :=
  zmodAddEquivOfGenerator (g := ⟨p, AddSubgroup.mem_zmultiples p⟩)
    (fun z ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 z.property
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩)
    (by rw [Nat.card_zmultiples, hp])

@[simp]
theorem coe_zmodEquivZMultiples_apply_one {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) : (zmodEquivZMultiples hp 1 : G) = p := by
  rw [zmodEquivZMultiples, zmodAddEquivOfGenerator_apply_one]

/-- {lean}`zmodEquivZMultiples hp` sends the class of an integer {lean}`k` to $`k \cdot p`. -/
@[simp]
theorem coe_zmodEquivZMultiples_intCast {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) (k : ℤ) : (zmodEquivZMultiples hp k : G) = k • p := by
  rw [zmodEquivZMultiples, zmodAddEquivOfGenerator_apply_intCast, AddSubgroup.coe_zsmul]

/-- {lean}`zmodEquivZMultiples hp` sends the class of a natural number {lean}`k` to $`k \cdot p`. -/
@[simp]
theorem coe_zmodEquivZMultiples_natCast {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) (k : ℕ) : (zmodEquivZMultiples hp k : G) = k • p := by
  simpa using coe_zmodEquivZMultiples_intCast hp k

/-- The inverse of {lean}`zmodEquivZMultiples hp` sends $`k \cdot p` to the class of {lean}`k`. -/
@[simp]
theorem zmodEquivZMultiples_symm_mk_zsmul {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) (k : ℤ) :
    (zmodEquivZMultiples hp).symm ⟨k • p, AddSubgroup.zsmul_mem_zmultiples p k⟩ = k :=
  (zmodEquivZMultiples hp).symm_apply_eq.2 (Subtype.ext (by simp))

end TauCeti
