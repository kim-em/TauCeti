/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.Commutator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The commutator pairing of a group with central commutators

Let $`G` be a group whose derived subgroup lies in its centre,
$`\operatorname{commutator}(G) \le \operatorname{center}(G)`: a group of nilpotency class at most
two, such as an abelian group, a Heisenberg group or an extraspecial group. Then the commutator is a
pairing $`G \times G \to Z(G)` that is multiplicative in each argument
({forward}`TauCeti.commutatorElement_mul_left_of_commutator_le_center`,
{forward}`TauCeti.commutatorElement_mul_right_of_commutator_le_center`). This file records the
pairing as the homomorphism $`x \mapsto [a, x]` from $`G` to its centre attached to an element $`a`
({forward}`TauCeti.commutatorHom`), whose kernel is the centralizer of $`a`
({forward}`TauCeti.ker_commutatorHom`) and which is trivial exactly when $`a` is central
({forward}`TauCeti.commutatorHom_eq_one_iff`). It is multiplicative in $`a` as well
({forward}`TauCeti.commutatorHom_mul`), so the pairing is a homomorphism
$`a \mapsto (x \mapsto [a, x])` from $`G` to the group of homomorphisms from $`G` to its centre
({forward}`TauCeti.commutatorPairing`), whose kernel is the centre
({forward}`TauCeti.ker_commutatorPairing`): the kernel of the pairing on either side is the centre.
For an arbitrary group the commutator is only a map of sets on the quotient by the centre, with
values in the derived subgroup
({name (scope := "TauCeti.GroupTheory.Commutator.Map")}`TauCeti.commutatorMap` in
{module -checked}`TauCeti.GroupTheory.Commutator.Map`); central commutators are what make it
multiplicative.

The pairing is what controls the structure of such a group: the index of the centralizer of $`a` is
the order of the image of $`x \mapsto [a, x]`, and an automorphism acting trivially on $`G / Z(G)`
is inner as soon as every homomorphism from $`G` to its centre is of this form. Both are used for
extraspecial groups in {module -checked}`TauCeti.GroupTheory.PGroup.Extraspecial`.

## Main definitions

* {forward}`TauCeti.commutatorHom`: the homomorphism $`x \mapsto [a, x]` from a group with central
  commutators to its centre.
* {forward}`TauCeti.commutatorPairing`: the commutator pairing as a homomorphism
  $`a \mapsto (x \mapsto [a, x])` in both arguments.

## Main results

* {forward}`TauCeti.commutatorElement_mul_left_of_commutator_le_center`,
  {forward}`TauCeti.commutatorElement_mul_right_of_commutator_le_center`: the commutator is
  multiplicative in each argument.
* {forward}`TauCeti.ker_commutatorHom`: the kernel of $`x \mapsto [a, x]` is the centralizer of
  $`a`.
* {forward}`TauCeti.commutatorHom_eq_one_iff`: the homomorphism $`x \mapsto [a, x]` is trivial
  exactly when $`a` is central.
* {forward}`TauCeti.commutatorHom_mul`: the homomorphism $`x \mapsto [a, x]` is multiplicative in
  $`a`.
* {forward}`TauCeti.ker_commutatorPairing`: the kernel of the commutator pairing is the centre.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti

variable {G : Type*} [Group G]

/-- In a group with central commutators the commutator is multiplicative in its first argument.
{name}`TauCeti.commutatorElement_mul_left_of_commute` is the form for a single commutator commuting
with a single element. -/
theorem commutatorElement_mul_left_of_commutator_le_center (hc : commutator G ≤ center G)
    (a b c : G) : ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hbc := mem_center_iff.1 (hc (commutator_mem_commutator (mem_top b) (mem_top c)))
  rw [commutatorElement_mul_left_of_commute (hbc a), hbc]

/-- In a group with central commutators the commutator is multiplicative in its second
argument. -/
theorem commutatorElement_mul_right_of_commutator_le_center (hc : commutator G ≤ center G)
    (a b c : G) : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have hac := mem_center_iff.1 (hc (commutator_mem_commutator (mem_top a) (mem_top c)))
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a, b⁆, hac b, mul_assoc,
    mul_inv_cancel_right]

/-- *The commutator pairing of a group with central commutators*: the homomorphism
$`x \mapsto [a, x]` from the group to its centre, for a fixed element {lean}`a`. It is
multiplicative in {lean}`a` as well ({forward}`TauCeti.commutatorHom_mul`);
{forward}`TauCeti.commutatorPairing` is the pairing as a homomorphism in {lean}`a`. -/
def commutatorHom (hc : commutator G ≤ center G) (a : G) : G →* center G :=
  MonoidHom.mk' (fun x ↦ ⟨⁅a, x⁆, hc (commutator_mem_commutator (mem_top a) (mem_top x))⟩)
    fun x y ↦ Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hc a x y)

/-- The commutator homomorphism of {lean}`a` sends {lean}`x` to the commutator {lean}`⁅a, x⁆`. -/
@[simp]
theorem coe_commutatorHom_apply (hc : commutator G ≤ center G) (a x : G) :
    (commutatorHom hc a x : G) = ⁅a, x⁆ :=
  (rfl)

/-- The homomorphism $`x \mapsto [a, x]` of a group with central commutators has the centralizer of
{lean}`a` as its kernel. -/
@[simp]
theorem ker_commutatorHom (hc : commutator G ≤ center G) (a : G) :
    (commutatorHom hc a).ker = centralizer {a} := by
  ext x
  simp [Subtype.ext_iff, mem_centralizer_singleton_iff, commute_iff_eq,
    commutatorElement_eq_one_iff_mul_comm, eq_comm]

/-- The commutator homomorphism $`x \mapsto [a, x]` of a group with central commutators is trivial
exactly when {lean}`a` is central: the commutator pairing has the centre as its kernel. -/
@[simp]
theorem commutatorHom_eq_one_iff (hc : commutator G ≤ center G) {a : G} :
    commutatorHom hc a = 1 ↔ a ∈ center G := by
  simp [MonoidHom.ext_iff, Subtype.ext_iff, mem_center_iff, commutatorElement_eq_one_iff_mul_comm,
    eq_comm]

open scoped IsMulCommutative in
/-- The commutator homomorphism $`x \mapsto [a, x]` of a group with central commutators is
multiplicative in {lean}`a`. -/
@[simp]
theorem commutatorHom_mul (hc : commutator G ≤ center G) (a b : G) :
    commutatorHom hc (a * b) = commutatorHom hc a * commutatorHom hc b :=
  MonoidHom.ext fun x ↦ Subtype.ext <| by
    simp only [MonoidHom.mul_apply, Subgroup.coe_mul, coe_commutatorHom_apply,
      commutatorElement_mul_left_of_commutator_le_center hc]

open scoped IsMulCommutative in
/-- *The commutator pairing of a group with central commutators*, as a homomorphism in both
arguments: it sends $`a` to the homomorphism $`x \mapsto [a, x]` from the group to its centre
({name}`TauCeti.commutatorHom`). -/
def commutatorPairing (hc : commutator G ≤ center G) : G →* G →* center G :=
  MonoidHom.mk' (commutatorHom hc) (commutatorHom_mul hc)

/-- The commutator pairing sends {lean}`a` to the commutator homomorphism $`x \mapsto [a, x]`. -/
@[simp]
theorem commutatorPairing_apply (hc : commutator G ≤ center G) (a : G) :
    commutatorPairing hc a = commutatorHom hc a :=
  (rfl)

open scoped IsMulCommutative in
/-- *The kernel of the commutator pairing of a group with central commutators is the centre.* -/
@[simp]
theorem ker_commutatorPairing (hc : commutator G ≤ center G) :
    (commutatorPairing hc).ker = center G := by
  ext a
  simp [MonoidHom.mem_ker]

end TauCeti
