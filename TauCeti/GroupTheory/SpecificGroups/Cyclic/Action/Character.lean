/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Aut
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of an action on a cyclic group

Let a group $`G` act by additive automorphisms on a cyclic group $`A` of order $`n`. Every
automorphism of $`A` is multiplication by a unit of $`\mathbb{Z}/n`, so the action is recorded by a
character

```
TauCeti.cyclicActionCharacter hA : G →* (ZMod n)ˣ,      g • a = χ(g) • a,
```

where $`hA`, a proof of {forward_lean (ns := TauCeti)}`Nat.card A = n`. It is Mathlib's
identification {name}`ZMod.AddAutEquivUnits` of the automorphisms of $`\mathbb{Z}/n` with
$`(\mathbb{Z}/n)^x`, read on $`A` through an isomorphism $`A \simeq_{+} \mathbb{Z}/n`; no generator
of $`A` is singled out, as the defining equation
{forward}`TauCeti.smul_eq_cyclicActionCharacter_nsmul` shows. The kernel of the character is the
kernel of the action ({forward}`TauCeti.ker_cyclicActionCharacter`).

A Galois group acting on the $`n`-th roots of unity, or on a Galois-stable cyclic subgroup of the
torsion of an elliptic curve and on the quotient by it, is an instance; the characters of these
actions are the Galois characters of number theory.

## Main definitions

* {forward}`TauCeti.cyclicActionCharacter`: the character by which $`G` acts on a cyclic group of
  order $`n`.

## Main results

* {forward}`TauCeti.smul_eq_cyclicActionCharacter_nsmul`: $`g \cdot a = \chi(g) \cdot a` for every
  $`a`, $`n \ne 0`.
* {forward}`TauCeti.cyclicActionCharacter_eq_of_smul_eq`: the value is read off any element of order
  $`n`.
* {forward}`TauCeti.ker_cyclicActionCharacter`, {forward}`TauCeti.cyclicActionCharacter_eq_one_iff`:
  the kernel of the character is the kernel of the action.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {A : Type*} [AddGroup A] [DistribMulAction G A] [IsAddCyclic A]
  {n : ℕ}

/-- *The character of an action on a cyclic group.* If {lean}`G` acts by additive automorphisms on a
cyclic group {lean}`A` with {lean}`n` elements, each $`g` acts as multiplication by a unit
$`\chi(g)` of $`\mathbb{Z}/n` ({forward}`TauCeti.smul_eq_cyclicActionCharacter_nsmul`). It is
{name}`DistribMulAction.toAddAut` followed by Mathlib's {name}`ZMod.AddAutEquivUnits`, transported
along an isomorphism $`A \simeq_{+} \mathbb{Z}/n`. -/
noncomputable def cyclicActionCharacter (hA : Nat.card A = n) : G →* (ZMod n)ˣ :=
  ((AddAut.congr (addEquivOfAddCyclicCardEq (hA.trans (Nat.card_zmod n).symm))).trans
    (ZMod.AddAutEquivUnits n)).toMultiplicativeLeft.toMonoidHom.comp (DistribMulAction.toAddAut G A)

/-- The value of the character, through the isomorphism $`A \simeq_{+} \mathbb{Z}/n` used to define
it. -/
private theorem coe_cyclicActionCharacter (hA : Nat.card A = n) (g : G) :
    ((cyclicActionCharacter hA g : (ZMod n)ˣ) : ZMod n) =
      addEquivOfAddCyclicCardEq (hA.trans (Nat.card_zmod n).symm)
        (g • (addEquivOfAddCyclicCardEq (hA.trans (Nat.card_zmod n).symm)).symm 1) := by
  rw [cyclicActionCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AddEquiv.toMultiplicativeLeft_apply_apply, AddEquiv.trans_apply, ZMod.AddAutEquivUnits_apply,
    toMul_ofMul, Units.val_mkOfMulEqOne, AddAut.congr_apply, AddEquiv.trans_apply,
    AddEquiv.trans_apply]
  -- What is left is `Multiplicative.toAdd (DistribMulAction.toAddAut G A g) x = g • x`, the
  -- definition of `DistribMulAction.toAddAut`, for which Mathlib has no rewrite lemma.
  rfl

/-- *The defining equation of the character*: {lean}`g` acts on {lean}`A` as multiplication by the
representative of $`\chi(g)`. -/
theorem smul_eq_cyclicActionCharacter_nsmul [NeZero n] (hA : Nat.card A = n) (g : G) (a : A) :
    g • a = ((cyclicActionCharacter hA g : (ZMod n)ˣ) : ZMod n).val • a := by
  rw [coe_cyclicActionCharacter]
  set e : A ≃+ ZMod n := addEquivOfAddCyclicCardEq (hA.trans (Nat.card_zmod n).symm)
  -- Every element of `A` is a multiple of `e⁻¹ 1`, by its coordinate under `e`.
  have he (b : A) : b = (e b).val • e.symm 1 := by
    rw [← map_nsmul, nsmul_one, ZMod.natCast_zmod_val, AddEquiv.symm_apply_apply]
  calc g • a = g • ((e a).val • e.symm 1) := by rw [← he a]
    _ = (e a).val • g • e.symm 1 := smul_comm _ _ _
    _ = (e a).val • (e (g • e.symm 1)).val • e.symm 1 := by rw [← he]
    _ = (e (g • e.symm 1)).val • (e a).val • e.symm 1 := smul_comm _ _ _
    _ = (e (g • e.symm 1)).val • a := by rw [← he a]

/-- *The character is read off any element of order {lean}`n`*: if $`g \cdot a = c \cdot a` for an
element {lean}`a` of order {lean}`n` and a unit {lean}`c` of $`\mathbb{Z}/n`, then $`\chi(g) = c`.
-/
theorem cyclicActionCharacter_eq_of_smul_eq [NeZero n] (hA : Nat.card A = n) {g : G} {a : A}
    (ha : addOrderOf a = n) {c : (ZMod n)ˣ} (h : g • a = (c : ZMod n).val • a) :
    cyclicActionCharacter hA g = c := by
  rw [smul_eq_cyclicActionCharacter_nsmul hA, nsmul_eq_nsmul_iff_modEq, ha,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact Units.ext h

/-- *The kernel of the character is the kernel of the action.* -/
theorem ker_cyclicActionCharacter (hA : Nat.card A = n) :
    (cyclicActionCharacter (G := G) hA).ker = (MulAction.toPermHom G A).ker := by
  rw [cyclicActionCharacter, MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _)]
  ext g
  simp only [MonoidHom.mem_ker, Equiv.ext_iff]
  -- `Multiplicative.toAdd` is the identity on the underlying automorphism `x ↦ g • x`, which
  -- `simp` does not see through, so both directions are closed up to that unfolding.
  constructor
  · intro h x
    exact DFunLike.congr_fun (congrArg Multiplicative.toAdd h) x
  · intro h
    exact Multiplicative.toAdd.injective (AddEquiv.ext h)

/-- The character is trivial at {lean}`g` exactly when {lean}`g` acts trivially on {lean}`A`. -/
theorem cyclicActionCharacter_eq_one_iff (hA : Nat.card A = n) {g : G} :
    cyclicActionCharacter hA g = 1 ↔ ∀ a : A, g • a = a := by
  rw [← MonoidHom.mem_ker, ker_cyclicActionCharacter, MonoidHom.mem_ker, Equiv.ext_iff]
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq]

end TauCeti
