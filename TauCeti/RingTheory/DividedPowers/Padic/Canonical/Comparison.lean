/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.DividedPowers.Padic.Basic
public import TauCeti.RingTheory.DividedPowers.Padic.Canonical.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical divided powers on $`p \mathbb{Z}_p` and $`p \operatorname{ZMod}(p^e)`

The canonical divided powers {name}`TauCeti.DividedPowers.spanNatCast` applied to $`p` and a proof
$`h` on $`p A`, defined for every commutative semiring $`A` in which the natural numbers coprime to
$`p` are units, recover the divided powers on $`p \mathbb{Z}_p` and $`p \operatorname{ZMod}(p^e)`
already available.

## Main results

* {forward}`TauCeti.PadicInt.dividedPowers_eq_spanNatCast`: Mathlib's {name}`PadicInt.dividedPowers`
  at $`p` is $`\operatorname{spanNatCast}(p, \_)`.
* {forward}`TauCeti.ZMod.dividedPowers_eq_spanNatCast`: {name}`ZMod.dividedPowers` at $`p` and $`e`
  is $`\operatorname{spanNatCast}(p, \_)`.
-/

public section

namespace TauCeti

/-- Mathlib's divided powers $`x \mapsto x^n / n!` on $`(p) \subset \mathbb{Z}_p` are the canonical
divided powers {name}`TauCeti.DividedPowers.spanNatCast`. -/
theorem PadicInt.dividedPowers_eq_spanNatCast (p : ℕ) [Fact p.Prime] :
    _root_.PadicInt.dividedPowers p =
      DividedPowers.spanNatCast p fun _ hm ↦ _root_.PadicInt.isUnit_natCast_of_coprime hm :=
  DividedPowers.eq_spanNatCast_of_isSMulRegular p _ _root_.PadicInt.isSMulRegular_natCast_p

/-- The divided powers {lean}`ZMod.dividedPowers p e` on $`(p) \subset \operatorname{ZMod}(p^e)`,
induced from $`\mathbb{Z}_p`, are the canonical divided powers
{name}`TauCeti.DividedPowers.spanNatCast`. -/
theorem ZMod.dividedPowers_eq_spanNatCast (p : ℕ) [Fact p.Prime] (e : ℕ) :
    _root_.ZMod.dividedPowers p e = DividedPowers.spanNatCast p
      fun m hm ↦ (_root_.ZMod.isUnit_iff_coprime m (p ^ e)).mpr (hm.symm.pow_right e) :=
  (_root_.ZMod.dividedPowers_unique p e _ <| PadicInt.dividedPowers_eq_spanNatCast p ▸
    DividedPowers.isDPMorphism_spanNatCast p _ _ _).symm

end TauCeti
