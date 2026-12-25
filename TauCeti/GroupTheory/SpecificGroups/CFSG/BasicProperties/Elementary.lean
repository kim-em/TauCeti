/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness and simplicity of the cyclic and alternating groups on the classification list

The classification list {name}`TauCeti.CFSGIndex` has two elementary families. The cyclic index
{name}`TauCeti.CFSGIndex.cyclic` applied to $`p` and a primality proof $`hp` carries the group
{forward_lean}`Multiplicative (ZMod p)` for a prime $`p`, and the alternating index
{name}`TauCeti.CFSGIndex.alternating` applied to $`n` and a proof $`hn` of $`5 \le n` carries
Mathlib's {forward_lean}`alternatingGroup (Fin n)` for $`5 \le n`. This file proves that both
carriers, read through the dispatcher {name}`TauCeti.CFSGIndex.Group`, are finite and simple.

The cyclic carrier has exactly $`p` elements, so it is simple by Mathlib's prime-cardinality
criterion {name}`isSimpleGroup_of_prime_card`; the alternating carrier is simple by Mathlib's
{name}`alternatingGroup.isSimpleGroup`, which applies because {forward_lean}`Fin n` has $`n \ge 5`
elements. In both cases the only input is the proof field recorded by the index itself.

## Main results

* {forward}`TauCeti.CFSGIndex.finite_cyclic`, {forward}`TauCeti.CFSGIndex.isSimpleGroup_cyclic`: the
  carrier of a cyclic index is finite and simple, and {forward}`TauCeti.CFSGIndex.natCard_cyclic`
  records its order $`p`.
* {forward}`TauCeti.CFSGIndex.isSimpleGroup_alternating`: the carrier of an alternating index is
  simple. Its finiteness needs no separate statement: instance search finds it through Mathlib's
  finiteness of {forward_lean}`alternatingGroup (Fin n)`.
-/

public section

namespace TauCeti.CFSGIndex

variable (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 5 ≤ n)

/-- The carrier of the cyclic index $`C_p` has exactly {lean}`p` elements. -/
theorem natCard_cyclic : Nat.card (cyclic p hp).Group = p :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

/-- *The carrier of a cyclic index is finite.* -/
instance finite_cyclic : Finite (cyclic p hp).Group :=
  Nat.finite_of_card_ne_zero <| by rw [natCard_cyclic]; exact hp.ne_zero

/-- *The carrier of a cyclic index is simple*, because its order is the prime {lean}`p`. -/
theorem isSimpleGroup_cyclic : IsSimpleGroup (cyclic p hp).Group :=
  isSimpleGroup_of_prime_card (hp := ⟨hp⟩) (natCard_cyclic p hp)

/-- *The carrier of an alternating index is simple*, because its degree is at least five. -/
theorem isSimpleGroup_alternating : IsSimpleGroup (alternating n hn).Group :=
  alternatingGroup.isSimpleGroup (by simpa using hn)

end TauCeti.CFSGIndex

end
