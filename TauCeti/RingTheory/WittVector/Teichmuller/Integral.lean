/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of Teichmüller lifts

If an element $`x` of a commutative ring satisfies $`x^m = x` for some $`m > 1`, then its
Teichmüller lift {name}`WittVector.teichmuller` applied to $`p` and $`x` is annihilated by the monic
polynomial $`X^m - X \in \mathbb{Z}[X]` and is therefore integral over $`\mathbb{Z}`. In particular,
every Teichmüller lift of an element integral over a finite field is integral over $`\mathbb{Z}`.

## Main results

* {forward}`WittVector.isIntegral_teichmuller_of_pow_eq_self`: if $`x^m = x` with $`1 < m` in a
  commutative ring $`R`, then {name}`WittVector.teichmuller` applied to $`p` and $`x` is integral
  over $`\mathbb{Z}`.
* {forward}`WittVector.isIntegral_teichmuller_of_isIntegral`: every Teichmüller lift of an element
  integral over a finite field is integral over $`\mathbb{Z}`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file src/Lib/LocalGL/Green/FaithfulCharacter.lean (the source's lemma on the existence of an
  injective multiplicative character), factored out and generalized from {name}`AlgebraicClosure` of
  $`k` to arbitrary commutative rings with $`x^m = x` and arbitrary elements integral over a finite
  field.
-/

public section

namespace WittVector

/-- If $`x^m = x` with $`1 < m` in a commutative ring {lean}`R`, then the Teichmüller lift
{lean}`WittVector.teichmuller p x` is integral over $`\mathbb{Z}`. -/
theorem isIntegral_teichmuller_of_pow_eq_self {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    {x : R} {m : ℕ} (hm : 1 < m) (hx : x ^ m = x) : IsIntegral ℤ (teichmuller p x) :=
  TauCeti.isIntegral_of_pow_eq_self hm.ne' (by rw [← map_pow, hx])

/-- Every Teichmüller lift of an element integral over a finite field is integral over
$`\mathbb{Z}`. -/
theorem isIntegral_teichmuller_of_isIntegral {k K : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] {x : K} (hx : IsIntegral k x) :
    IsIntegral ℤ (teichmuller p x) := by
  let F := IntermediateField.adjoin k ({x} : Set K)
  have : Finite F :=
    Module.finite_iff_finite.mp (IntermediateField.adjoin.finiteDimensional hx)
  let x' : F := ⟨x, IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  have hx' : x ^ Nat.card F = x := by
    simpa only [IntermediateField.coe_pow] using
      congrArg (fun a : F ↦ (a : K)) (TauCeti.pow_natCard x')
  exact isIntegral_teichmuller_of_pow_eq_self p Finite.one_lt_card hx'

end WittVector
