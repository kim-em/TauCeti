/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathbb{Z}`-linear extension of the twisted slash sum

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic` attaches a
$`\mathbb{C}`-linear endomorphism {forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashSumEnd` of
$`\mathbb{H} \to \mathbb{C}` to a single double coset of $`\Gamma_0(N)`, weighting each summand by
the nebentypus character of its own representative. This file extends that assignment
$`\mathbb{Z}`-linearly over the basis of the Hecke ring
$`\mathbb{T} \Delta_0(N) \Gamma_0(N) \mathbb{Z}`, exactly as
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Ring` does for the untwisted
$`\Gamma_1(N)` sum: the extension is {name}`Finsupp.linearCombination` at the coefficient ring
$`\mathbb{Z}`, so linearity in the ring element is inherited rather than reproved — {name}`map_zero`
and {name}`map_add` apply directly, and the one lemma proved here is the value on a basis element.

## This is not yet a ring action, and not yet an operator on the character space

Two things are deliberately absent. Multiplicativity of the extension is Shimura §3.4 and is not
proved here, so what is delivered is the $`\mathbb{Z}`-linear assignment only. And the twisted sum
is _not_ shown here to preserve the $`\chi`-invariant functions
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.functionCharSpace`
({module -checked}`TauCeti.NumberTheory.ModularForms.DiamondOperators`) — that is the pay-off of the
weighting, proved in
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance`; here the
extension lands in {forward_lean}`Module.End ℂ (ℍ → ℂ)`, endomorphisms of _all_ functions.

## Main definitions

* {forward}`HeckeRing.GL2.twistedHeckeSlashRingLinearMap`: the $`\mathbb{Z}`-linear extension of
  {forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashSumEnd` to the Hecke ring.

## Main results

* {forward}`HeckeRing.GL2.twistedHeckeSlashRingLinearMap_single`: the value on a basis element is
  the scaled twisted sum of that double coset. With {name}`map_zero`/{name}`map_add` this determines
  the map.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4 (the action of the Hecke ring on automorphic forms).

Adapted from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean][TwistedHeckeRing], Chris Birkbeck,
Apache-2.0, {url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]), whose twistedHeckeSlashExtGen this
realizes. The source extends by a hand-rolled {name}`Finsupp.sum` and proves additivity separately;
here the extension is a bundled {name}`Finsupp.linearCombination`, so that additivity is
{name}`map_add`.

[TwistedHeckeRing]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn

open scoped MatrixGroups ModularForm HeckeCosetModule

variable {N : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)

namespace HeckeRing.GL2

-- `twistedHeckeSlashSumEnd` needs `[NeZero N]` to know its index type is finite.
variable [NeZero N]

/-- The $`\mathbb{Z}`-linear extension of {name}`twistedHeckeSlashSumEnd` to formal
$`\mathbb{Z}`-combinations of double cosets of $`\Gamma_0(N)`: $`\mathbb{Z}`-linear in the ring
element, but not known to be multiplicative, so this is not yet a ring action.

$`\mathbb{T} \Delta H \mathbb{Z}` unfolds to
$`\operatorname{HeckeCoset}(\Delta, H, H) \to_0 \mathbb{Z}`, the finitely supported functions on
{name}`HeckeCoset`, carrying the transported module structure, which is why
{name}`Finsupp.linearCombination` applies at this type. -/
noncomputable def twistedHeckeSlashRingLinearMap :
    𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →ₗ[ℤ] Module.End ℂ (ℍ → ℂ) :=
  -- Eta-expanded on purpose: `Nebentypus.lean` introduces `[NeZero N]` *after* the double
  -- coset in its `variable` block, so the partial application `twistedHeckeSlashSumEnd k χ`
  -- still expects the instance and does not have the function type `linearCombination` wants.
  Finsupp.linearCombination ℤ fun D ↦ twistedHeckeSlashSumEnd k χ D

/-- The value on a basis element is the scaled twisted slash sum of that double coset. -/
@[simp] lemma twistedHeckeSlashRingLinearMap_single
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
    (c : ℤ) :
    twistedHeckeSlashRingLinearMap k χ (HeckeCosetModule.single ℤ D c) =
      c • twistedHeckeSlashSumEnd k χ D :=
  -- Mirrors `heckeSlashGamma1RingModularFormLinearMap_single`: `Finsupp.linearCombination_single`
  -- does not apply, since `HeckeCosetModule.single` is a separate, non-exposed `def`.
  (Finsupp.linearCombination_apply (R := ℤ) (v := fun D ↦ twistedHeckeSlashSumEnd k χ D) _).trans
    (HeckeCosetModule.sum_single_index ℤ (zero_smul _ _))

end HeckeRing.GL2

end
