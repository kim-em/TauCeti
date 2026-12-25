/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted slash sum extended over the Hecke ring, on the character space

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance` shows the twisted slash
sum preserves {name (full := TauCeti.functionCharSpace)}`functionCharSpace` and restricts each
double coset to {forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashSumCharEnd`. This file takes
the $`\mathbb{Z}`-linear extension of that assignment over the Hecke ring, exactly as
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring` does for the
unrestricted operator.

It is a separate module from
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance` because the topic is
different — that file is about preservation of the character space, this one is ring-level API —
and it sits _below_
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composition`, which
imports it in order to state the basis-element identity that consumes both this extension and its
own composition theorem.

## Two carriers, neither a specialisation of the other

{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring")}`HeckeRing.GL2.twistedHeckeSlashRingLinearMap`
({module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring`) is the same
{name}`Finsupp.linearCombination` extension of the same per-coset assignment, valued in
{forward_lean}`Module.End ℂ (ℍ → ℂ)`. The two are not interchangeable: the composition results of
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composition` hold only on
the character space, so the carrier is what distinguishes them and neither restricts to the other by
a general principle.

## Main definitions

* {forward}`HeckeRing.GL2.twistedHeckeSlashRingCharLinearMap`: the $`\mathbb{Z}`-linear extension of
  {forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashSumCharEnd` over
  $`\mathbb{T} \Delta_0(N) \Gamma_0(N) \mathbb{Z}`, valued in
  {forward_lean (ns := TauCeti)}`Module.End ℂ (functionCharSpace k χ)`.

## Main results

* {forward}`HeckeRing.GL2.twistedHeckeSlashRingCharLinearMap_apply`: evaluation as a finite sum.
* {forward}`HeckeRing.GL2.twistedHeckeSlashRingCharLinearMap_single`: the value on a basis element
  is the scaled twisted operator of that double coset. With {name}`map_zero`/{name}`map_add` this
  determines the map.

## Provenance

Adapted from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean][TwistedHeckeRing], Chris Birkbeck,
Apache-2.0, {url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]), whose twistedHeckeSumFunction (line
842) is the extension below. The source states it over its own
gamma0TwistedInvariantFunctionSubmodule; this repository's name for that carrier is
{name (full := TauCeti.functionCharSpace)}`functionCharSpace`, and the double-coset indexing and the
{name}`HeckeCosetModule.single` spelling are this repository's, not the source's. The statement
shape follows main's own untwisted
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Ring")}`HeckeRing.GL2.heckeSlashGamma1RingModularFormLinearMap`
({module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Ring`).

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4 (the action of the Hecke ring on automorphic forms).
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.

[TwistedHeckeRing]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn
open scoped MatrixGroups ModularForm HeckeCosetModule

namespace HeckeRing.GL2

variable {N : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) [NeZero N]

/-- The $`\mathbb{Z}`-linear extension of {name}`twistedHeckeSlashSumCharEnd` to formal
$`\mathbb{Z}`-combinations of double cosets of $`\Gamma_0(N)`, on the carrier the twisted sum
preserves.

{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring")}`HeckeRing.GL2.twistedHeckeSlashRingLinearMap`
({Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Ring`)
is the same extension on all of $`\mathbb{H} \to \mathbb{C}`. The two are not interchangeable:
the composition results of
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composition`
are available only on the character space, so the carrier is what distinguishes them, and neither is
a specialisation of the other.

$`\mathbb{T} \Delta H \mathbb{Z}` unfolds to the finitely supported functions
$`\operatorname{HeckeCoset}(\Delta, H, H) \to_0 \mathbb{Z}` carrying the transported module
structure, which is why {name}`Finsupp.linearCombination` applies at this type. -/
noncomputable def twistedHeckeSlashRingCharLinearMap :
    𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →ₗ[ℤ] Module.End ℂ (functionCharSpace k χ) :=
  Finsupp.linearCombination ℤ fun D ↦ twistedHeckeSlashSumCharEnd k χ D

/-- Evaluation of the linear extension as a finite sum over the double cosets in its support. -/
lemma twistedHeckeSlashRingCharLinearMap_apply
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) :
    twistedHeckeSlashRingCharLinearMap k χ T =
      T.sum fun D c ↦ c • twistedHeckeSlashSumCharEnd k χ D :=
  Finsupp.linearCombination_apply (R := ℤ)
    (v := fun D ↦ twistedHeckeSlashSumCharEnd k χ D) T

/-- The value on a basis element is the scaled twisted operator of that double coset. -/
@[simp] lemma twistedHeckeSlashRingCharLinearMap_single
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) (c : ℤ) :
    twistedHeckeSlashRingCharLinearMap k χ (HeckeCosetModule.single ℤ D c) =
      c • twistedHeckeSlashSumCharEnd k χ D :=
  -- As in `twistedHeckeSlashRingLinearMap_single`: `Finsupp.linearCombination_single` does not
  -- apply, since `HeckeCosetModule.single` is a separate, non-exposed `def`.
  (Finsupp.linearCombination_apply (R := ℤ)
    (v := fun D ↦ twistedHeckeSlashSumCharEnd k χ D) _).trans
    (HeckeCosetModule.sum_single_index ℤ (zero_smul _ _))

end HeckeRing.GL2

end
