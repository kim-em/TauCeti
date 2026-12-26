/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
public import TauCeti.RingTheory.Dagger.WeakCompletion.Completion
public import TauCeti.RingTheory.Dagger.WeakCompletion.Noetherian
import TauCeti.RingTheory.Dagger.WeakCompletion.Jacobson
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithful flatness of the adic completion over the weak completion

Let $`O` be a commutative ring, $`\pi : O`, and $`S` a finitely generated $`O`-algebra whose weak
completion $`S^\dagger` is noetherian (for instance, when $`O` is the noetherian valuation unit ball
$`K^\circ` of a complete ultrametric field $`K` and $`0 < \|\pi\| < 1`). Then the canonical
inclusion $`S^\dagger \to S^\wedge` into the $`\pi`-adic completion is faithfully flat.

The proof combines three ingredients:
1. The $`\pi`-adic completion of $`S^\dagger` is isomorphic to $`S^\wedge` as an
   $`S^\dagger`-algebra
   ({name (full := TauCeti.Dagger.weakCompletion.adicCompletionEquiv)}`adicCompletionEquiv`),
   without any noetherian hypothesis.
2. Because $`S^\dagger` is noetherian, its $`\pi`-adic completion is flat over $`S^\dagger`.
3. Because $`\pi` lies in the Jacobson radical of $`S^\dagger`
   ({name (full := TauCeti.Dagger.weakCompletion.algebraMap_mem_jacobson)}`algebraMap_mem_jacobson`),
   flatness upgrades to faithful flatness ({name}`AdicCompletion.faithfullyFlat_of_le_jacobson`).

As an immediate consequence, flatness of $`S^\dagger` over $`O` is equivalent to flatness of
$`S^\wedge` over $`O`, and when $`O` is noetherian, flatness of $`S` over $`O` implies flatness of
$`S^\dagger` over $`O`.

## Main results

* {forward}`TauCeti.Dagger.weakCompletion.faithfullyFlat_piAdicCompletion`: $`S^\wedge` is
  faithfully flat over $`S^\dagger` whenever $`S^\dagger` is noetherian.
* {forward}`TauCeti.Dagger.weakCompletion.flat_iff_flat_piAdicCompletion`: when $`S^\dagger` is
  noetherian, $`S^\dagger` is flat over $`O` iff $`S^\wedge` is flat over $`O`.
* {forward}`TauCeti.Dagger.weakCompletion.flat_of_flat`: if $`O` and $`S^\dagger` are noetherian and
  $`S` is flat over $`O`, then $`S^\dagger` is flat over $`O`.
* {forward}`TauCeti.Dagger.weakCompletion.faithfullyFlat_piAdicCompletion_unitClosedBall` and
  {forward}`TauCeti.Dagger.weakCompletion.flat_of_flat_unitClosedBall`: specializations over the
  noetherian valuation unit ball $`K^\circ` of a complete ultrametric field $`K` for
  $`\pi \in K^\circ` with $`0 < \|(\pi : K)\| < 1`.

## References

* P. Monsky and G. Washnitzer, _Formal cohomology. I_, Ann. of Math. 88 (1968), §2, Theorem 2.2.
* M. van der Put, _The cohomology of Monsky and Washnitzer_, Mém. Soc. Math. France 23 (1986),
  §2, (2.1.3).
* H. Matsumura, _Commutative Ring Theory_, Theorem 8.14 (faithful flatness of adic completion
  along an ideal in the Jacobson radical).
-/

public section

namespace TauCeti.Dagger.weakCompletion

section General

variable {O : Type*} [CommRing O] (π : O) (S : Type*) [CommRing S] [Algebra O S]
  [Algebra.FiniteType O S]

/-- When the weak completion $`S^\dagger` is noetherian, the ambient {lean}`π`-adic completion
$`S^\wedge` is faithfully flat over $`S^\dagger`. -/
instance faithfullyFlat_piAdicCompletion [IsNoetherianRing (weakCompletion π S)] :
    Module.FaithfullyFlat (weakCompletion π S) (piAdicCompletion π S) := by
  have : Module.FaithfullyFlat (weakCompletion π S) (piAdicCompletion π (weakCompletion π S)) :=
    AdicCompletion.faithfullyFlat_of_le_jacobson (span_algebraMap_le_jacobson π S)
  exact Module.FaithfullyFlat.of_linearEquiv (weakCompletion π S)
    (piAdicCompletion π (weakCompletion π S)) (adicCompletionEquiv π S).symm.toLinearEquiv

/-- When $`S^\dagger` is noetherian, flatness of $`S^\dagger` over {lean}`O` is equivalent to
flatness of the {lean}`π`-adic completion $`S^\wedge` over {lean}`O`. -/
theorem flat_iff_flat_piAdicCompletion [IsNoetherianRing (weakCompletion π S)] :
    Module.Flat O (weakCompletion π S) ↔ Module.Flat O (piAdicCompletion π S) :=
  Module.Flat.iff_of_faithfullyFlat O (weakCompletion π S) (piAdicCompletion π S)

/-- If both {lean}`O` and $`S^\dagger` are noetherian and {lean}`S` is flat over {lean}`O`, then
$`S^\dagger` is flat over {lean}`O`. -/
theorem flat_of_flat [IsNoetherianRing O] [IsNoetherianRing (weakCompletion π S)]
    [Module.Flat O S] : Module.Flat O (weakCompletion π S) := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  have : Module.Flat O (piAdicCompletion π S) := .trans O S (piAdicCompletion π S)
  exact (flat_iff_flat_piAdicCompletion π S).mpr inferInstance

end General

section UnitClosedBall

variable {K S : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing S] [Algebra (Subring.unitClosedBall K) S]
  [Algebra.FiniteType (Subring.unitClosedBall K) S]

local notation "O" => Subring.unitClosedBall K

/-- Over the noetherian valuation unit ball $`K^\circ` of a complete ultrametric field {lean}`K`
with $`\pi \in K^\circ` satisfying $`0 < \|(\pi : K)\| < 1`, the {lean}`π`-adic completion
$`S^\wedge` of any finitely generated $`K^\circ`-algebra {lean}`S` is faithfully flat over its weak
completion $`S^\dagger`. -/
theorem faithfullyFlat_piAdicCompletion_unitClosedBall [IsNoetherianRing O] {π : O}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Module.FaithfullyFlat (weakCompletion π S) (piAdicCompletion π S) := by
  have := isNoetherianRing (S := S) hπ hπ1
  infer_instance

/-- Over the noetherian valuation unit ball $`K^\circ` of a complete ultrametric field {lean}`K`
with $`\pi \in K^\circ` satisfying $`0 < \|(\pi : K)\| < 1`, the {lean}`π`-adic weak completion
$`S^\dagger` of a flat finitely generated $`K^\circ`-algebra {lean}`S` is flat over $`K^\circ`. -/
theorem flat_of_flat_unitClosedBall [IsNoetherianRing O] [Module.Flat O S] {π : O}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Module.Flat O (weakCompletion π S) := by
  have := isNoetherianRing (S := S) hπ hπ1
  exact flat_of_flat π S

end UnitClosedBall

end TauCeti.Dagger.weakCompletion
