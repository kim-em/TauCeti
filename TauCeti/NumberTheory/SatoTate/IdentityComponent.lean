/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.IdentityComponent
public import TauCeti.NumberTheory.SatoTate.Ambient

import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity component and the component group of a closed subgroup of $`U(d)`

A Sato–Tate group $`G`, a closed subgroup of $`U(d)`, is in general disconnected: its identity
component $`G^0` is a compact connected Lie group, and the finite component group $`G / G^0` records
arithmetic over the base field $`k` (for an abelian variety it is
$`\operatorname{Gal}(k_{\mathrm{conn}} / k)`, where $`k_{\mathrm{conn}}` is the smallest extension
over which the Zariski closure of the $`\mathcal{l}`-adic Galois image becomes connected; in
dimension at most $`3`, $`k_{\mathrm{conn}}` is the field of definition of the endomorphisms). The
moment statistics of $`G` are averages over its components, each weighted by $`1 / c` for
$`c = [G : G^0]` the number of components, and Serre's component-counting theorem reads the event
probabilities of $`G` as such averages. This file sets up $`G^0`, the component group and $`c`.

The identity component {forward_lean}`TauCeti.SatoTate.identityComponent G` is the connected
component of $`1` in $`G`. It is a closed, connected, normal subgroup, and even a characteristic one
({name}`ClosedSubgroup.instCharacteristicConnectedComponentOfOne`); its cosets are the connected
components of $`G` ({name}`Subgroup.smul_connectedComponentOfOne`), and $`G` is connected exactly
when the component group is trivial
({name}`Subgroup.connectedSpace_iff_subsingleton_quotient_connectedComponentOfOne`). Since $`G` is a
Lie group by the closed-subgroup theorem, it is locally path connected
({name}`ClosedSubgroup.instLocallyPathConnectedSpace`), so $`G^0` is open
({name}`isOpen_connectedComponent`) and by compactness the component group
{forward_lean}`TauCeti.SatoTate.componentGroup G` $`= G / G^0` is finite
({name}`Subgroup.finite_quotient_connectedComponentOfOne`). Its order
{forward_lean}`TauCeti.SatoTate.numComponents G` is positive, is $`1` exactly when $`G` is
connected, and is the order of $`G` when $`G` is finite. The normalized Haar measure of $`G^0` is
$`c` times the restriction of the normalized Haar measure of $`G`, pulled back to $`G^0`.

## Main definitions

* {forward}`TauCeti.SatoTate.identityComponent`: the identity component $`G^0`, a subgroup of $`G`.
* {forward}`TauCeti.SatoTate.componentGroup`: the component group $`G / G^0`.
* {forward}`TauCeti.SatoTate.numComponents`: the number $`c = [G : G^0]` of connected components.

## Main results

* {forward}`TauCeti.SatoTate.numComponents_pos`, {forward}`TauCeti.SatoTate.numComponents_ne_zero`,
  {forward}`TauCeti.SatoTate.numComponents_eq_index`: the number of components is positive and is
  the index of $`G^0`.
* {forward}`TauCeti.SatoTate.numComponents_eq_one_iff`: $`G` is connected exactly when it has one
  component.
* {forward}`TauCeti.SatoTate.numComponents_eq_natCard`: a finite $`G` has $`|G|` components.
* {forward}`TauCeti.SatoTate.numComponents_uSpClosed_two`:
  $`\operatorname{USp}(2) = \operatorname{SU}(2)` is connected.
* {forward}`TauCeti.SatoTate.measurableSet_identityComponent`: $`G^0` is a measurable subset of
  $`G`.
* {forward}`TauCeti.SatoTate.haarProb_identityComponent`: the normalized Haar measure of $`G^0` is
  $`c` times the pullback of the normalized Haar measure of $`G`.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §2.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Pointwise

namespace TauCeti.SatoTate

variable {d : ℕ} (G : ClosedSubgroup (U d))

/-- The identity component $`G^0` of a closed subgroup {lean}`G` of $`U(d)`: the connected component
of $`1` in {lean}`G`, as a subgroup of {lean}`G`. -/
abbrev identityComponent : Subgroup G.toSubgroup :=
  Subgroup.connectedComponentOfOne G.toSubgroup

/-- The component group $`G / G^0` of a closed subgroup {lean}`G` of $`U(d)`, the group of its
connected components. It is finite ({name}`Subgroup.finite_quotient_connectedComponentOfOne`). -/
abbrev componentGroup : Type := G.toSubgroup ⧸ identityComponent G

/-- The number $`c = [G : G^0]` of connected components of a closed subgroup {lean}`G` of $`U(d)`,
the order of its component group. -/
def numComponents : ℕ :=
  Nat.card (componentGroup G)

/-- The number of components is the order of the component group. -/
theorem numComponents_def : numComponents G = Nat.card (componentGroup G) := by
  rw [numComponents]

/-- The number of components is the index of the identity component. -/
theorem numComponents_eq_index : numComponents G = (identityComponent G).index := by
  rw [numComponents_def, Subgroup.index_eq_card]

/-- A closed subgroup of $`U(d)` has at least one component. -/
theorem numComponents_pos : 0 < numComponents G :=
  Nat.card_pos

/-- The number of components of a closed subgroup of $`U(d)` is nonzero. -/
@[simp]
theorem numComponents_ne_zero : numComponents G ≠ 0 :=
  (numComponents_pos G).ne'

/-- A closed subgroup of $`U(d)` has exactly one component exactly when it is connected. -/
theorem numComponents_eq_one_iff : numComponents G = 1 ↔ ConnectedSpace G.toSubgroup := by
  rw [Subgroup.connectedSpace_iff_subsingleton_quotient_connectedComponentOfOne, numComponents_def,
    Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- A finite closed subgroup of $`U(d)` has as many components as elements. -/
theorem numComponents_eq_natCard [Finite G.toSubgroup] :
    numComponents G = Nat.card G.toSubgroup := by
  rw [numComponents_eq_index, identityComponent, Subgroup.connectedComponentOfOne_eq_bot,
    Subgroup.index_bot]

/-- $`\operatorname{USp}(2) = \operatorname{SU}(2)` is connected: it has a single component. -/
@[simp]
theorem numComponents_uSpClosed_two : numComponents (uSpClosed 2) = 1 :=
  (numComponents_eq_one_iff _).mpr
    (uSpTwoEquivSU2.symm.surjective.connectedSpace uSpTwoEquivSU2.symm.continuous)

/-- The identity component of a closed subgroup of $`U(d)` is measurable. -/
theorem measurableSet_identityComponent :
    MeasurableSet (identityComponent G : Set G.toSubgroup) :=
  isClosed_connectedComponent.measurableSet

/-- *Haar measure on the identity component.* The normalized Haar measure of $`G^0` is
$`c = [G : G^0]` times the pullback to $`G^0` of the normalized Haar measure of {lean}`G`. -/
theorem haarProb_identityComponent :
    haarProb (identityComponent G) =
      (numComponents G : ℝ≥0∞) • (haarProb G.toSubgroup).comap (identityComponent G).subtype := by
  have : (identityComponent G).subtype.range.FiniteIndex := by
    rw [Subgroup.range_subtype]
    exact Subgroup.finiteIndex_of_finite_quotient
  rw [comap_haarProb_eq_inv_index_smul _ continuous_subtypeVal Subtype.val_injective,
    Subgroup.range_subtype, smul_smul, ← numComponents_eq_index,
    ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),
    one_smul]

end TauCeti.SatoTate

end
