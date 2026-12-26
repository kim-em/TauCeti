/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Separable-closedness instances on residue fields

This file provides {name}`IsSepClosed` instances for residue fields of local rings and fields,
complementing {module}`Mathlib.RingTheory.LocalRing.ResidueField.Instances`:

* {forward}`TauCeti.IsLocalRing.isSepClosed_maximalIdeal_residueField`: if
  {name}`IsLocalRing.ResidueField` of $`S` is separably closed, so is the prime residue field
  {name}`Ideal.ResidueField` of {name}`IsLocalRing.maximalIdeal` of $`S`.
* {forward}`TauCeti.Field.isSepClosed_residueField`: the residue field
  $`\operatorname{ResidueField}(K)` of a separably closed field $`K` is separably closed.
-/

public section

namespace TauCeti

/-- Over a local ring {lean}`S` whose residue field {lean}`IsLocalRing.ResidueField S` is separably
closed, the prime residue field {lean}`(IsLocalRing.maximalIdeal S).ResidueField` at the maximal
ideal is separably closed. -/
instance IsLocalRing.isSepClosed_maximalIdeal_residueField (S : Type*) [CommRing S]
    [_root_.IsLocalRing S] [IsSepClosed (_root_.IsLocalRing.ResidueField S)] :
    IsSepClosed (_root_.IsLocalRing.maximalIdeal S).ResidueField :=
  .of_ringEquiv (IsLocalRing.maximalIdealResidueFieldAlgEquiv S).symm.toRingEquiv

/-- The residue field of a separably closed field is separably closed; together with
{name (scope := "Mathlib.RingTheory.Henselian")}`Field.henselian` and
{name (scope := "TauCeti.RingTheory.Henselian.Strict")}`TauCeti.IsStrictlyHenselianLocalRing.of_isSepClosed`,
this makes every separably closed field strictly henselian. -/
instance Field.isSepClosed_residueField (K : Type*) [Field K] [IsSepClosed K] :
    IsSepClosed (_root_.IsLocalRing.ResidueField K) :=
  .of_ringEquiv (RingEquiv.ofBijective (_root_.IsLocalRing.residue K)
    ⟨(_root_.IsLocalRing.residue K).injective, _root_.IsLocalRing.residue_surjective⟩)

end TauCeti
