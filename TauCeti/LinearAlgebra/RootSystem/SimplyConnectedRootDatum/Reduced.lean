/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Reduced
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced
import scripts.DocRoles

set_option doc.verso true

/-!
# Reducedness of the pinned root data

The pinned simply connected root data of types $`A`, $`D`, $`E_6`, $`E_7`, and $`E_8` are reduced.
Their character and cocharacter lattices use different preferred bases, so reducedness is not
obtained by identifying each root with its coroot. Instead, their coordinate constructions all
exhibit a symmetric root--coroot pairing. {name}`RootPairing.isReduced_of_pairing_comm` then rules
out nontrivial multiples among their roots.

These instances supply the reducedness hypothesis needed to apply Mathlib's Geck construction to the
rational scalar extensions of the pinned data. The non-simply-laced cases are supplied by
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced`; the final
theorem here collects all the cases uniformly.

## Main results

* Reducedness results for
  {name (full := TauCeti.DynkinType.typeASimplyConnectedRootDatum)}`DynkinType.typeASimplyConnectedRootDatum`,
  {forward_lean (ns := TauCeti.DynkinType)}`typeDSimplyConnectedRootDatum`,
  {forward_lean (ns := TauCeti.DynkinType)}`e6SimplyConnectedRootDatum`,
  {forward_lean (ns := TauCeti.DynkinType)}`e7SimplyConnectedRootDatum`, and
  {forward_lean (ns := TauCeti.DynkinType)}`e8SimplyConnectedRootDatum`.
* {forward (full := TauCeti.DynkinType.isReduced_simplyConnectedRootDatum)}`DynkinType.isReduced_simplyConnectedRootDatum`:
  the uniform reducedness theorem for every valid Dynkin type.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plates I, IV--VII.
* M. Geck, _On the construction of semisimple Lie algebras and Chevalley groups_.
-/

public section

namespace TauCeti.DynkinType

/-- The pinned simply connected root datum of type {name}`A` is reduced. -/
instance isReduced_typeASimplyConnectedRootDatum (n : ℕ) :
    (typeASimplyConnectedRootDatum n).IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ pairing_typeASimplyConnectedRootDatum_comm

/-- The pinned simply connected root datum of type {name}`D` is reduced. -/
instance isReduced_typeDSimplyConnectedRootDatum (n : ℕ) (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ (pairing_typeDSimplyConnectedRootDatum_comm hn)

/-- The pinned simply connected root datum of type $`E_6` is reduced. -/
instance instIsReducedE6SimplyConnectedRootDatum : e6SimplyConnectedRootDatum.IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ fun i j => by
    simpa only [e6SimplyConnectedRootDatum_pairing] using e6Root_dotProduct_e6Coroot_comm i j

/-- The pinned simply connected root datum of type $`E_7` is reduced. -/
instance instIsReducedE7SimplyConnectedRootDatum : e7SimplyConnectedRootDatum.IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ fun i j => by
    simpa only [e7SimplyConnectedRootDatum_pairing] using e7Root_dotProduct_e7Coroot_comm i j

/-- The pinned simply connected root datum of type $`E_8` is reduced. -/
instance instIsReducedE8SimplyConnectedRootDatum : e8SimplyConnectedRootDatum.IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ fun i j => by
    simpa only [e8SimplyConnectedRootDatum_pairing] using e8Root_dotProduct_e8Coroot_comm i j

/-- *The pinned integral datum is reduced*, uniformly in the valid Dynkin type. -/
theorem isReduced_simplyConnectedRootDatum (t : DynkinType) (ht : t.Valid) :
    (t.simplyConnectedRootDatum ht).IsReduced := by
  cases t with
  | A n =>
      rw [simplyConnectedRootDatum_A]
      exact isReduced_typeASimplyConnectedRootDatum n
  | B n =>
      rw [simplyConnectedRootDatum_B]
      exact instIsReducedTypeBSimplyConnectedRootDatum n
  | C n =>
      rw [simplyConnectedRootDatum_C]
      exact instIsReducedTypeCSimplyConnectedRootDatum n
  | D n =>
      rw [simplyConnectedRootDatum_D]
      exact isReduced_typeDSimplyConnectedRootDatum n (valid_D.mp ht)
  | E6 =>
      rw [simplyConnectedRootDatum_E6]
      exact instIsReducedE6SimplyConnectedRootDatum
  | E7 =>
      rw [simplyConnectedRootDatum_E7]
      exact instIsReducedE7SimplyConnectedRootDatum
  | E8 =>
      rw [simplyConnectedRootDatum_E8]
      exact instIsReducedE8SimplyConnectedRootDatum
  | F4 =>
      rw [simplyConnectedRootDatum_F4]
      exact instIsReducedF4SimplyConnectedRootDatum
  | G2 =>
      rw [simplyConnectedRootDatum_G2]
      exact instIsReducedG2SimplyConnectedRootDatum

end TauCeti.DynkinType
