/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
public import TauCeti.Data.Fin.Sum
import TauCeti.RingTheory.MvPowerSeries.Rename
import scripts.DocRoles

set_option doc.verso true

/-!
# The addition series presented over {lean}`Fin 2`

{name}`WeierstrassCurve.formalAdd` is indexed by {lean}`Unit ⊕ Unit`, one variable per chord
parameter, which is the shape every series-level lemma about it is stated in. Mathlib's
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup`, by contrast, carries a
power series in {forward_lean}`MvPowerSeries (Fin 2) R`. This file transports the two linear
coefficients along the reindexing {name}`TauCeti.unitSumUnitEquivFinTwo`.

Those two are the linear $`X`-coefficient and linear $`Y`-coefficient fields of the
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup` structure built by
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic")}`WeierstrassCurve.formalGroup`.
The constant coefficient is discharged directly by {tactic}`simp`, while associativity is
transported at the construction site by the general
{name}`MvPowerSeries.rename_unitSumUnitEquivFinTwo_assoc` theorem.

{name}`WeierstrassCurve.formalAdd` over {lean}`Unit ⊕ Unit` stays the working object: nothing here
re-founds it over {lean}`Fin 2`, and the {lean}`Fin 2` presentation is not a second public spelling
of the addition series — it exists to be the underlying power series field of that structure.

## Main results

* {forward}`WeierstrassCurve.coeff_single_zero_rename_unitSumUnitEquivFinTwo_formalAdd` and
  {forward}`WeierstrassCurve.coeff_single_one_rename_unitSumUnitEquivFinTwo_formalAdd`:
  the two linear coefficients.

## Provenance

No external source. Michael Stoll's development states the group law over {name}`Unit`-indexed sums
throughout and bundles it into his own formal group law structure, so the reindexing has no
counterpart there; it is the cost of refounding on Mathlib's
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup`, whose
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic") (full := FormalGroup.assoc)}`assoc` field is
stated over {lean}`Fin 2`.
-/

public section

namespace WeierstrassCurve

open MvPowerSeries Filter Finsupp TauCeti

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The linear coefficient of the reindexed addition series in the variable $`0` is $`1` — the
linear $`X`-coefficient field. -/
@[simp]
theorem coeff_single_zero_rename_unitSumUnitEquivFinTwo_formalAdd :
    coeff (single (0 : Fin 2) 1)
      (rename unitSumUnitEquivFinTwo (formalAdd W)) = 1 := by
  have h := coeff_single_rename unitSumUnitEquivFinTwo.toEmbedding (formalAdd W) (Sum.inl ()) 1
  simpa using h.trans (coeff_single_inl_formalAdd W)

/-- The linear coefficient of the reindexed addition series in the variable $`1` is $`1` — the
linear $`Y`-coefficient field. -/
@[simp]
theorem coeff_single_one_rename_unitSumUnitEquivFinTwo_formalAdd :
    coeff (single (1 : Fin 2) 1)
      (rename unitSumUnitEquivFinTwo (formalAdd W)) = 1 := by
  have h := coeff_single_rename unitSumUnitEquivFinTwo.toEmbedding (formalAdd W) (Sum.inr ()) 1
  simpa using h.trans (coeff_single_inr_formalAdd W)

end WeierstrassCurve
