/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import scripts.DocRoles

set_option doc.verso true

/-!
# Multivariate power series over a regular local ring

Power series in finitely many variables over a regular local ring form a regular local ring:
$`R[\![X_0, \ldots, X_n]\!]` is power series in one variable over $`R[\![X_0, \ldots, X_{n-1}]\!]`
({name}`MvPowerSeries.finSuccEquiv`), so this follows by induction from the one-variable case
{name}`TauCeti.PowerSeries.isRegularLocalRing`. Any finite type of variables is then reached by
renaming the variables. Over a discrete valuation ring $`O`, for instance,
$`O[\![X_0, \ldots, X_{n-1}]\!]` is a regular local ring of dimension $`n + 1`; quotients of it by a
single element of the maximal ideal outside its square are again regular, hence domains.

## Main results

* {forward}`TauCeti.MvPowerSeries.isRegularLocalRing`: {forward_lean}`MvPowerSeries σ R` is a
  regular local ring for every finite type $`\sigma` whenever $`R` is.
* {forward}`TauCeti.MvPowerSeries.ringKrullDim_succ_le_ringKrullDim_mvPowerSeries`: with at least
  one variable, $`\dim R + 1 \le \dim R[\![X_i]\!]` over any commutative ring $`R`.
* {forward}`TauCeti.MvPowerSeries.ringKrullDim_pos`: over a nontrivial ring,
  {forward_lean}`MvPowerSeries σ R` has positive dimension when there is at least one variable.

## References

* H. Matsumura, _Commutative Ring Theory_, §14 and §15.
-/

public section

namespace TauCeti.MvPowerSeries

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- Power series in the variables {lean}`Fin n`, by induction on {lean}`n`. -/
private theorem isRegularLocalRing_fin (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => exact .of_ringEquiv (_root_.MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    exact .of_ringEquiv (_root_.MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv

/-- *Power series in finitely many variables over a regular local ring form a regular local
ring.* -/
instance isRegularLocalRing (σ : Type*) [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) :=
  have := isRegularLocalRing_fin (R := R) (Nat.card σ)
  .of_ringEquiv (_root_.MvPowerSeries.renameEquiv R (Finite.equivFin σ).symm).toRingEquiv

/-- With at least one variable, $`\dim R + 1 \le \dim R[\![X_i]\!]`: the constant coefficient is a
surjection onto {lean}`R` whose kernel contains the nonzero divisor {name}`MvPowerSeries.X` $`i`.
This is the multivariate analogue of Mathlib's
{name}`ringKrullDim_succ_le_ringKrullDim_powerseries`. -/
theorem ringKrullDim_succ_le_ringKrullDim_mvPowerSeries (R σ : Type*) [CommRing R] [Nonempty σ] :
    ringKrullDim R + 1 ≤ ringKrullDim (MvPowerSeries σ R) :=
  ringKrullDim_succ_le_of_surjective _root_.MvPowerSeries.constantCoeff
    (⟨_root_.MvPowerSeries.C ·, _root_.MvPowerSeries.constantCoeff_C _⟩)
    (_root_.MvPowerSeries.X_mem_nonZeroDivisors (i := Classical.arbitrary σ))
    (_root_.MvPowerSeries.constantCoeff_X _)

/-- Power series in at least one variable over a nontrivial ring have positive Krull dimension. -/
theorem ringKrullDim_pos (R σ : Type*) [CommRing R] [Nontrivial R] [Nonempty σ] :
    0 < ringKrullDim (MvPowerSeries σ R) :=
  (zero_lt_one.trans_le (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial)).trans_le
    (ringKrullDim_succ_le_ringKrullDim_mvPowerSeries R σ)

end TauCeti.MvPowerSeries
