/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Galois
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.Rename

set_option doc.verso true

/-!
# Galois conjugation of Taylor products along cyclotomic frames

A theta product pulled back along the forms of the powers of a root of unity is conjugated
by mapping each univariate Taylor series, conjugating the common scale, and reindexing the
place variables by a single permutation. This calculation is formal: it does not require a
complex automorphism to be continuous and does not identify the conjugates of the individual
theta functions.

This is the factorwise substitution step of the source's lemma that a theta product whose Taylor
expansions at zero agree under the map is jet-conjugate in
[New/Derivatives/Vacuum/IntegralVacuum.lean][IntegralVacuum] of [grh-lean][short-proof] at
[72fead1][grhlean-72fead1].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean

[IntegralVacuum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MvPowerSeries

namespace TauCeti.OneSidedBound.Parameters

/-- Under a complex automorphism fixing the quadratic base, a finite product of Taylor series
substituted along cyclotomic frame forms is obtained by mapping the univariate coefficients,
mapping the common scale, and renaming the place variables by the inverse label permutation.
Natural multiplicities are unchanged. -/
theorem map_prod_subst_zetaLinearSeries (P : Parameters) (s : ℕ) {ι κ : Type*}
    (σ : ℂ ≃ₐ[P.baseField] ℂ) (a : ℂ) (S : Finset κ) (k m : κ → ℕ) (i : κ → ι)
    (F : κ → PowerSeries ℂ) :
    map σ.toRingHom (∏ j ∈ S, ((F j).subst (P.zetaLinearSeries s a (k j) (i j))) ^ m j) =
      rename ((P.hostPlaceLabelPerm s σ).symm.prodCongr (Equiv.refl ι))
        (∏ j ∈ S, ((PowerSeries.map σ.toRingHom (F j)).subst
          (P.zetaLinearSeries s (σ a) (k j) (i j))) ^ m j) := by
  simp only [map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
    P.map_zetaLinearSeries]
  simp only [PowerSeries.subst_def]
  rw [rename_subst _ _ (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)).const]

end TauCeti.OneSidedBound.Parameters
