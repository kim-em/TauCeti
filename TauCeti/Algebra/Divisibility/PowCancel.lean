/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Regular.Basic

import Mathlib.Algebra.Divisibility.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Cancelling powers in divisibility relations

Two elementary monoid-level divisibility lemmas for cancelling a power factor $`q^k` and
iterating single-factor divisibility descent along a monoid homomorphism to powers $`y^m`.

## Main results

* {forward}`TauCeti.dvd_of_dvd_pow_mul`: if $`y \mid q \cdot x \to y \mid x` for all $`x`, then
  $`y \mid q^k \cdot a` implies $`y \mid a`.
* {forward}`MonoidHom.pow_dvd_of_map_dvd_pow_mul`: if $`\varphi y` is left-regular and
  $`\varphi(y) \mid \varphi(E^k \cdot a) \to y \mid a` for all $`k` and $`a`, then
  $`\varphi(y^m) \mid \varphi(E^k \cdot a)` implies $`y^m \mid a`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC): [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings] (the source's lemma
New.Period.dvd\_of\_dvd\_prime\_pow\_mul) and [src/Lib/PadicHodge/RadiusLemma.lean][RadiusLemma]
(the source's lemma New.Lift.Chart.tau\_pow\_dvd\_of\_dvd\_E\_pow\_mul).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
[RadiusLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/RadiusLemma.lean
-/

public section

/-- Cancels a power $`q^k` from $`y \mid q^k \cdot a` whenever $`y \mid q \cdot x` implies
$`y \mid x`. -/
theorem TauCeti.dvd_of_dvd_pow_mul {R : Type*} [Monoid R] {q y a : R} {k : ℕ}
    (hreg : ∀ x, y ∣ q * x → y ∣ x) (h : y ∣ q ^ k * a) : y ∣ a := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc] at h; exact ih (hreg _ h)

/-- Iterates a single-factor divisibility descent {lean}`φ y ∣ φ (E ^ k * a) → y ∣ a` to powers
$`y^m` when {lean}`φ y` is left-regular. -/
theorem MonoidHom.pow_dvd_of_map_dvd_pow_mul {R B : Type*} [CommMonoid R] [Monoid B]
    (φ : R →* B) {y E : R} (hy : IsLeftRegular (φ y))
    (hstep : ∀ {k : ℕ} {a : R}, φ y ∣ φ (E ^ k * a) → y ∣ a)
    {m k : ℕ} {a : R} (hdvd : φ (y ^ m) ∣ φ (E ^ k * a)) : y ^ m ∣ a := by
  induction m generalizing a with
  | zero => exact pow_zero y ▸ one_dvd a
  | succ m ih =>
    obtain ⟨b, rfl⟩ := hstep ((map_dvd φ (dvd_pow_self y m.succ_ne_zero)).trans hdvd)
    rw [pow_succ']
    refine mul_dvd_mul_left y (ih ?_)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, hy ?_⟩
    rw [pow_succ', mul_left_comm (E ^ k) y b] at hc
    simpa only [map_mul, mul_assoc] using hc
