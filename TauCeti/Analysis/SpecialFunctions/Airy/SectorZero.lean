/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sector.Zeros
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The zeros of a function in the sector $`\pi/3 < ph z < \pi/2`

The nonreal zeros of $`\operatorname{Bi}` and $`\operatorname{Bi}'` in the upper half-plane lie in
the sector $`\pi/3 < ph z < \pi/2`, where they are listed as $`\beta_1, \beta_2, \ldots` and
$`\beta'_1, \beta'_2, \ldots` in order of increasing modulus (DLMF §9.9(i)). This file defines
{forward}`TauCeti.airySectorZero` as an abbreviation for the general polar-ordered sector-zero
enumeration {forward_lean}`TauCeti.sectorZero (π / 3) (π / 2)`: the $`k`-th zero of
$`f : \mathbb{C} \to \mathbb{C}` in {forward_lean (ns := TauCeti)}`sectorZeros (π / 3) (π / 2) f`
with respect to {name}`Complex.polarLt` (modulus first, then principal argument).

Because {forward (full := TauCeti.airySectorZero)}`airySectorZero` is reducible
({name (full := Lean.Parser.Command.abbrev)}`abbrev`), the general sector-zero API from
{module}`TauCeti.Analysis.Complex.Sector.Zeros` — including {name}`TauCeti.sectorZero_def`,
{name}`TauCeti.sectorZero_zero`, {name}`TauCeti.sectorZero_eq_of_ncard`,
{name}`TauCeti.exists_sectorZero_eq`, {name}`TauCeti.sectorZero_spec_of_le_encard`,
{name}`TauCeti.sectorZero_spec_of_infinite`, {name}`TauCeti.polarLt_sectorZero_of_lt`, and
{name}`TauCeti.norm_sectorZero_le_norm_sectorZero` — applies directly to
{forward (full := TauCeti.airySectorZero)}`airySectorZero` whenever $`f` has finitely many sector
zeros in each closed disc around $`0` and (for attainment or monotonicity) a valid positive index
$`1 \le k` with {forward_lean (ns := TauCeti)}`(k : ℕ∞) ≤ (sectorZeros (π / 3) (π / 2) f).encard`.
For {forward_lean (ns := TauCeti)}`f = airyBi` and {forward_lean (ns := TauCeti)}`f = deriv airyBi`,
that local norm-finiteness hypothesis is supplied by {forward}`TauCeti.finite_airySectorZeros` (via
{name}`TauCeti.finite_sectorZeros_of_differentiable`).

## Main definitions and results

* {forward}`TauCeti.airySectorZero`: the $`k`-th zero ($`k \ge 1`) of $`f` in
  $`\pi / 3 < \arg z < \pi / 2` in {name}`Complex.polarLt` order, defined as
  {forward_lean}`TauCeti.sectorZero (π / 3) (π / 2)`.
* {forward}`TauCeti.finite_airySectorZeros`: for {forward_lean (ns := TauCeti)}`f = airyBi` or
  {forward_lean (ns := TauCeti)}`f = deriv airyBi`, the sector zeros
  {forward_lean}`TauCeti.sectorZeros (π / 3) (π / 2) f` of norm at most $`R` form a finite set.

## References

* NIST Digital Library of Mathematical Functions, §9.9(i), {url}`https://dlmf.nist.gov/9.9`.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- Total polar-ordered selector {lean}`TauCeti.sectorZero (π / 3) (π / 2)` for zeros of {lean}`f`
in the open sector $`\pi / 3 < \arg z < \pi / 2`. When {lean}`f` has finitely many sector zeros in
each closed disc around $`0`, $`1 \le k`, and
{lean}`(k : ℕ∞) ≤ (sectorZeros (π / 3) (π / 2) f).encard`, {lean}`airySectorZero f k` attains its
defining specification ({name}`TauCeti.sectorZero_spec_of_le_encard`). At $`k = 0`,
{lean}`airySectorZero f 0 = airySectorZero f 1` ({name}`TauCeti.sectorZero_zero`). -/
abbrev airySectorZero (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  sectorZero (π / 3) (π / 2) f k

/-- For {lean}`f = airyBi` or {lean}`f = deriv airyBi`, {lean}`f` has at most finitely many sector
zeros of norm $`\le R` in $`\pi / 3 < \arg z < \pi / 2`. -/
theorem finite_airySectorZeros {f : ℂ → ℂ} (hf : f = airyBi ∨ f = deriv airyBi) (R : ℝ) :
    {z ∈ sectorZeros (π / 3) (π / 2) f | ‖z‖ ≤ R}.Finite := by
  rcases hf with rfl | rfl
  · exact finite_sectorZeros_of_differentiable differentiable_airyBi ⟨0, airyBi_zero_ne_zero⟩ R
  · exact finite_sectorZeros_of_differentiable differentiable_airyBi.deriv
      ⟨0, deriv_airyBi_zero_ne_zero⟩ R

end TauCeti
