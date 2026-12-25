/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Haar.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Haar measure of the higher unit groups

Let $`K` be a nonarchimedean local field whose residue field has $`q` elements, and let
$`d^\times x` $`=` {name}`TauCeti.unitsHaar` $`K` be the Haar measure on $`K^x` giving the units
$`\mathcal{O}[K]^x = U(K,0)` mass one. Each step $`U(K,n)` of the unit filtration is an open
subgroup of the compact group $`U(K,0)`, so its cosets partition $`U(K,0)` into $`[U(K,0) : U(K,n)]`
pieces of equal mass, and $`d^\times x(U(K,n)) = [U(K,0) : U(K,n)]^{-1}`. The index of $`U(K,n+1)`
in $`U(K,0)` is $`(q - 1) q^n`, so $`d^\times x(U(K,n+1)) = ((q - 1) q^n)^{-1}`; for instance
$`d^\times x(1 + 4\mathbb{Z}_2) = 1/2`.

## Main results

* {forward}`TauCeti.unitsHaar_unitFiltration`: $`d^\times x(U(K,n)) = [U(K,0) : U(K,n)]^{-1}`.
* {forward}`TauCeti.unitsHaar_unitFiltration_succ`: $`d^\times x(U(K,n+1)) = ((q - 1) q^n)^{-1}`.
-/

public section

open MeasureTheory Measure ValuativeRel
open scoped ENNReal

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- *The mass of $`U(K,n)`.* The normalized Haar measure $`d^\times x` on $`K^x`, which gives
$`U(K,0) = \mathcal{O}[K]^x` mass one, gives the {lean}`n`-th step of the unit filtration the mass
$`[U(K,0) : U(K,n)]^{-1}`. -/
theorem unitsHaar_unitFiltration (n : ℕ) :
    unitsHaar K (unitFiltration K n) =
      ((unitFiltration K n).relIndex (unitFiltration K 0) : ℝ≥0∞)⁻¹ := by
  have h := Subgroup.measure_inf_eq_inv_relIndex (isCompact_unitFiltration 0)
    (isOpen_unitFiltration n) (unitsHaar K) (unitsHaar_unitFiltration_zero K)
  rwa [inf_eq_left.mpr (unitFiltration_antitone (Nat.zero_le n))] at h

/-- *The mass of $`U(K,n+1)`.* If the residue field of {lean}`K` has $`q` elements, the normalized
Haar measure $`d^\times x` on $`K^x` gives $`U(K,n+1) = 1 + \mathfrak{m}^{n+1}` the mass
$`((q - 1) q^n)^{-1}`. -/
theorem unitsHaar_unitFiltration_succ (n : ℕ) :
    unitsHaar K (unitFiltration K (n + 1)) =
      (((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [unitsHaar_unitFiltration, relIndex_unitFiltration_succ_zero]

end TauCeti
