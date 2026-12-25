/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Haar measure $`d^\times x` on the units of a nonarchimedean local field

Let $`K` be a nonarchimedean local field with ring of integers $`\mathcal{O}[K]`. Its unit group
$`K^x` is a locally compact group, and the units $`\mathcal{O}[K]^\times = \{x \mid v(x) = 1\}` of
the ring of integers form the compact open subgroup {name}`TauCeti.unitFiltration` of $`K` at level
$`0`. This file builds the Haar measure $`d^\times x` on $`K^x` giving $`\mathcal{O}[K]^x` mass one,
the local factor at a finite place of the idelic Haar measure.

The measurable structure on $`K^x` is Mathlib's {name}`Units.instMeasurableSpace`, pulled back along
{name}`Units.val`, the coercion $`K^x \to K`;
it is the Borel structure of $`K^x` by {name}`Units.borelSpace₀`.

## Main declarations

* {forward}`TauCeti.unitsIntegerPositiveCompacts`: the units $`\mathcal{O}[K]^\times`, that is
  {name}`TauCeti.unitFiltration` of $`K` at level $`0`, as a compact subset of $`K^x` with nonempty
  interior.
* {forward}`TauCeti.unitsHaar`: the Haar measure $`d^\times x` on $`K^x` with
  $`d^\times x(\mathcal{O}[K]^\times) = 1` ({forward}`TauCeti.unitsHaar_unitFiltration_zero`).
* {forward}`TauCeti.unitsHaar_eq_iff`: {forward}`TauCeti.unitsHaar` of $`K` is the only σ-finite
  left-invariant measure on $`K^x` giving $`\mathcal{O}[K]^x` mass one.
* {forward}`TauCeti.measureReal_unitFiltration_pos`: every $`U(K,n)` has positive finite mass for
  every Haar measure on $`K^x`.
-/

public section

open MeasureTheory Measure TopologicalSpace

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The units $`\mathcal{O}[K]^\times = \operatorname{unitFiltration}(K, 0)` of the ring of
integers, as a compact subset of $`K^x` with nonempty interior: the normalizing set of the Haar
measure {forward}`TauCeti.unitsHaar`.
-/
noncomputable def unitsIntegerPositiveCompacts : PositiveCompacts Kˣ where
  carrier := unitFiltration K 0
  isCompact' := isCompact_unitFiltration 0
  interior_nonempty' := ⟨1, by rw [(isOpen_unitFiltration 0).interior_eq]; exact one_mem _⟩

@[simp]
theorem coe_unitsIntegerPositiveCompacts :
    (unitsIntegerPositiveCompacts K : Set Kˣ) = unitFiltration K 0 :=
  (rfl)

variable [MeasurableSpace K] [BorelSpace K]

omit [BorelSpace K] in
variable {K} in
/-- Every step $`U(K,n)` of the unit filtration has positive finite mass for a Haar measure on
$`K^x`: it is a compact open subgroup. -/
theorem measureReal_unitFiltration_pos (ν : Measure Kˣ) [ν.IsHaarMeasure] (n : ℕ) :
    0 < ν.real (unitFiltration K n) :=
  ENNReal.toReal_pos ((isOpen_unitFiltration n).measure_ne_zero ν ⟨1, one_mem _⟩)
    (isCompact_unitFiltration n).measure_lt_top.ne

/-- *The normalized Haar measure $`d^\times x` on $`K^x`*: the Haar measure of the locally compact
group $`K^x` giving the units $`\mathcal{O}[K]^x` of the ring of integers mass one. -/
noncomputable def unitsHaar : Measure Kˣ :=
  haarMeasure (unitsIntegerPositiveCompacts K)

instance isHaarMeasure_unitsHaar : (unitsHaar K).IsHaarMeasure :=
  isHaarMeasure_haarMeasure _

/-- The normalized Haar measure gives the units
$`\mathcal{O}[K]^\times = \operatorname{unitFiltration}(K, 0)` of the ring of integers mass one. -/
theorem unitsHaar_unitFiltration_zero : unitsHaar K (unitFiltration K 0) = 1 :=
  coe_unitsIntegerPositiveCompacts K ▸ haarMeasure_self

/-- The normalized Haar measure is characterized by its normalization: a σ-finite left-invariant
measure on $`K^x` equals {lean}`TauCeti.unitsHaar K` exactly when it gives $`\mathcal{O}[K]^x` mass
one. -/
theorem unitsHaar_eq_iff (μ : Measure Kˣ) [SigmaFinite μ] [IsMulLeftInvariant μ] :
    unitsHaar K = μ ↔ μ (unitFiltration K 0) = 1 :=
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  haarMeasure_eq_iff (unitsIntegerPositiveCompacts K) μ

end TauCeti
