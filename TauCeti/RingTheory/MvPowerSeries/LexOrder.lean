/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Convolution

import Mathlib.Algebra.Module.Torsion.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient-subspace division for multivariate power series

Let $`K` be a field, $`A` a $`K`-algebra, and $`E` a $`K`-submodule of $`A`. For any variable type
$`\sigma`, multiplying a formal power series
{lean}`fun {σ A : Type} [Ring A] (U : MvPowerSeries σ A) => U` on the left by
{lean}`fun {σ K A : Type} [Field K] [Ring A] [Algebra K A] (D : MvPowerSeries σ K) => MvPowerSeries.map (algebraMap K A) D`
for a nonzero scalar power series {lean}`fun {σ K : Type} [Field K] (D : MvPowerSeries σ K) => D`
preserves and reflects membership of all coefficients in $`E`.

This is the power-series coefficient-membership step of Bosch–Güntzer–Remmert,
_Non-Archimedean Analysis_, §5.3.2, Theorem 1. The reflection direction is the field case of
{name}`MvPowerSeries.coeff_mem_of_coeff_map_mul_mem`, since every quotient of a $`K`-vector space is
torsion-free.

## Main results

* {forward}`MvPowerSeries.forall_coeff_map_mul_mem_iff`: multiplying on the left by a nonzero scalar
  power series preserves and reflects coefficient membership in $`E`.

## References

* S. Bosch, U. Güntzer, and R. Remmert, _Non-Archimedean Analysis_, §5.3.2, Theorem 1.
-/

public section

namespace MvPowerSeries

variable {σ K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Multiplying on the left by a nonzero scalar power series {lean}`D : MvPowerSeries σ K` preserves
and reflects coefficient membership in {lean}`E : Submodule K A`. -/
theorem forall_coeff_map_mul_mem_iff {D : MvPowerSeries σ K} (hD : D ≠ 0)
    {U : MvPowerSeries σ A} {E : Submodule K A} :
    (∀ β, coeff β (MvPowerSeries.map (algebraMap K A) D * U) ∈ E) ↔ ∀ α, coeff α U ∈ E :=
  ⟨coeff_mem_of_coeff_map_mul_mem E hD, coeff_map_mul_mem D⟩

end MvPowerSeries
