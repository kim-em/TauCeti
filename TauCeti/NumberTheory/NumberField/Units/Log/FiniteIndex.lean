/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic lattices of subgroups of units

Let $`K` be a number field with $`r_1` real and $`r_2` complex places. The weighted logarithms
$`(\operatorname{mult}(w) \cdot \log w(u))_w` of the units $`u` of $`\mathcal{O} K` lie in the
hyperplane of vectors on the infinite places with coordinate sum zero, and by Dirichlet's unit
theorem they form a full lattice there ({name}`TauCeti.fullUnitLattice`). The logarithmic image
({name}`Subgroup.unitLogLattice`) of a finite-index subgroup $`\Gamma \le (\mathcal{O} K)^x` is
again a full lattice in the sum-zero hyperplane, of rank $`r_1 + r_2 - 1 =`
{name}`NumberField.Units.rank` of $`K`: a positive power of every unit lies in $`\Gamma`, so the
logarithms of $`\Gamma` span the same real subspace as those of all units.

Examples include congruence units and, more generally, units of $`\mathcal{O} K` whose principal
finite ideles lie in an open subgroup, as well as the totally positive subgroups of these units.

## Main results

* {forward}`Subgroup.isFiniteRelIndex_unitLogLattice`: logarithmic images preserve finite relative
  index.
* {forward}`Subgroup.isZLattice_unitLogLattice`: for a subgroup of finite index it is a full
  lattice.
* {forward}`Subgroup.finrank_unitLogLattice`: its rank is then {name}`NumberField.Units.rank` of
  $`K`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent.
  Math. 211 (2018), §8.2.
-/

public noncomputable section

open Module NumberField TauCeti
open scoped NumberField

namespace Subgroup

variable {K : Type*} [Field K] [NumberField K]

/-- If {lean}`Γ` has finite relative index in {lean}`Δ`, their logarithmic lattices also have finite
relative index. -/
theorem isFiniteRelIndex_unitLogLattice (Γ Δ : Subgroup (𝓞 K)ˣ) (h : Γ.IsFiniteRelIndex Δ) :
    Γ.unitLogLattice.toAddSubgroup.IsFiniteRelIndex Δ.unitLogLattice.toAddSubgroup := by
  have hAdd : Γ.toAddSubgroup.IsFiniteRelIndex Δ.toAddSubgroup := by
    simpa only [AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_toAddSubgroup]
      using h.relIndex_ne_zero
  simpa only [toAddSubgroup_unitLogLattice] using hAdd.map (unitLogEmbedding K)

/-- *A subgroup of finite index in the units has a full logarithmic lattice.* For a subgroup
$`\Gamma \le (\mathcal{O} K)^x` of finite index, the weighted logarithms of the units of {lean}`Γ`
form a full lattice in the hyperplane of vectors on the infinite places with coordinate sum zero. -/
instance isZLattice_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    IsZLattice ℝ Γ.unitLogLattice := by
  apply IsZLattice.of_relIndex_ne_zero (L₂ := fullUnitLattice K)
  rw [← unitLogLattice_top K]
  have h := Γ.isFiniteRelIndex_unitLogLattice ⊤ (isFiniteRelIndex_top_iff.mpr inferInstance)
  exact h.relIndex_ne_zero

/-- *The logarithmic lattice of a subgroup of finite index has rank $`r_1 + r_2 - 1`*, the
dimension of the sum-zero hyperplane on the infinite places. -/
theorem finrank_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    finrank ℤ Γ.unitLogLattice = Units.rank K := by
  rw [ZLattice.rank ℝ, (unitLogCoordinates K).finrank_eq, NumberField.Units.finrank_eq_rank]

end Subgroup
