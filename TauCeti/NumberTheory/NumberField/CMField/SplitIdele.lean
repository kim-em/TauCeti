/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

set_option doc.verso true

/-!
# Norm-one finite ideles at split places of CM fields

At a place distinct from its conjugate, any residue unit lifts to an integral norm-one finite idele
that is $`1` away from the pair. The lift divides the embedded local unit
{name (full := IsDedekindDomain.FiniteAdeleRing.integralUnitsOfAdicCompletion)}`FiniteAdeleRing.integralUnitsOfAdicCompletion`
by its conjugate. Choosing a generator of the residue unit group then gives a scaling whose residue
has order $`\operatorname{Nm}(w) - 1`. By {name}`orderOf_dvd_iff_pow_eq_one`, its $`i`-th power
reduces to $`1` exactly when $`\operatorname{Nm}(w) - 1` divides $`i`.

The generator construction follows the source's lemma on the existence of a scaling at a power of a
valuation in [grh/src/New/UpperBound/Size/ShortColumns.lean][ShortColumns] of lsernau/grh-lean,
revision [72fead1][grhlean-72fead1] (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).

[ShortColumns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

/-- Every residue unit at a split place of a CM number field lifts to an integral finite idele
of norm one that is $`1` away from the place and its conjugate. -/
theorem exists_unitary_integral_idele_reduction_eq {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w)
    (r : (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ) :
    ∃ z : integralUnits (𝓞 E) E, (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → unitsProj E v z = 1) ∧
      w.integralUnitsReduction z = r := by
  obtain ⟨u, rfl⟩ := (w.adicCompletionIntegers E).surjective_unitGroupToResidueFieldUnits r
  let a := integralUnitsOfAdicCompletion E w u
  refine ⟨a / star a, ?_, fun v hv hvc ↦ ?_, ?_⟩
  · rw [Subgroup.coe_div, coe_star_integralUnits, div_eq_mul_inv, Unitary.mul_inv_mem_iff,
      star_star, mul_comm]
  · rw [Subgroup.coe_div, coe_star_integralUnits, coe_integralUnitsOfAdicCompletion]
    exact unitsProj_unitsOfAdicCompletion_div_star_of_ne hv hvc _
  · rw [map_div, w.integralUnitsReduction_integralUnitsOfAdicCompletion,
      w.integralUnitsReduction_star_integralUnitsOfAdicCompletion_of_ne hw.symm, div_one]

/-- At a split place of a CM number field there is an integral norm-one finite idele,
trivial away from the conjugate pair, whose residue has order equal to the absolute norm
of the prime minus one. -/
theorem exists_unitary_integral_idele_residue_generator {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    ∃ z : integralUnits (𝓞 E) E, (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → unitsProj E v z = 1) ∧
      orderOf (w.integralUnitsReduction z) = Ideal.absNorm w.asIdeal - 1 := by
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ)
  obtain ⟨z, hz, hs, hrz⟩ := w.exists_unitary_integral_idele_reduction_eq hw r
  refine ⟨z, hz, hs, ?_⟩
  rw [hrz, hr, Nat.card_units, w.natCard_residueField_adicCompletionIntegers_eq_absNorm]

end IsDedekindDomain.HeightOneSpectrum
