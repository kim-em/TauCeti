/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard additive character in CM-type coordinates

For $`z` in a number field $`E` and a CM type $`\Phi` of $`E`, the product over $`\varphi \in \Phi`
of the phases $`\exp(w - \operatorname{conj}(w))` with $`w = 2\pi i \varphi(z)` is the standard
finite adelic character $`\psi_f` at the diagonal image of $`z`
({forward}`TauCeti.CMType.prod_exp_sub_conj_eq_finiteAdeleAddChar`). The embeddings in $`\Phi` and
their conjugates together exhaust the complex embeddings of $`E`, so the exponent is
$`2\pi i \operatorname{Tr}_{E/\mathbb{Q}}(z)`. This lets archimedean characters be evaluated on
rational points in finite adelic coordinates. The phase $`\exp(w - \operatorname{conj}(w))` is
{name (scope := "TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction")}`TauCeti.besselAddChar`
applied to $`w`; it is kept inline here because that is the simp-normal form of
{name (scope := "TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction")}`TauCeti.besselAddChar`,
and to avoid importing the Bessel function files.

## References

* The phase and its normalization follow the source's lemma on the product of waves over a simple
  root sum under the adelic-to-infinite map in grh-lean (https://github.com/lsernau/grh-lean, at
  commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
  Anthropic, PBC), in the file
  [grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean][BesselLevelStructure].
* Adapted from [Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784)
  by sqrt-of-2.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BesselLevelStructure]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean
-/

public section

open NumberField Complex
open scoped ComplexConjugate

namespace TauCeti.CMType

/-- At a diagonal point {lean}`z`, the product over a CM type {lean}`Φ` of the phases
$`\exp(w - \operatorname{conj}(w))` with $`w = 2\pi i \varphi(z)` is the standard finite adelic
character of {lean}`z`. -/
theorem prod_exp_sub_conj_eq_finiteAdeleAddChar {E : Type*} [Field E] [NumberField E]
    (Φ : CMType E) (z : E) :
    ∏ φ ∈ (Φ : Set (E →+* ℂ)).toFinite.toFinset,
      exp (2 * Real.pi * I * φ z - conj (2 * Real.pi * I * φ z)) =
      GlobalNumberFields.finiteAdeleAddChar E (algebraMap E _ z) := by
  have h := Φ.typeTrace_add_typeTrace_star_eq_trace z
  rw [typeTrace_star, typeTrace_apply, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    map_sum, eq_ratCast, ← ofReal_ratCast] at h
  rw [← exp_sum, GlobalNumberFields.finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply,
    Real.fourierChar_apply]
  congr 1
  -- Conjugation negates `2πi`, so the sums over `Φ` and its conjugate add up to the trace.
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  linear_combination 2 * Real.pi * I * h

end TauCeti.CMType
