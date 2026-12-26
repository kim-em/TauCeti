/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.AdicCompletion.Coefficients.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Regular.RegularSequence

set_option doc.verso true

/-!
# The ℓ-adic integers as coefficients

The principal ideal $`(\mathcal{l})` in $`\mathbb{Z}_{\mathcal{l}}` gives an adic coefficient pair
for every prime $`p \ne \mathcal{l}`. At $`p = \mathcal{l}` the unit condition rules out this pair.

## References

* P. Scholze, _Étale cohomology of diamonds_, §26, pp. 161–162.
-/

public section

namespace TauCeti

variable {p : ℕ}

/-- The ℓ-adic integers with ideal $`(\mathcal{l})` are coefficients exactly away from ℓ. -/
@[simp]
theorem isAdicCoefficientPair_padicInt_span_singleton_iff {ℓ : ℕ} [Fact ℓ.Prime] :
    IsAdicCoefficientPair p (Ideal.span {(ℓ : ℤ_[ℓ])}) ↔ ℓ.Coprime p := by
  have hℓ : ℓ.Prime := Fact.out
  constructor
  · exact fun h ↦ hℓ.coprime_iff_not_dvd.mpr (PadicInt.isUnit_natCast_iff.mp h.isUnit_natCast)
  · intro hcop
    refine ⟨inferInstance, ⟨[ℓ], ?_, Ideal.ofList_singleton _⟩,
      ⟨ℓ, hℓ.pos, hcop, Ideal.mem_span_singleton_self _⟩⟩
    rw [RingTheory.Sequence.isRegular_ring_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      Ideal.ofList_singleton, Ne, Ideal.span_singleton_eq_top]
    exact ⟨PadicInt.isSMulRegular_natCast_p, PadicInt.prime_p.not_isUnit⟩

end TauCeti
