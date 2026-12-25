/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Reading the places of a CM field and their conjugates

Let $`E` be a CM field and let $`\pi : \mathbb{A}_f \to F` read a set $`A` of finite places of $`E`
({name}`TauCeti.ReadsAt` applied to $`O`, $`A` and $`π`). Since the conjugation of $`\mathbb{A}_f`
swaps the components at $`v` and at its conjugate place, $`\pi(\operatorname{star}(z))` reads the
components of $`z` at the conjugates of the places of $`A`. So integrality of a finite adele splits
into three parts: away from $`A \cup \operatorname{conj}(A)`, read by
$`\pi \circ \operatorname{star}`, and read by $`\pi`.

## Main results

* {forward}`TauCeti.ReadsAt.mem_integralAdeles_iff`: a finite adele $`z` is integral exactly when it
  is integral outside $`A \cup \operatorname{conj}(A)`, and $`\pi(\operatorname{star}(z))` and
  $`\pi z` lie in $`O`.

## References

Ported from [New.Exchange.ReadsAt.mem_Ô_iff][Slices-560] in
[src/Lib/Weil/MixedModel/Slices.lean][Slices] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[Slices]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/Slices.lean
[Slices-560]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/Slices.lean#L560
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace ReadsAt

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

/-- *Integrality read in three parts*: a finite adele {lean}`z` is integral exactly when it is
integral at every place outside $`A \cup \operatorname{conj}(A)`, and {lean}`π (star z)` and
{lean}`π z` lie in {lean}`O`. -/
theorem mem_integralAdeles_iff (h : ReadsAt O A π) (z : 𝔸ᶠ[E]) :
    z ∈ integralAdeles (𝓞 E) E ↔
      (∀ v ∈ (A ∪ conjPlace ⁻¹' A)ᶜ, z v ∈ v.adicCompletionIntegers E) ∧ π (star z) ∈ O ∧
        π z ∈ O := by
  have h_star : π (star z) ∈ O ↔ ∀ v ∈ conjPlace ⁻¹' A, z v ∈ v.adicCompletionIntegers E := by
    rw [h.mem_iff, ← IsCMField.star_mem_integralAdeles_iff, star_mul, star_star, star_indicatorOne,
      mul_comm, indicatorOne_mul_mem_integralAdeles_iff]
  rw [h_star, h.mem_iff, indicatorOne_mul_mem_integralAdeles_iff, mem_integralAdeles]
  refine ⟨fun hz ↦ ⟨fun v _ ↦ hz v, fun v _ ↦ hz v, fun v _ ↦ hz v⟩, ?_⟩
  rintro ⟨h_off, h_conj, h_on⟩ v
  by_cases hv : v ∈ A ∪ conjPlace ⁻¹' A
  · exact hv.elim (h_on v) (h_conj v)
  · exact h_off v hv

end ReadsAt

end TauCeti
