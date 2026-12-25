/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Primes of $`p`-adic embeddings under the Galois group

Let $`\sigma`, a ring homomorphism from $`E` to $`F`, be an embedding of a number field into a
normed division ring over $`\mathbb{Q}_p`. Precomposing $`\sigma` with an automorphism $`g` of $`E`
moves its prime $`v_{\sigma}` to $`g^{-1} \cdot v_{\sigma}`.

Fix $`\iota`, a ring homomorphism from $`\mathbb{C}` to $`F`. For a Galois number field $`E`, the
Galois group permutes the complex embeddings $`\tau` simply transitively and the primes above $`p`
transitively, so every prime above $`p` is the prime of some $`\iota \circ \tau`. If $`p` splits
completely, the decomposition groups are trivial and $`\tau \mapsto v_{\iota \circ \tau}` is a
bijection from the complex embeddings onto the primes above $`p`.

## Main results

* {forward}`RingHom.asIdeal_padicPrime_comp_algEquiv`:
  $`v_{\sigma \circ g} = g^{-1} \cdot v_{\sigma}`.
* {forward}`RingHom.padicPrime_comp_injective`: over a completely split prime $`p` of a Galois
  number field, distinct complex embeddings $`\tau` give distinct primes of $`\iota \circ \tau`.
* {forward}`RingHom.exists_padicPrime_comp_eq`: every prime above $`p` is the prime of some
  $`\iota \circ \tau`.

## References

{forward}`RingHom.asIdeal_padicPrime_comp_algEquiv` has the statement of the lemma of the same name
in the closed Tau Ceti pull request [#49079](https://github.com/TauCetiProject/TauCeti/pull/49079).
-/

public section

open Ideal IsDedekindDomain NumberField MulAction
open scoped Pointwise

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedDivisionRing F]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- *The prime of an embedding precomposed with an automorphism.* The prime of $`\sigma \circ g` is
the translate by $`g^{-1}` of the prime of {lean}`σ`. -/
theorem asIdeal_padicPrime_comp_algEquiv (σ : E →+* F) (g : Gal(E/ℚ)) :
    ((σ.comp (g : E →+* E)).padicPrime p).asIdeal = g⁻¹ • (σ.padicPrime p).asIdeal := by
  ext x
  rw [asIdeal_padicPrime_comp, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  simp only [mem_padicPrime_iff, RingOfIntegers.mapRingHom_apply, RingOfIntegers.coe_smul',
    AlgEquiv.smul_def, RingHom.coe_coe]

variable (ι : ℂ →+* F)

/-- *Distinct embeddings induce distinct primes.* If {lean}`p` splits completely in a Galois number
field {lean}`E`, then $`\tau \mapsto v_{\iota \circ \tau}` is injective on the complex embeddings of
{lean}`E`. -/
theorem padicPrime_comp_injective [IsGalois ℚ E]
    (hp : ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) :
    Function.Injective fun τ : E →+* ℂ ↦ (ι.comp τ).padicPrime p := by
  intro τ τ' h
  obtain ⟨σ, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ τ'
    (Subsingleton.elim _ _)
  have hstab := (ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ E (span {(p : ℤ)})
    ((ι.comp τ).padicPrime p).asIdeal).mp hp
  have hg : σ.symm⁻¹ ∈ stabilizer Gal(E/ℚ) ((ι.comp τ).padicPrime p).asIdeal := by
    rw [mem_stabilizer_iff, ← asIdeal_padicPrime_comp_algEquiv, RingHom.comp_assoc]
    exact congrArg HeightOneSpectrum.asIdeal h.symm
  rw [hstab, Subgroup.mem_bot, inv_eq_one] at hg
  ext x
  simp [hg]

/-- *Every prime above {lean}`p` is induced.* For a Galois number field, every prime above {lean}`p`
is the prime of $`\iota \circ \tau` for some complex embedding $`\tau`. -/
theorem exists_padicPrime_comp_eq [IsGalois ℚ E] (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(p : ℤ)})] : ∃ τ : E →+* ℂ, (ι.comp τ).padicPrime p = w := by
  obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)})
    ((ι.comp τ₀).padicPrime p).asIdeal w.asIdeal Gal(E/ℚ)
  refine ⟨τ₀.comp ((g⁻¹ : Gal(E/ℚ)) : E →+* E), HeightOneSpectrum.ext ?_⟩
  rw [← RingHom.comp_assoc, asIdeal_padicPrime_comp_algEquiv, inv_inv, hg]

end RingHom
