/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import scripts.DocRoles

set_option doc.verso true

/-!
# Split-place avoidance above an imaginary quadratic subfield

When $`K \subseteq E` is an extension of CM fields with $`K` imaginary quadratic
($`[K : \mathbb{Q}] = 2`), every prime of $`\mathcal{O} K` above $`u \cap \mathbb{Z}` is $`u` or
$`\operatorname{conj}(u)`
({name}`IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_finrank_eq_two`). Consequently, if
a finite set $`S` of finite places of $`E` satisfies
$`2 \cdot |S| < |\operatorname{primesOver}(u \cap \mathbb{Z}, \mathcal{O} E)|`, there is a finite
place $`v` of $`E` lying over $`u` with $`v \notin S` and $`\operatorname{conj}(v) \notin S`
({forward}`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`).

## Provenance

Adapted and generalized from the source's lemma on places above a split prime in
[src/Lib/GaloisRep/Main/QuadraticStep.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/Main/QuadraticStep.lean)
of grh-lean (https://github.com/lsernau/grh-lean, commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Neukirch, _Algebraic Number Theory_, Springer, 1999, Chapter I, §9 (decomposition of primes
  in Galois extensions).
-/

public section

open NumberField NumberField.IsCMField Ideal

namespace IsDedekindDomain.HeightOneSpectrum

variable {K E : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field E] [NumberField E] [IsCMField E] [Algebra K E]

/-- *Avoiding finitely many places and their conjugates above a place of an imaginary quadratic
subfield.* Let $`K \subseteq E` be CM fields with $`[K : \mathbb{Q}] = 2` and {lean}`u` a finite
place of {lean}`K`. If
$`2 \cdot |S| < |\operatorname{primesOver}(u \cap \mathbb{Z}, \mathcal{O} E)|`, some $`v` over
{lean}`u` satisfies $`v \notin S` and $`\operatorname{conj}(v) \notin S`. -/
theorem exists_liesOver_notMem_and_conjPlace_notMem
    (hK : Module.finrank ℚ K = 2) (u : HeightOneSpectrum (𝓞 K))
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : 2 * S.card < ((u.asIdeal.under ℤ).primesOver (𝓞 E)).ncard) :
    ∃ v : HeightOneSpectrum (𝓞 E),
      v.asIdeal.LiesOver u.asIdeal ∧ v ∉ S ∧ v.conjPlace ∉ S := by
  classical
  let T : Finset (HeightOneSpectrum (𝓞 E)) := S ∪ S.image conjPlace
  have h_not_sub :
      ¬ ((u.asIdeal.under ℤ).primesOver (𝓞 E) ⊆ (T.image asIdeal : Set (Ideal (𝓞 E)))) := by
    intro h_sub
    have h_le := Set.ncard_le_ncard h_sub (T.image asIdeal).finite_toSet
    rw [Set.ncard_coe_finset] at h_le
    have hT : T.card ≤ S.card + (S.image conjPlace).card := Finset.card_union_le S _
    have := Finset.card_image_le (f := conjPlace) (s := S)
    have := Finset.card_image_le (f := asIdeal) (s := T)
    omega
  obtain ⟨P, ⟨hP_prime, hP_over⟩, hP_notMem⟩ := Set.not_subset.mp h_not_sub
  let v₀ : HeightOneSpectrum (𝓞 E) :=
    ⟨P, hP_prime, Ideal.ne_bot_of_mem_primesOver
      (fun h ↦ u.ne_bot (Ideal.eq_bot_of_under_eq_bot h)) ⟨hP_prime, hP_over⟩⟩
  have hv₀_T : v₀ ∉ T := fun hv ↦ hP_notMem (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
  have hv₀_S : v₀ ∉ S := fun h ↦ hv₀_T (Finset.mem_union_left _ h)
  have hv₀_cS : v₀.conjPlace ∉ S := fun h ↦
    hv₀_T (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, conjPlace_conjPlace _⟩))
  have : (P.under (𝓞 K)).LiesOver (u.asIdeal.under ℤ) :=
    ⟨by rw [Ideal.under_under, ← Ideal.over_def P (u.asIdeal.under ℤ)]⟩
  rcases eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := P.under (𝓞 K)) with hQ | hQ
  · exact ⟨v₀, ⟨hQ.symm⟩, hv₀_S, hv₀_cS⟩
  · have : v₀.asIdeal.LiesOver u.conjPlace.asIdeal := ⟨hQ.symm⟩
    exact ⟨v₀.conjPlace, by rw [← conjPlace_conjPlace u]; infer_instance,
      hv₀_cS, by simpa using hv₀_S⟩

end IsDedekindDomain.HeightOneSpectrum
