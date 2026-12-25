/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield
import scripts.DocRoles

set_option doc.verso true

/-!
# $`2 m(\tau) = w` at places where some $`\delta` acts as complex conjugation on $`E_K`

Let $`K` be a number field, $`\Omega` a normal extension of $`\mathbb{Q}`, and $`m` a function on
the embeddings ring homomorphisms $`\tau \colon K \to \Omega` with $`m(c \circ \tau) + m(\tau) = w`
for every complex conjugation $`c`. Fix an embedding $`\tau_0` and a function $`v` on embeddings.
Assume $`m` is constant on the fibre of $`v(\tau_0)`. Here $`v(\tau)` can be the place of $`K`
induced by $`\iota_p \circ \tau` for a $`p`-adic embedding $`\iota_p` of $`\Omega`. Suppose
$`\delta \in \operatorname{Gal}(\Omega/\mathbb{Q})` satisfies $`v(\delta \circ \tau_0) = v(\tau_0)`
and acts on the image of the largest totally real or CM subfield $`E_K` through its complex
conjugation $`s`, so $`\delta \circ \tau_0 = \tau_0 \circ s` on $`E_K`. Then $`2 m(\tau_0) = w`
(Lawrence–Venkatesh, §2.4, proof of Lemma 2.8).

Every complex conjugation $`c` also satisfies $`c \circ \tau_0 = \tau_0 \circ s` on $`E_K`, so
$`\delta \circ \tau_0` and $`c \circ \tau_0` agree on $`E_K` and $`m(\delta \tau_0) = m(c \tau_0)`
by the Artin–Weil factorization
({name}`TauCeti.NumberField.apply_eq_apply_of_eqOn_maximalRealOrCMSubfield`). Place-constancy gives
$`m(\delta \tau_0) = m(\tau_0)`, so $`m(\tau_0) + m(\tau_0) = m(c \tau_0) + m(\tau_0) = w`. When
$`K` has no CM subfield, $`2 m = w` holds everywhere
({name}`TauCeti.NumberField.two_nsmul_eq_of_forall_not_isCMField`).

For a place induced by a $`p`-adic embedding, the equality $`v(\delta \circ \tau_0) = v(\tau_0)`
compares primes on $`K`. It does not require $`\delta` to preserve the chosen prime on $`\Omega`.

## Main results

* {forward}`TauCeti.NumberField.two_nsmul_eq_of_apply_comp_eq`: $`2 m(\tau_0) = w` from one
  $`\delta` with $`m(\delta \tau_0) = m(\tau_0)` acting on $`E_K` as its complex conjugation.
* {forward}`TauCeti.NumberField.two_nsmul_eq_of_isCMField_imp_exists_comp_eq_complexConj`: for $`m`
  constant on the fibre of $`v(\tau_0)`, the conclusion $`2 m(\tau) = w` holds on that fibre. When
  $`E_K` is CM, this assumes a $`\delta` with $`v(\delta \circ \tau_0) = v(\tau_0)` acting by
  complex conjugation on $`E_K`.

## References

* B. Lawrence and A. Venkatesh, _Diophantine problems and p-adic period mappings_, §2.4, proof of
  Lemma 2.8.
-/

public section

open NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [CharZero Ω] [Normal ℚ Ω]
  {A : Type*} [AddRightCancelMonoid A] {m : (K →+* Ω) → A} {w : A}

/-- *An element acting as complex conjugation on $`E_K` forces $`2 m = w`.* Let {lean}`m` be a
function on embeddings {lean}`K →+* Ω` with $`m(c \circ \tau) + m(\tau) = w` for every complex
conjugation $`c`, and suppose that $`E_K` is CM. If
$`\delta \in \operatorname{Gal}(\Omega/\mathbb{Q})` satisfies $`m(\delta \circ \tau) = m(\tau)` and
$`\delta \circ \tau = \tau \circ s` on $`E_K`, for the complex conjugation $`s` of $`E_K`, then
$`2 m(\tau) = w`. -/
theorem two_nsmul_eq_of_apply_comp_eq
    (hm : ∀ c ∈ complexConjugations Ω, ∀ τ, m ((c : Ω →+* Ω).comp τ) + m τ = w)
    [IsCMField (maximalRealOrCMSubfield K)] {τ : K →+* Ω} {δ : Gal(Ω/ℚ)}
    (hδm : m ((δ : Ω →+* Ω).comp τ) = m τ)
    (hδ : ∀ x : maximalRealOrCMSubfield K,
      δ (τ x) = τ (IsCMField.complexConj (maximalRealOrCMSubfield K) x : K)) :
    2 • m τ = w := by
  obtain ⟨c, hc⟩ := complexConjugations_nonempty Ω
  have hδc : m ((δ : Ω →+* Ω).comp τ) = m ((c : Ω →+* Ω).comp τ) :=
    apply_eq_apply_of_eqOn_maximalRealOrCMSubfield hm fun x hx ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [hδ ⟨x, hx⟩]
      exact (apply_eq_complexConj_of_isCMField hc
        (τ.comp (maximalRealOrCMSubfield K).subtype) ⟨x, hx⟩).symm
  rw [two_nsmul, ← hm c hc τ, ← hδc, hδm]

/-- *The half-weight formula on the fibre of $`v(\tau_0)`.* Let {lean}`m` be a function on
embeddings {lean}`K →+* Ω` with $`m(c \circ \tau) + m(\tau) = w` for every complex conjugation $`c`,
constant on the fibre of $`v(\tau_0)`. Suppose that, if $`E_K` is CM, some
$`\delta \in \operatorname{Gal}(\Omega/\mathbb{Q})` with $`v(\delta \circ \tau_0) = v(\tau_0)`
satisfies $`\delta \circ \tau_0 = \tau_0 \circ s` on $`E_K`, for the complex conjugation $`s` of
$`E_K`. Then $`2 m(\tau) = w` for every {lean}`τ` with $`v(\tau) = v(\tau_0)` (Lawrence–Venkatesh,
§2.4, proof of Lemma 2.8). -/
theorem two_nsmul_eq_of_isCMField_imp_exists_comp_eq_complexConj {P : Type*}
    {v : (K →+* Ω) → P}
    (hm : ∀ c ∈ complexConjugations Ω, ∀ τ, m ((c : Ω →+* Ω).comp τ) + m τ = w)
    {τ₀ : K →+* Ω} (hv : ∀ τ, v τ = v τ₀ → m τ = m τ₀)
    (hδ : ∀ _ : IsCMField (maximalRealOrCMSubfield K), ∃ δ : Gal(Ω/ℚ),
      v ((δ : Ω →+* Ω).comp τ₀) = v τ₀ ∧ ∀ x : maximalRealOrCMSubfield K,
        δ (τ₀ x) = τ₀ (IsCMField.complexConj (maximalRealOrCMSubfield K) x : K))
    {τ : K →+* Ω} (hτ : v τ = v τ₀) : 2 • m τ = w := by
  rw [hv τ hτ]
  by_cases hK : IsCMField (maximalRealOrCMSubfield K)
  · obtain ⟨δ, hδv, hδ⟩ := hδ hK
    exact two_nsmul_eq_of_apply_comp_eq hm (hv _ hδv) hδ
  · exact two_nsmul_eq_of_forall_not_isCMField
      (fun F hF ↦ hK (isCMField_maximalRealOrCMSubfield_iff_exists.mpr ⟨F, hF⟩)) hm τ₀

end TauCeti.NumberField
