/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
public import TauCeti.NumberTheory.WeilNumber.Pure

import TauCeti.Analysis.Complex.AlgebraicOrbit
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.IsAlgClosed.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Weil numbers from $`\iota`-purity at every complex embedding

Let $`E` be a field of characteristic zero of cardinality at most the continuum, such as a finite
extension of $`\mathbb{Q}_\ell` or an algebraic closure $`\overline{\mathbb{Q}_\ell}`, and let
$`q > 1`. An element $`\alpha \in E` is a Weil $`q`-number of weight $`n` if and only if
$`|\iota \alpha| = q^{n / 2}` for every field embedding $`\iota : E \to \mathbb{C}`, that is, if and
only if $`\alpha` is $`\iota`-pure of weight $`n` for every $`\iota`. When $`E` is algebraically
closed of cardinality exactly the continuum, as $`\overline{\mathbb{Q}_\ell}` is, it is enough to
test the field isomorphisms $`\iota : E \simeq \mathbb{C}`. This is how Deligne passes from real
$`\iota`-weights, read through an isomorphism of an algebraic closure of $`\mathbb{Q}_\ell` with
$`\mathbb{C}`, to Weil numbers. In particular an endomorphism of a finite-dimensional vector space
whose characteristic roots in $`\overline{\mathbb{Q}_\ell}` are $`\iota`-pure of weight $`n` for
every $`\iota` is pure of weight $`n`.

Two inputs make the converse work. The embeddings detect algebraicity: if $`\alpha` is
transcendental, it can be sent to any transcendental complex number, in particular to one of
arbitrarily large absolute value, so an element with bounded images under all embeddings is
algebraic ({name}`TauCeti.Complex.isAlgebraic_of_forall_norm_apply_le`). And every embedding into
$`\mathbb{C}` of the algebraic closure of $`\mathbb{Q}` in $`E`, which is countable, extends to
$`E`, so the embeddings of $`E` see every Galois conjugate of an algebraic $`\alpha`. Both inputs
need the cardinality bound and the quantifier over all embeddings: a single embedding detects
neither algebraicity nor Weil purity (see
{name (scope := "TauCeti.NumberTheory.WeilNumber.Embedding")}`TauCeti.not_isWeilNumber_of_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero`
and the transcendental example at the end of {module}`TauCeti.NumberTheory.WeilNumber.IotaWeight`).

## Main results

* {forward}`TauCeti.isWeilNumber_iff_forall_isIotaPure`: for $`\#E \le \mathfrak{c}` and $`1 < q`,
  $`\alpha` is a Weil $`q`-number of weight $`n` if and only if it is $`\iota`-pure of weight $`n`
  for every ring homomorphism $`\iota` from $`E` to $`\mathbb{C}`.
* {forward}`TauCeti.isWeilNumber_iff_forall_ringEquiv_isIotaPure`: for $`E` algebraically closed
  with $`\#E = \mathfrak{c}`, it is enough to test the isomorphisms
  $`\iota : E \simeq_{+*} \mathbb{C}`.
* {forward}`TauCeti.isPure_iff_forall_isIotaPure`,
  {forward}`TauCeti.isPure_iff_forall_ringEquiv_isIotaPure`: the same characterizations of pure
  endomorphisms through their characteristic roots.

## References

* P. Deligne, _La conjecture de Weil. II_, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.6) and
  Remarque (1.2.11).
-/

public section

open Cardinal

namespace TauCeti

variable {E : Type*} [Field E] [Algebra ℚ E] {q : ℝ} {n : ℤ} {α : E}

/-! ### Weil numbers -/

/-- Let {lean}`E` be a field of characteristic zero with {lean}`#E ≤ 𝔠`. Then $`\alpha \in E` is a
Weil {lean}`q`-number of weight {lean}`n` if and only if $`1 < q` and every field embedding
$`\iota : E \to \mathbb{C}` sends {lean}`α` to a complex number of absolute value $`q^{n / 2}`. -/
theorem isWeilNumber_iff_forall_norm_apply_eq_of_cardinalMk_le (hE : #E ≤ 𝔠) :
    IsWeilNumber q n α ↔ 1 < q ∧ ∀ ι : E →+* ℂ, ‖ι α‖ = q ^ ((n : ℝ) / 2) := by
  refine ⟨fun h ↦ ⟨h.one_lt, h.norm_apply_eq⟩, fun ⟨hq, h⟩ ↦ ?_⟩
  have hα := (Complex.isAlgebraic_of_forall_norm_apply_le hE fun ι ↦ (h ι).le).isIntegral
  refine (isWeilNumber_iff_forall_algebraicClosure hα).mpr ⟨hq, fun σ ↦ ?_⟩
  -- Extend `σ` from the countable algebraic closure of `ℚ` in `E` to `E`.
  obtain ⟨ψ, -, hψ⟩ := IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (by rw [mk_complex]; exact aleph0_lt_continuum) (algebraicClosure ℚ E).val.injective
    σ.injective (by simpa using hE)
  rw [← hψ, RingHom.comp_apply]
  simpa using h ψ

/-- Let {lean}`E` be an algebraically closed field of characteristic zero with {lean}`#E = 𝔠`, such
as $`\overline{\mathbb{Q}_\ell}`. Then $`\alpha \in E` is a Weil {lean}`q`-number of weight
{lean}`n` if and only if $`1 < q` and every field isomorphism $`\iota : E \simeq \mathbb{C}` sends
{lean}`α` to a complex number of absolute value $`q^{n / 2}`. -/
theorem isWeilNumber_iff_forall_norm_ringEquiv_eq [IsAlgClosed E] (hE : #E = 𝔠) :
    IsWeilNumber q n α ↔ 1 < q ∧ ∀ ι : E ≃+* ℂ, ‖ι α‖ = q ^ ((n : ℝ) / 2) := by
  refine ⟨fun h ↦ ⟨h.one_lt, fun ι ↦ h.norm_apply_eq ι⟩, fun ⟨hq, h⟩ ↦ ?_⟩
  have hα := (Complex.isAlgebraic_of_forall_norm_ringEquiv_le hE fun ι ↦ (h ι).le).isIntegral
  refine (isWeilNumber_iff_forall_algebraicClosure hα).mpr ⟨hq, fun σ ↦ ?_⟩
  -- Extend `σ` from the countable algebraic closure of `ℚ` in `E` to an isomorphism `E ≃ ℂ`.
  obtain ⟨ψ, hψ⟩ := IsAlgClosed.exists_ringEquiv_extend
    (by rw [hE]; exact aleph0_lt_continuum) (by simp [hE])
    (algebraicClosure ℚ E).val σ (algebraicClosure ℚ E).val.injective σ.injective
  rw [← hψ]
  simpa using h ψ

/-- Let {lean}`E` be a field of characteristic zero with {lean}`#E ≤ 𝔠`, such as a finite extension
of $`\mathbb{Q}_\ell`, and $`1 < q`. Then $`\alpha \in E` is a Weil {lean}`q`-number of weight
{lean}`n` if and only if it is $`\iota`-pure of weight {lean}`n` for every field embedding
$`\iota : E \to \mathbb{C}`. -/
theorem isWeilNumber_iff_forall_isIotaPure (hE : #E ≤ 𝔠) (hq : 1 < q) :
    IsWeilNumber q n α ↔ ∀ ι : E →+* ℂ, IsIotaPure ι q n α := by
  simp only [isWeilNumber_iff_forall_norm_apply_eq_of_cardinalMk_le hE, hq, true_and,
    isIotaPure_iff_norm_apply_eq (zero_lt_one.trans hq) hq.ne']

/-- Let {lean}`E` be an algebraically closed field of characteristic zero with {lean}`#E = 𝔠`, such
as $`\overline{\mathbb{Q}_\ell}`, and $`1 < q`. Then $`\alpha \in E` is a Weil {lean}`q`-number of
weight {lean}`n` if and only if it is $`\iota`-pure of weight {lean}`n` for every field isomorphism
$`\iota : E \simeq \mathbb{C}`. -/
theorem isWeilNumber_iff_forall_ringEquiv_isIotaPure [IsAlgClosed E] (hE : #E = 𝔠)
    (hq : 1 < q) : IsWeilNumber q n α ↔ ∀ ι : E ≃+* ℂ, IsIotaPure (ι : E →+* ℂ) q n α := by
  simp only [isWeilNumber_iff_forall_norm_ringEquiv_eq hE, hq, true_and,
    isIotaPure_iff_norm_apply_eq (zero_lt_one.trans hq) hq.ne', RingHom.coe_coe]

/-! ### Pure endomorphisms -/

section Pure

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {F : Module.End K V} (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra ℚ Ω]

/-- Let {lean}`Ω` be an algebraically closed field over {lean}`K` with {lean}`#Ω ≤ 𝔠`, and $`1 < q`.
An endomorphism {lean}`F` of a finite-dimensional {lean}`K`-vector space is pure of weight {lean}`n`
relative to {lean}`q` if and only if, for every field embedding $`\iota : \Omega \to \mathbb{C}`,
every characteristic root of {lean}`F` in {lean}`Ω` is $`\iota`-pure of weight {lean}`n`. -/
theorem isPure_iff_forall_isIotaPure (hΩ : #Ω ≤ 𝔠) (hq : 1 < q) :
    IsPure q n F ↔ ∀ ι : Ω →+* ℂ, ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure ι q n μ := by
  rw [isPure_iff_forall_mem_aroots Ω]
  simp only [isWeilNumber_iff_forall_isIotaPure hΩ hq]
  exact ⟨fun h ι μ hμ ↦ h μ hμ ι, fun h μ hμ ι ↦ h ι μ hμ⟩

/-- Let {lean}`Ω` be an algebraically closed field over {lean}`K` with {lean}`#Ω = 𝔠`, such as an
algebraic closure of a finite extension {lean}`K` of $`\mathbb{Q}_\ell`, and $`1 < q`. An
endomorphism {lean}`F` of a finite-dimensional {lean}`K`-vector space is pure of weight {lean}`n`
relative to {lean}`q` if and only if, for every field isomorphism
$`\iota : \Omega \simeq \mathbb{C}`, every characteristic root of {lean}`F` in {lean}`Ω` is
$`\iota`-pure of weight {lean}`n`. -/
theorem isPure_iff_forall_ringEquiv_isIotaPure (hΩ : #Ω = 𝔠) (hq : 1 < q) :
    IsPure q n F ↔
      ∀ ι : Ω ≃+* ℂ, ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure (ι : Ω →+* ℂ) q n μ := by
  rw [isPure_iff_forall_mem_aroots Ω]
  simp only [isWeilNumber_iff_forall_ringEquiv_isIotaPure hΩ hq]
  exact ⟨fun h ι μ hμ ↦ h μ hμ ι, fun h μ hμ ι ↦ h ι μ hμ⟩

end Pure

end TauCeti
