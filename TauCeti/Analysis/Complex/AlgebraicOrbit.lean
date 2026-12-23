/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.FieldEmbedding

import TauCeti.RingTheory.Algebraic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraicity from bounded complex embeddings

Let $`E` be a field of characteristic zero of cardinality at most the continuum. An element of $`E`
whose images under all field embeddings $`E \to \mathbb{C}` are bounded in absolute value is
algebraic over $`\mathbb{Q}`. When $`E` is algebraically closed of cardinality exactly the
continuum, it is enough to bound the images under the field isomorphisms $`E \simeq \mathbb{C}`; for
$`E = \mathbb{C}` these are the abstract field automorphisms of $`\mathbb{C}`. A transcendental
element can be sent to any transcendental complex number, in particular to one of arbitrarily large
absolute value. This gives an archimedean test for algebraicity without choosing a nonarchimedean
absolute value, and it is how the complex embeddings of a coefficient field such as
$`\overline{\mathbb{Q}_\ell}` detect algebraic numbers.

## Main results

* {forward}`TauCeti.Complex.isAlgebraic_of_forall_norm_apply_le`: for $`\#E \le \mathfrak{c}`,
  bounded images under all field embeddings $`E \to \mathbb{C}` force algebraicity over
  $`\mathbb{Q}`.
* {forward}`TauCeti.Complex.isAlgebraic_of_forall_norm_ringEquiv_le`: for $`E` algebraically closed
  with $`\#E = \mathfrak{c}`, bounded images under all field isomorphisms $`E \simeq \mathbb{C}`
  force algebraicity over $`\mathbb{Q}`.

## References

* Pierre Deligne, _La conjecture de Weil. II_, Publications Mathématiques de l'IHÉS 52 (1980),
  Remarque (1.2.11).
-/

public section

open Cardinal

namespace TauCeti.Complex

variable {E : Type*} [Field E] [Algebra ℚ E] {α : E} {B : ℝ}

/-- A transcendental complex number has transcendental translates of arbitrarily large absolute
value. -/
private theorem exists_transcendental_lt_norm {z : ℂ} (hz : Transcendental ℚ z) (B : ℝ) :
    ∃ w : ℂ, Transcendental ℚ w ∧ B < ‖w‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B + ‖z‖)
  refine ⟨z + m, by simpa using (transcendental_add_algebraMap_iff (m : ℚ)).mpr hz, ?_⟩
  have h := norm_add_le (z + m) (-z)
  simp at h
  linarith

/-- Let {lean}`E` be a field of characteristic zero with {lean}`#E ≤ 𝔠`. An element of {lean}`E`
whose images under all field embeddings $`E \to \mathbb{C}` are bounded in absolute value is
algebraic over $`\mathbb{Q}`. -/
theorem isAlgebraic_of_forall_norm_apply_le (hE : #E ≤ 𝔠) (h : ∀ ι : E →+* ℂ, ‖ι α‖ ≤ B) :
    IsAlgebraic ℚ α := by
  by_contra hα
  obtain ⟨ι₀, hι₀⟩ := exists_algHom_injective (k := ℚ) hE
  obtain ⟨w, hw, hBw⟩ := exists_transcendental_lt_norm
    ((transcendental_algHom_iff ι₀ hι₀).mpr hα) B
  obtain ⟨ι, -, hι⟩ := exists_algHom_apply_eq (k := ℚ) hE hα hw
  have := h ι
  rw [RingHom.coe_coe, hι] at this
  linarith

/-- Let {lean}`E` be an algebraically closed field of characteristic zero with {lean}`#E = 𝔠`, such
as $`\mathbb{C}` or $`\overline{\mathbb{Q}_\ell}`. An element of {lean}`E` whose images under all
field isomorphisms $`E \simeq \mathbb{C}` are bounded in absolute value is algebraic over
$`\mathbb{Q}`.
-/
theorem isAlgebraic_of_forall_norm_ringEquiv_le [IsAlgClosed E] (hE : #E = 𝔠)
    (h : ∀ ι : E ≃+* ℂ, ‖ι α‖ ≤ B) : IsAlgebraic ℚ α := by
  by_contra hα
  obtain ⟨ι₀⟩ := nonempty_algEquiv (k := ℚ) hE
  obtain ⟨w, hw, hBw⟩ := exists_transcendental_lt_norm
    ((transcendental_algHom_iff ι₀ ι₀.injective).mpr hα) B
  obtain ⟨ι, hι⟩ := exists_algEquiv_apply_eq (k := ℚ) hE hα hw
  have := h ι.toRingEquiv
  rw [AlgEquiv.coe_toRingEquiv, hι] at this
  linarith

end TauCeti.Complex
