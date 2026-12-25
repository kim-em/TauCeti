/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import Mathlib.Logic.Equiv.Fintype
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating coordinate projectors by permutation matrices

For a set $`s` of coordinates,
{forward_lean (ns := Matrix)}`diagonal (Set.indicator (s : Set ℕ) 1 : ℕ → ℕ)` is the coordinate
projector onto $`s`, over any semiring. Two coordinate projectors onto sets of the same cardinality
are conjugate by a permutation matrix $`\operatorname{permutationGL}(\sigma)`
({forward}`TauCeti.exists_permutationGL_inv_mul_diagonal_indicator_mul`). Over a field the
cardinality of $`s` is the rank of its projector
({name (scope := "Mathlib.LinearAlgebra.Matrix.Rank")}`Matrix.rank_diagonal`), so this applies to
projectors of equal rank.

## References

* This follows the conjugation of coordinate projectors in the source's lemma on the semiconjugacy
  of Iwasawa-set elements in [src/Lib/Adelic/TraceFormula/CoprimeFactors.lean][CoprimeFactors] of
  the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at
  [bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from grh-lean,
  https://github.com/lsernau/grh-lean).

[CoprimeFactors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix

namespace TauCeti

variable {k n : Type*} [Semiring k] [Fintype n] [DecidableEq n]

/-- Two coordinate projectors onto sets of coordinates of the same cardinality are conjugate by a
permutation matrix:
$`P^{-1} \operatorname{diagonal}(\operatorname{indicator}(s, 1)) P = \operatorname{diagonal}(\operatorname{indicator}(T, 1))`
for some $`P = \operatorname{permutationGL}(\sigma)`. -/
theorem exists_permutationGL_inv_mul_diagonal_indicator_mul {s T : Set n}
    (h : Nat.card s = Nat.card T) :
    ∃ σ : Equiv.Perm n, (((permutationGL σ)⁻¹ : GL n k) : Matrix n n k) *
      diagonal (s.indicator 1) * ((permutationGL σ : GL n k) : Matrix n n k) =
        diagonal (T.indicator 1) := by
  classical
  have h_card : T.toFinset.card = s.toFinset.card := by
    simpa only [Nat.card_eq_card_toFinset] using h.symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h_card
  have h_mem (i : n) : σ i ∈ s ↔ i ∈ T := by
    rw [← Set.mem_toFinset, ← hσ, Finset.mem_map_equiv, Equiv.symm_apply_apply, Set.mem_toFinset]
  refine ⟨σ, ?_⟩
  -- Conjugation by the permutation matrix relabels the coordinates along `σ`.
  simp only [← map_inv, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.comp_id, Function.id_comp,
    Equiv.Perm.inv_def, Equiv.symm_symm, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun i ↦ ?_)
  simp [Set.indicator_apply, h_mem]

end TauCeti
