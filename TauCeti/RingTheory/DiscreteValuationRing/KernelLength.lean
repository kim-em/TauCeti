/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.MatlisDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximal minors and kernel lengths over discrete valuation rings

Let $`A` be a matrix over a discrete valuation ring $`O` with columns indexed by a finite type $`k`,
and let $`a \ne 0` in $`O`. The length of the kernel of $`A` acting on $`(O / (a))^k`
equals the least additive valuation of a maximal minor of the matrix formed by stacking the rows
of $`A` and of $`a \cdot 1`.

The proof has two steps:
1. The kernel of $`A` on $`(O / (a))^k` is the orthogonal of
   $`\operatorname{rowLattice}(A, a)`, hence isomorphic via {name}`Submodule.orthogonalPiEquiv` to
   $`\operatorname{Hom}_O((k \to O) / \operatorname{rowLattice}(A, a), O / (a))`. Since
   $`(k \to O) / \operatorname{rowLattice}(A, a)` is annihilated by $`a \ne 0`,
   {name}`TauCeti.length_linearMap_quotient_span_singleton_right` shows this Hom module has the same
   length as $`(k \to O) / \operatorname{rowLattice}(A, a)`.
2. For any matrix {forward_lean}`(M : Matrix ι k O)` with {forward_lean}`Nonempty (k → ι)`, the
   quotient of $`k \to O` by the $`O`-span of the rows of $`M` has length equal to
   the least valuation of a maximal minor $`\det(\operatorname{submatrix}(M, f, \operatorname{id}))`
   ({name}`Matrix.isLeast_length_quotient_span_range_row`): every choice of $`k` rows spans a
   sublattice whose colength is the valuation of the corresponding minor
   ({name}`Matrix.length_quotient_span_range_eq_addVal_det`), while if the quotient has finite
   length the row submodule is spanned by the rows of a square matrix
   ({name}`IsDiscreteValuationRing.exists_matrix_span_range_row_eq`) whose determinant is divisible
   by any common divisor of those minors
   ({name (scope := "TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility")}`Matrix.dvd_det_of_forall_row_mem_span`).

The general matrix definitions and the kernel/Hom length identity live in
{module}`TauCeti.LinearAlgebra.Matrix.RowLattice`; the general row-span colength theorem lives in
{module}`TauCeti.RingTheory.DiscreteValuationRing.Length`.

## Main results

* {forward}`Matrix.isLeast_length_quotient_rowLattice`: specialization to
  $`M = \operatorname{fromRows}(A, a \cdot 1)`.
* {forward}`Matrix.isLeast_length_ker`: for a ring homomorphism $`\operatorname{ev}` from $`\Lambda`
  to $`O` into a discrete valuation ring with $`ev a \ne 0`, the length of
  the kernel of $`\operatorname{map}(A, \operatorname{ev})` on $`(O / (\operatorname{ev}(a)))^k`
  is the least $`\operatorname{addVal}(O, \operatorname{ev}(P))` for
  $`P \in \operatorname{rowLatticeMinors}(A, a)`.
* {forward}`Matrix.length_ker_le_addVal_det`: for a square matrix $`M` over a discrete valuation
  ring $`O` and any $`a : O` (including $`a = 0`), the kernel of $`M` on $`(O / (a))^k`
  has length at most $`\operatorname{addVal}(O, \det M)`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC): [src/Lib/General/Algebra/SharpMinors.lean][SharpMinors]
  ({forward}`Matrix.isLeast_length_quotient_rowLattice`, {forward}`Matrix.isLeast_length_ker`) and
  [src/Lib/General/Algebra/FittingIdealsAndLengths.lean][FittingIdealsAndLengths]
  (the source's corresponding lemma, generalized here to arbitrary $`a : O` including $`a = 0`).

## References

* N. Bourbaki, _Algebra_, Chapter VII, §4 (Elementary divisors).
* S. Lang, _Algebra_, Chapter III, §7 (Modules over principal ideal domains).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SharpMinors]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/SharpMinors.lean
[FittingIdealsAndLengths]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/FittingIdealsAndLengths.lean
-/

public section

noncomputable section

open Matrix Module Submodule IsDiscreteValuationRing

namespace Matrix

section DVR

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Fintype k] [DecidableEq k]

/-- Over a discrete valuation ring {lean}`O`, the quotient of $`k \to O` by {lean}`A.rowLattice a`
has length equal to the least valuation of a maximal minor in {lean}`A.rowLatticeMinors a`. -/
theorem isLeast_length_quotient_rowLattice (A : Matrix r k O) (a : O) :
    IsLeast (addVal O '' A.rowLatticeMinors a) (length O ((k → O) ⧸ A.rowLattice a)) := by
  have : Nonempty (k → r ⊕ k) := ⟨.inr⟩
  rw [rowLatticeMinors_eq_range, rowLattice_eq_span]
  exact isLeast_length_quotient_span_range_row (A.fromRows (a • (1 : Matrix k k O)))

/-- For a matrix {lean}`A` over a commutative ring {lean}`Λ` with columns indexed by a finite type
{lean}`k`, and a ring homomorphism {lean}`ev : Λ →+* O` into a discrete valuation ring with
{lean}`ev a ≠ 0`, the length of {lean}`(A.map ev).ker (O ⧸ Ideal.span {ev a})` is the least
$`\operatorname{addVal}(O, \operatorname{ev}(P))` as $`P` ranges over {lean}`A.rowLatticeMinors a`.
-/
theorem isLeast_length_ker (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' A.rowLatticeMinors a)
      (length O ((A.map ev).ker (O ⧸ Ideal.span {ev a}))) := by
  have h_kill (x : (k → O) ⧸ (A.map ev).rowLattice (ev a)) : ev a • x = 0 := by
    obtain ⟨v, rfl⟩ := mkQ_surjective _ x
    rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (A.map ev).smul_mem_rowLattice (ev a) v
  rw [length_ker_eq_length_linearMap,
    TauCeti.length_linearMap_quotient_span_singleton_right ha h_kill,
    ← Set.image_image (addVal O) ev, image_rowLatticeMinors]
  exact (A.map ev).isLeast_length_quotient_rowLattice (ev a)

/-- For a square matrix {lean}`M` over a discrete valuation ring {lean}`O` and any $`a : O`, the
length of the kernel of {lean}`M` on {lean}`k → O ⧸ Ideal.span {a}` is at most
{lean}`addVal O M.det`. -/
theorem length_ker_le_addVal_det (M : Matrix k k O) (a : O) :
    length O (M.ker (O ⧸ Ideal.span {a})) ≤ addVal O M.det := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne M.det 0 with hdet | hdet
    · simp [hdet]
    · rw [Ideal.span_singleton_zero]
      have hker_bot : M.ker (O ⧸ (⊥ : Ideal O)) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u hu
        let e := RingEquiv.quotientBot O
        have hMu : M.mulVec (e ∘ u) = 0 := by
          ext r
          have h0 := congrArg e ((Matrix.mem_ker.1 hu) r)
          rw [map_sum, map_zero] at h0
          rw [Matrix.mulVec_eq_sum, Finset.sum_apply, Pi.zero_apply]
          simpa [Algebra.smul_def, mul_comm, e] using h0
        have heu : e ∘ u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMu
        ext j
        exact e.injective (by simpa using congrFun heu j)
      rw [hker_bot]
      simp
  · have hdet_mem : M.det ∈ M.rowLatticeMinors a := by
      rw [rowLatticeMinors_eq_range]
      exact ⟨Sum.inl, congrArg Matrix.det (by ext r c; simp)⟩
    have hleast := M.isLeast_length_ker a (RingHom.id O) ha
    have hmap : M.map (RingHom.id O) = M := Matrix.map_id M
    rw [hmap] at hleast
    exact hleast.2 ⟨M.det, hdet_mem, rfl⟩

end DVR

end Matrix

end
