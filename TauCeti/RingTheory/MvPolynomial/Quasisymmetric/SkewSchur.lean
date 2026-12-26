/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PPartition
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
import scripts.DocRoles

set_option doc.verso true

/-!
# Gessel's expansion of skew Schur polynomials

The semistandard tableaux of a skew shape $`\mathit{outer} / \mathit{inner}` are the P-partitions of
its cells, ordered componentwise, for any labelling $`\gamma` of the cells that increases along each
row and decreases down each column ({name}`TauCeti.BoundedSkewSSYT.pPartitionEquiv`). So, for
$`\mathit{inner} \le \mathit{outer}`, the skew Schur polynomial in $`n` variables is the P-partition
enumerator of the labelled cell poset ({forward}`TauCeti.skewSchurPoly_eq_pPartitionEnumerator`).
Since the linear extensions of the cell poset are the standard skew tableaux
({name}`TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`), the expansion of a P-partition
enumerator over linear extensions becomes a sum over the standard tableaux $`T` of shape
$`\mathit{outer} / \mathit{inner}` ({forward}`TauCeti.skewSchurPoly_eq_sum_pPartitionEnumerator`).

For the labelling that reads the rows from the bottom up, each from left to right, the chain
enumerator of $`T` is the sum of the monomials $`x_{f 0} \cdots x_{f (m - 1)}`, for $`m` the number
of skew cells, over the weakly increasing
$`f \colon \operatorname{Fin}(m) \to \operatorname{Fin}(n)` with $`f(i) < f(i + 1)` at every descent
$`i` of $`T`. This is *Gessel's expansion*
$`s_{\mathit{outer} / \mathit{inner}} = \sum_T F_{\operatorname{Des}(T)}`
({forward}`TauCeti.skewSchurPoly_eq_sum_sum_prod_X`), where for a set $`D` of zero-indexed descent
positions the fundamental quasisymmetric polynomial $`F_D` is exactly the inner sum. In terms of the
fundamental quasisymmetric polynomials $`F_{\alpha}` of compositions, this is the sum of
$`F_{\alpha}` for the composition $`\alpha` whose descent positions are the descents of $`T`
({forward}`TauCeti.skewSchurPoly_eq_sum_fundamentalQuasisymmetric`). For an empty inner diagram the
standard skew tableaux are the standard Young tableaux, with the same descents, which gives Gessel's
expansion of the Schur polynomial of a Young diagram
({forward}`TauCeti.diagramSchurPoly_eq_sum_fundamentalQuasisymmetric`).

## Main results

* {forward}`TauCeti.skewSchurPoly_eq_pPartitionEnumerator`: a skew Schur polynomial is the
  P-partition enumerator of its cells.
* {forward}`TauCeti.skewSchurPoly_eq_sum_pPartitionEnumerator`: the expansion over standard skew
  tableaux of the chain enumerators.
* {forward}`TauCeti.skewSchurPoly_eq_sum_sum_prod_X`: Gessel's expansion over the standard skew
  tableaux, through their descent sets.
* {forward}`TauCeti.skewSchurPoly_eq_sum_fundamentalQuasisymmetric`: the same, through the
  fundamental quasisymmetric polynomials $`F_{\alpha}`.
* {forward}`TauCeti.diagramSchurPoly_eq_sum_fundamentalQuasisymmetric`: Gessel's expansion of a
  Schur polynomial over the standard Young tableaux.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial Function

variable {n : ℕ} {R : Type*} [CommSemiring R] {inner outer : YoungDiagram}

/-- *A skew Schur polynomial is a P-partition enumerator*: for {lean}`inner ≤ outer` and a labelling
{lean}`γ` of the skew cells that increases along each row and decreases down each column, the skew
Schur polynomial of $`\mathit{outer} / \mathit{inner}` in {lean}`n` variables is the P-partition
enumerator $`K_{P,\gamma}` of the skew cells $`P`, ordered componentwise. -/
theorem skewSchurPoly_eq_pPartitionEnumerator (hle : inner ≤ outer) {L : Type*} [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    skewSchurPoly n R inner outer = pPartitionEnumerator (Fin n) R γ := by
  rw [skewSchurPoly_eq_sum, pPartitionEnumerator_def]
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv ((BoundedSkewSSYT.pPartitionEquiv hle hrow hcol).trans
    (Equiv.subtypeEquivRight fun f => ?_)) _ _ fun T => ?_
  · simp
  · rw [T.monomial_weight_eq_prod_X, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
      BoundedSkewSSYT.coe_pPartitionEquiv_apply]
    exact Finset.prod_congr rfl fun c _ =>
      congrArg X (Fin.ext (BoundedSkewSSYT.coe_toFilling T c).symm)

open Classical in
/-- A sum over the linear extensions of a finite poset {lean}`P`, indexed by
{lean}`Fin (Fintype.card P)`, is a sum over any type {lean}`ι` equivalent to the linear extensions
indexed by {lean}`Fin N`, for {lean}`N` the cardinality of {lean}`P`. -/
private theorem sum_linearExtension_eq_sum {P M ι : Type*} [PartialOrder P] [Fintype P]
    [AddCommMonoid M] [Fintype ι] {N : ℕ} (h : Fintype.card P = N)
    (e : ι ≃ {w : Fin N ≃ P // StrictMono w.symm}) (G : ∀ k, (Fin k ≃ P) → M) :
    ∑ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm}, G _ w.val =
      ∑ i, G N (e i).val := by
  subst h
  exact Fintype.sum_equiv e.symm _ _ fun w => by rw [Equiv.apply_symm_apply]

/-- *The expansion of a skew Schur polynomial over standard skew tableaux*: for an injective
labelling {lean}`γ` of the skew cells that increases along each row and decreases down each column,
the skew Schur polynomial of $`\mathit{outer} / \mathit{inner}` is the sum, over the standard
tableaux $`T` of shape $`\mathit{outer} / \mathit{inner}`, of the P-partition enumerators of the
chain {forward_lean}`Fin m` labelled by $`\gamma \circ T^{-1}`, where $`m` is the number of skew
cells and $`T^{-1}` sends a label to its cell. -/
theorem skewSchurPoly_eq_sum_pPartitionEnumerator {L : Type*} [LinearOrder L]
    {γ : ↥(outer.cells \ inner.cells) → L} (hγ : Injective γ)
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    skewSchurPoly n R inner outer =
      ∑ T : SkewStandardYoungTableau inner outer,
        pPartitionEnumerator (Fin n) R (γ ∘ T.labeling.symm) := by
  by_cases hle : inner ≤ outer
  swap
  · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
    simp [skewSchurPoly_eq_zero_of_not_le hle]
  have hcard : Fintype.card ↥(outer.cells \ inner.cells) = outer.card - inner.card := by
    rw [Fintype.card_coe, YoungDiagram.card_cells_sdiff hle]
  rw [skewSchurPoly_eq_pPartitionEnumerator hle hrow hcol,
    pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp hγ,
    sum_linearExtension_eq_sum hcard (SkewStandardYoungTableau.linearExtensionEquiv hle)
      fun _ w => pPartitionEnumerator (Fin n) R (γ ∘ w)]
  simp only [SkewStandardYoungTableau.coe_linearExtensionEquiv_apply]

/-- The labelling of the cells that reads the rows from the bottom up, each from left to right. -/
private def readingLabel (c : ℕ × ℕ) : ℕᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual c.1, c.2)

private theorem readingLabel_lt_readingLabel_iff {c c' : ℕ × ℕ} :
    readingLabel c < readingLabel c' ↔ c'.1 < c.1 ∨ c.1 = c'.1 ∧ c.2 < c'.2 := by
  simp only [readingLabel, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- For consecutive labels {lean}`i` and $`j = i + 1` of a standard skew tableau {lean}`T`, the
reading label decreases from the cell of {lean}`i` to the cell of {lean}`j` exactly when {lean}`i`
is a descent of {lean}`T`. -/
private theorem readingLabel_lt_readingLabel_iff_mem_descents
    (T : SkewStandardYoungTableau inner outer) {i j : Fin (outer.card - inner.card)}
    (hij : (j : ℕ) = i + 1) :
    readingLabel (T.labeling.symm j).val < readingLabel (T.labeling.symm i).val ↔
      (i : ℕ) ∈ T.descents := by
  rw [readingLabel_lt_readingLabel_iff, T.mem_descents_iff_labeling_symm hij, or_iff_left_iff_imp]
  -- The cell of `j` cannot lie to the left of the cell of `i` in the same row.
  rintro ⟨hrow, hcol⟩
  have h := T.row_strict _ _ hrow hcol
  rw [← SkewStandardYoungTableau.labeling_apply, ← SkewStandardYoungTableau.labeling_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.lt_def, hij] at h
  omega

open Classical in
/-- *Gessel's expansion* of a skew Schur polynomial: in {lean}`n` variables, the skew Schur
polynomial of $`\mathit{outer} / \mathit{inner}` is the sum, over the standard tableaux $`T` of
shape $`\mathit{outer} / \mathit{inner}`, of the fundamental quasisymmetric polynomial
$`F_{\operatorname{Des}(T)}` of the descent set of $`T`. Here, for $`m` the number of skew cells,
$`F_{\operatorname{Des}(T)}` is the sum of the monomials $`x_{f 0} \cdots x_{f (m - 1)}` over the
weakly increasing $`f \colon \operatorname{Fin}(m) \to \operatorname{Fin}(n)` with
$`f(i) < f(i + 1)` whenever $`i` is a descent of $`T`. -/
theorem skewSchurPoly_eq_sum_sum_prod_X :
    skewSchurPoly n R inner outer =
      ∑ T : SkewStandardYoungTableau inner outer,
        ∑ f ∈ (Finset.univ : Finset (Fin (outer.card - inner.card) → Fin n)).filter fun f =>
            Monotone f ∧ ∀ i j : Fin (outer.card - inner.card),
              (i : ℕ) ∈ T.descents → (j : ℕ) = i + 1 → f i < f j,
          ∏ i, X (f i) := by
  by_cases hle : inner ≤ outer
  swap
  · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
    simp [skewSchurPoly_eq_zero_of_not_le hle]
  have hγ : Injective fun c : ↥(outer.cells \ inner.cells) => readingLabel c.val := fun a b h =>
    Subtype.ext (Prod.ext (OrderDual.toDual_inj.mp (congrArg (fun x => (ofLex x).1) h))
      (congrArg (fun x => (ofLex x).2) h))
  rw [skewSchurPoly_eq_sum_pPartitionEnumerator hγ
    (fun _ _ hi hj => readingLabel_lt_readingLabel_iff.mpr (Or.inr ⟨hi, hj⟩))
    (fun _ _ _ hi => readingLabel_lt_readingLabel_iff.mpr (Or.inl hi))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [pPartitionEnumerator_def]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isPPartition_fin_iff_monotone_descentSet]
  refine and_congr_right fun _ => forall₂_congr fun i j => ?_
  -- At an adjacent pair, a descent of the label word is a descent of `T`.
  exact ⟨fun h hi hij => h ((mem_descentSet_iff_lt hij).mpr
      ((readingLabel_lt_readingLabel_iff_mem_descents T hij).mpr hi)) hij,
    fun h hi hij => h ((readingLabel_lt_readingLabel_iff_mem_descents T hij).mp
      ((mem_descentSet_iff_lt hij).mp hi)) hij⟩

/-- *Gessel's expansion through the fundamental quasisymmetric polynomials*: in {lean}`n` variables,
the skew Schur polynomial of $`\mathit{outer} / \mathit{inner}` is the sum, over the standard
tableaux $`T` of shape $`\mathit{outer} / \mathit{inner}`, of the fundamental quasisymmetric
polynomial $`F_{\alpha}` of the composition $`\alpha` of the number of skew cells whose descent
positions are the descents of $`T`. -/
theorem skewSchurPoly_eq_sum_fundamentalQuasisymmetric :
    skewSchurPoly n R inner outer =
      ∑ T : SkewStandardYoungTableau inner outer,
        fundamentalQuasisymmetric (Fin n) R
          (Composition.ofDescentSet (outer.card - inner.card) T.descents) := by
  simp only [fundamentalQuasisymmetric_ofDescentSet]
  exact skewSchurPoly_eq_sum_sum_prod_X

/-- *Gessel's expansion of a Schur polynomial*: in {lean}`n` variables, the Schur polynomial of a
Young diagram {lean}`μ` is the sum, over the standard Young tableaux $`T` of shape {lean}`μ`, of the
fundamental quasisymmetric polynomial $`F_{\alpha}` of the composition $`\alpha` of $`|\mu|` whose
descent positions are the descents of $`T`. -/
theorem diagramSchurPoly_eq_sum_fundamentalQuasisymmetric (μ : YoungDiagram) :
    diagramSchurPoly n R μ =
      ∑ T : StandardYoungTableau μ,
        fundamentalQuasisymmetric (Fin n) R (Composition.ofDescentSet μ.card T.descents) := by
  have hcard : μ.card - (⊥ : YoungDiagram).card = μ.card := by simp [YoungDiagram.card]
  rw [← skewSchurPoly_bot, skewSchurPoly_eq_sum_fundamentalQuasisymmetric]
  refine Fintype.sum_equiv (SkewStandardYoungTableau.botEquiv μ) _ _ fun T => ?_
  rw [SkewStandardYoungTableau.descents_botEquiv, hcard]

end TauCeti
