/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Order.Monotone.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standardization of a word

The standardization {forward_lean}`Tuple.standardize i` of a word
{forward_lean (ns := Tuple)}`(i : Fin n → α)` over a linearly ordered alphabet is the permutation
of {forward_lean}`Fin n` that sends a position $`x` to the rank of the pair $`(i(x), x)` in the
lexicographic order: the letters are replaced by their ranks, and equal letters are ranked from
left to right. It is the inverse of Mathlib's stable sort {name}`Tuple.sort` of $`i`.

## Main definitions

* {forward}`Tuple.standardize`: the standardization of a word.

## Main statements

* {forward}`Tuple.standardize_lt_standardize_iff`:
  $`\operatorname{standardize}(i)(x) < \operatorname{standardize}(i)(y)` exactly when
  $`(i(x), x) < (i(y), y)` in the lexicographic order.
* {forward}`Tuple.standardize_eq_iff`: a permutation $`w` is the standardization of $`i` exactly
  when $`w(x) < w(y)` implies $`(i(x), x) < (i(y), y)`.
* {forward}`Tuple.standardize_eq_one_iff`: the standardization of $`i` is the identity exactly when
  $`i` is monotone.
* {forward}`Tuple.standardize_comp_eq_self_iff`: for a monotone $`g`, the standardization of
  $`g \circ w` is the permutation $`w` exactly when $`w^{-1}` is increasing on the level sets of
  $`g`.
* {forward}`Tuple.monotone_comp_standardize_inv`: the word
  $`i \circ \operatorname{standardize}(i)^{-1}` is monotone.
* {forward}`Tuple.standardize_comp_of_strictMono`: the standardization depends only on the order of
  the letters.
* {forward}`Tuple.standardize_mul_standardize`: the product of the standardizations of $`i` and $`j`
  is the standardization of the word $`x \mapsto (i(\operatorname{standardize}(j)(x)), j(x))` in the
  lexicographic order.

## References

* R. P. Stanley, _Generalized riffle shuffles and quasisymmetric functions_,
  arXiv:math/9912025v4; Annals of Combinatorics 5 (2001), 479-491.
-/

public section

namespace Tuple

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The standardization of a word {lean}`i : Fin n → α`: the permutation that sends a position $`x`
to the rank of $`(i(x), x)` in the lexicographic order, so that equal letters are ranked from left
to right. It is the inverse of the stable sort {lean}`Tuple.sort i`. -/
def standardize (i : Fin n → α) : Equiv.Perm (Fin n) :=
  (sort i)⁻¹

theorem standardize_def (i : Fin n → α) : standardize i = (sort i)⁻¹ := (rfl)

/-- The standardization of {lean}`i` compares two positions {lean}`x` and {lean}`y` as the
lexicographic order compares {lean}`(i x, x)` and {lean}`(i y, y)`. -/
theorem standardize_lt_standardize_iff (i : Fin n → α) (x y : Fin n) :
    standardize i x < standardize i y ↔ toLex (i x, x) < toLex (i y, y) := by
  -- `graphEquiv₁ i r` is the pair `toLex (i r, r)` of the graph of `i`.
  have h : StrictMono fun r ↦ toLex (i (sort i r), sort i r) :=
    fun r s hrs ↦ Subtype.coe_lt_coe.2 (eq_sort_iff'.1 rfl hrs)
  simpa [standardize_def] using (h.lt_iff_lt (a := (sort i)⁻¹ x) (b := (sort i)⁻¹ y)).symm

/-- A permutation {lean}`w` is the standardization of {lean}`i` exactly when $`w(x) < w(y)` implies
$`(i(x), x) < (i(y), y)` in the lexicographic order. -/
theorem standardize_eq_iff {i : Fin n → α} {w : Equiv.Perm (Fin n)} :
    standardize i = w ↔ ∀ x y, w x < w y → toLex (i x, x) < toLex (i y, y) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl x y hxy
    exact (standardize_lt_standardize_iff i x y).1 hxy
  rw [standardize_def, inv_eq_iff_eq_inv, eq_comm, eq_sort_iff']
  intro r s hrs
  -- `graphEquiv₁ i x` is the pair `toLex (i x, x)` of the graph of `i`.
  exact Subtype.coe_lt_coe.1 (h (w⁻¹ r) (w⁻¹ s) (by simpa using hrs))

/-- The standardization of {lean}`i` is the identity exactly when {lean}`i` is monotone. -/
theorem standardize_eq_one_iff {i : Fin n → α} : standardize i = 1 ↔ Monotone i := by
  rw [standardize_def, inv_eq_one]
  exact sort_eq_refl_iff_monotone

/-- For a monotone {lean}`g`, a permutation {lean}`w` is recovered as the standardization of the
word $`g \circ w` exactly when its inverse is increasing on every level set of {lean}`g`. -/
theorem standardize_comp_eq_self_iff {g : Fin n → α} (hg : Monotone g) {w : Equiv.Perm (Fin n)} :
    standardize (g ∘ w) = w ↔ ∀ ⦃a b : Fin n⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b := by
  have hcomp : (g ∘ w) ∘ ⇑w⁻¹ = g := by rw [Equiv.Perm.inv_def, Equiv.comp_symm_eq]
  rw [standardize_def, inv_eq_iff_eq_inv, eq_comm, eq_sort_iff, hcomp, and_iff_right hg]
  -- What remains is stability, with weak inequalities.
  simpa [IsStable] using w⁻¹.injective.forall_le_imp_le_iff_forall_lt_imp_lt (f := g)

/-- The word {lean}`i` read in the order of the inverse of its standardization is monotone. -/
theorem monotone_comp_standardize_inv (i : Fin n → α) : Monotone (i ∘ ⇑(standardize i)⁻¹) := by
  rw [standardize_def, inv_inv]
  exact monotone_sort i

/-- The standardization of a word depends only on the order of its letters. -/
theorem standardize_comp_of_strictMono {f : α → β} (hf : StrictMono f) (i : Fin n → α) :
    standardize (f ∘ i) = standardize i :=
  standardize_eq_iff.2 fun x y hxy ↦ by
    rw [standardize_lt_standardize_iff] at hxy
    simpa only [Prod.Lex.toLex_lt_toLex, Function.comp_apply, hf.lt_iff_lt,
      hf.injective.eq_iff] using hxy

/-- The product of the standardizations of two words {lean}`i` and {lean}`j` is the standardization
of the word $`x \mapsto (i(\operatorname{standardize}(j)(x)), j(x))` on the alphabet
$`\alpha \times \beta` with the lexicographic order. -/
theorem standardize_mul_standardize (i : Fin n → α) (j : Fin n → β) :
    standardize i * standardize j = standardize fun x ↦ toLex (i (standardize j x), j x) := by
  refine (standardize_eq_iff.2 fun x y hxy ↦ ?_).symm
  simp only [Equiv.Perm.mul_apply, standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex,
    toLex_inj, Prod.mk.injEq] at hxy ⊢
  tauto

end Tuple
