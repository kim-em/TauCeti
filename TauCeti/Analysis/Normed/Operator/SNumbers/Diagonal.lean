/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Approximation
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# s-numbers of diagonal operators

For $`1 \le p \le \infty` and a bounded coefficient family $`\sigma` with nonincreasing magnitudes,
the diagonal operator $`D_{\sigma}` = {name}`lp.diagonalCLM` $`\sigma`,
$`(D_{\sigma} x)_i = \sigma_i x_i`, on the sequence space $`\mathcal{l}^p` has the same s-numbers
for every strict s-number sequence: $`s_n(D_{\sigma}) = |\sigma_n|`. This holds on
$`\mathcal{l}^p(\mathbb{N}, \mathbb{k})` and on the finite sequence spaces
$`\mathcal{l}_p^m = \mathcal{l}^p(\operatorname{Fin}(m), \mathbb{k})`, where moreover
$`s_n(D_{\sigma}) = 0` for $`n \ge m`. The operator norm $`\|D_{\sigma}\| = \sup |\sigma_i|` is
{name}`lp.norm_diagonalCLM`. For an s-number sequence that is not strict, $`|\sigma_n|` is still an
upper bound.

The upper bound holds for every s-number sequence, since s-numbers are bounded by approximation
numbers and retaining the first $`n` coordinates approximates $`D_{\sigma}` within $`|\sigma_n|`.
For the lower bound, $`D_{\sigma}` has a left inverse of norm at most $`|\sigma_n|^{-1}` on the span
$`M` of the first $`n + 1` coordinate vectors
({name}`lp.exists_comp_diagonalCLM_comp_subtypeL_eq_id`). So the identity of $`M`, a space of rank
$`n + 1`, factors through $`D_{\sigma}`, and strictness normalizes it at index $`n`
({name}`TauCeti.SNumbers.IsStrictSNumberSequence.le_of_comp_eq_id`). The lower bound needs
strictness: the identity of $`\mathcal{l}_1^m` is the diagonal operator with all coefficients $`1`,
and by Grothendieck's inequality its Hilbert numbers at index $`n` are at most a constant times
$`(n + 1)^{-1/2}`, hence below $`1` for large $`n < m`.

Both bounds hold on any index type, for coefficients in any order: the coefficients outside a set of
at most $`n` indices bound $`s_n(D_{\sigma})` from above, and for a strict sequence the coefficients
on a set of more than $`n` indices bound it from below. {name}`TauCeti.SNumbers.SNumberFamily` needs
the sequence space in the universe of the scalar field, so these general statements take a scalar
field in the universe $`\max(u, v)` of an index type $`\iota : \operatorname{Type}(v)`; the index
types $`\mathbb{N}` and {forward_lean}`Fin m` then work over a scalar field in any universe.

## Main declarations

* {forward}`TauCeti.SNumbers.IsSNumberSequence.apply_diagonalCLM_le_of_card`,
  {forward}`TauCeti.SNumbers.IsStrictSNumberSequence.le_apply_diagonalCLM`: the upper and strict
  lower bounds on an arbitrary index type.
* {forward}`TauCeti.SNumbers.IsStrictSNumberSequence.apply_diagonalCLM`:
  $`s_n(D_{\sigma}) = |\sigma_n|` on $`\mathcal{l}^p(\mathbb{N}, \mathbb{k})`.
* {forward}`TauCeti.SNumbers.IsStrictSNumberSequence.apply_diagonalCLM_fin`:
  $`s_k(D_{\sigma}) = |\sigma_k|` on $`\mathcal{l}^p(\operatorname{Fin}(m), \mathbb{k})` for
  $`k < m`.
* {forward}`TauCeti.SNumbers.IsSNumberSequence.apply_diagonalCLM_le`,
  {forward}`TauCeti.SNumbers.IsSNumberSequence.apply_diagonalCLM_fin_le`: the upper bound
  $`s_n(D_{\sigma}) \le |\sigma_n|` for every s-number sequence.
* {forward}`TauCeti.SNumbers.IsSNumberSequence.apply_diagonalCLM_fin_eq_zero_of_le`:
  $`s_n(D_{\sigma}) = 0` on $`\mathcal{l}^p(\operatorname{Fin}(m), \mathbb{k})` for $`n \ge m`.

## References

* A. Pietsch, _s-Numbers of operators in Banach spaces_, Studia Math. 51 (1974), §7.
* A. Pietsch, _Eigenvalues and s-Numbers_, Cambridge University Press (1987), Chapter 2.
-/

public section

open scoped lp ENNReal NNReal

universe u v

namespace TauCeti.SNumbers

section General

variable {ι : Type v} {𝕜 : Type (max u v)} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : SNumberFamily 𝕜}

/-- Every s-number sequence of a diagonal operator on $`\mathcal{l}^p(\iota, \mathbb{k})` is bounded
at index {lean}`n` by any bound on the coefficients outside a set of at most {lean}`n` indices. -/
theorem IsSNumberSequence.apply_diagonalCLM_le_of_card (hs : IsSNumberSequence s)
    (d : ℓ^∞(ι, 𝕜)) {n : ℕ} {t : Finset ι} (ht : t.card ≤ n) {C : ℝ≥0}
    (hC : ∀ i ∉ t, ‖d i‖₊ ≤ C) : s (lp.diagonalCLM (p := p) d) n ≤ C :=
  (hs.le_singularValue _ n).trans (lp.singularValue_diagonalCLM_le d ht hC)

/-- Every strict s-number sequence of a diagonal operator on $`\mathcal{l}^p(\iota, \mathbb{k})` is
bounded below at index {lean}`n` by any lower bound on the coefficients over a set of more than
{lean}`n` indices. -/
theorem IsStrictSNumberSequence.le_apply_diagonalCLM (hs : IsStrictSNumberSequence s)
    (d : ℓ^∞(ι, 𝕜)) {n : ℕ} {t : Finset ι} (ht : n < t.card) {c : ℝ≥0}
    (hc : ∀ i ∈ t, c ≤ ‖d i‖₊) : c ≤ s (lp.diagonalCLM (p := p) d) n := by
  rcases eq_zero_or_pos c with h | h
  · exact h ▸ zero_le
  obtain ⟨M, B, hM, hB, hBDA⟩ := lp.exists_comp_diagonalCLM_comp_subtypeL_eq_id (p := p) d t h hc
  exact hs.le_of_comp_eq_id B _ M.subtypeL hBDA (by simpa [hM] using ht) <|
    (mul_le_of_le_one_right' (by exact_mod_cast Submodule.norm_subtypeL_le M)).trans hB

end General

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : SNumberFamily 𝕜}

namespace IsSNumberSequence

variable (hs : IsSNumberSequence s)
include hs

/-- Every s-number sequence of a diagonal operator on $`\mathcal{l}^p(\mathbb{N}, \mathbb{k})` with
nonincreasing coefficient magnitudes is bounded by the magnitude of the coefficient of the same
index. -/
theorem apply_diagonalCLM_le (d : ℓ^∞(ℕ, 𝕜)) (hd : Antitone fun i ↦ ‖d i‖) (n : ℕ) :
    s (lp.diagonalCLM (p := p) d) n ≤ ‖d n‖₊ :=
  (hs.le_singularValue _ n).trans_eq (lp.singularValue_diagonalCLM d hd n)

/-- Every s-number sequence of a diagonal operator on {lean}`ℓ^p(Fin m, 𝕜)` with nonincreasing
coefficient magnitudes is bounded by the magnitude of the coefficient of the same index. -/
theorem apply_diagonalCLM_fin_le {m : ℕ} (d : ℓ^∞(Fin m, 𝕜)) (hd : Antitone fun i ↦ ‖d i‖)
    (k : Fin m) : s (lp.diagonalCLM (p := p) d) k ≤ ‖d k‖₊ :=
  hs.apply_diagonalCLM_le_of_card d (Fin.card_Iio k).le fun i hi ↦ hd (by simpa using hi)

/-- Every s-number sequence of a diagonal operator on {lean}`ℓ^p(Fin m, 𝕜)` vanishes from index
{lean}`m` on. -/
theorem apply_diagonalCLM_fin_eq_zero_of_le {m n : ℕ} (d : ℓ^∞(Fin m, 𝕜)) (hmn : m ≤ n) :
    s (lp.diagonalCLM (p := p) d) n = 0 :=
  le_antisymm (hs.apply_diagonalCLM_le_of_card d (t := Finset.univ) (by simpa using hmn)
    (by simp)) zero_le

end IsSNumberSequence

namespace IsStrictSNumberSequence

variable (hs : IsStrictSNumberSequence s)
include hs

/-- *Strict s-numbers of a diagonal operator.* Every strict s-number sequence of a diagonal operator
on $`\mathcal{l}^p(\mathbb{N}, \mathbb{k})` with nonincreasing coefficient magnitudes is the
sequence of those magnitudes. -/
theorem apply_diagonalCLM (d : ℓ^∞(ℕ, 𝕜)) (hd : Antitone fun i ↦ ‖d i‖) (n : ℕ) :
    s (lp.diagonalCLM (p := p) d) n = ‖d n‖₊ :=
  le_antisymm (hs.toIsSNumberSequence.apply_diagonalCLM_le d hd n) <|
    hs.le_apply_diagonalCLM d (t := Finset.range (n + 1)) (by simp)
      fun i hi ↦ hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- *Strict s-numbers of a finite diagonal operator.* Every strict s-number sequence of a
diagonal operator on {lean}`ℓ^p(Fin m, 𝕜)` with nonincreasing coefficient magnitudes takes the value
{lean}`‖d k‖` at each index $`k < m`. -/
theorem apply_diagonalCLM_fin {m : ℕ} (d : ℓ^∞(Fin m, 𝕜)) (hd : Antitone fun i ↦ ‖d i‖)
    (k : Fin m) : s (lp.diagonalCLM (p := p) d) k = ‖d k‖₊ :=
  le_antisymm (hs.toIsSNumberSequence.apply_diagonalCLM_fin_le d hd k) <|
    hs.le_apply_diagonalCLM d (t := Finset.Iic k) (by simp)
      fun i hi ↦ hd (Finset.mem_Iic.mp hi)

end IsStrictSNumberSequence

end TauCeti.SNumbers
