/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Dynamics.Entropy.Language
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Growth
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological entropy of one-step subshifts of finite type

For a finite alphabet $`\alpha` and any relation $`A : \alpha \to \alpha \to \mathrm{Bool}`, the
one-sided one-step subshift of finite type {forward_lean}`(TauCeti.sftOneSided A : Set (ℕ → α))`
consists of the sequences $`x` with $`A(x(k), x(k + 1))` for every $`k`. Its topological entropy
under the shift is $`\log` of the spectral radius of the $`0`-$`1` transition matrix $`M` of $`A`:

```leanTerm
fun (α : Type) [Fintype α] [UniformSpace α] (A : α → α → Bool) =>
  Dynamics.coverEntropy (SymbolicDynamics.FullShift.shift (1 : ℕ)) (TauCeti.sftOneSided A) =
    ENNReal.log (spectralRadius ℝ (TauCeti.sftTransitionMatrix ℝ A))
```

No symbol needs a successor, and symbols without successors need not be pruned first. The proof
compares the language counts $`L(n)` of {forward_lean (ns := TauCeti)}`sftOneSided A` with the
counts $`N(n)` of admissible words of length $`n + 1`. The path weights $`\prod_k M(w(k), w(k + 1))`
({name}`Matrix.pathWeight`) are the indicators of admissibility, so
$`N(n) = \sum_i (M^n \cdot \mathbf{1})_i`. Every word of
{forward_lean (ns := TauCeti)}`sftOneSided A` is admissible, so $`L (n + 1) \le N n`; conversely,
the prefix of length $`n + 1` of an admissible word of length $`n + \operatorname{card} \alpha + 1`
closes a cycle and is a word of {forward_lean (ns := TauCeti)}`sftOneSided A`, so
$`N(n + \operatorname{card} \alpha) \le (\operatorname{card} \alpha)^{\operatorname{card} \alpha} \cdot L(n + 1)`.
Since $`L` is monotone, $`L` and $`N` have the same exponential growth rate, which is $`\log \rho`
by {name}`Matrix.expGrowthSup_sum_pow_mulVec_eq` (Gelfand's formula and the Perron–Frobenius
theorem). The subshift, its transition matrix and the word comparisons are in
{module}`TauCeti.Dynamics.SymbolicDynamics.FiniteType`.

## Main results

* {forward}`TauCeti.languageCount_sftOneSided`: if every symbol has a successor, the number of words
  of length $`n + 1` read off {forward_lean (ns := TauCeti)}`sftOneSided A` is
  $`\sum_i (M^n \cdot \mathbf{1})_i`.
* {forward}`TauCeti.log_spectralRadius_le_coverEntropy_shift_of_card_sftAdmissibleWords_le`: the
  lower bound $`\log \rho` for any set whose words bound the admissible words up to a shift and a
  factor.
* {forward}`TauCeti.coverEntropy_shift_sftOneSided`: the entropy formula, for every relation $`A`.
* {forward}`TauCeti.coverEntropyInf_shift_sftOneSided`: the same formula for the $`\liminf` entropy.

## References

* D. Lind and B. Marcus, _An Introduction to Symbolic Dynamics and Coding_, Cambridge University
  Press, 1995, §4.1 and Theorem 4.3.1.
* P. Walters, _An Introduction to Ergodic Theory_, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 7.13.
-/

public section

open Dynamics Set ExpGrowth SymbolicDynamics.FullShift
open scoped Matrix ENNReal

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If every symbol has a successor, the words of length $`n + 1` read off {lean}`sftOneSided A` are
counted by $`\sum_i (M^n \cdot \mathbf{1})_i` for the transition matrix $`M` of {lean}`A`. -/
theorem languageCount_sftOneSided {R : Type*} [CommSemiring R] {A : α → α → Bool}
    (hrow : ∀ i, ∃ j, A i j) (n : ℕ) :
    (languageCount (sftOneSided A) (n + 1) : R) = ∑ i, (sftTransitionMatrix R A ^ n *ᵥ 1) i := by
  have hwords : wordsOf (sftOneSided A) (n + 1) = (sftAdmissibleWords A n : Set _) := by
    ext w
    simp [mem_wordsOf_sftOneSided hrow]
  rw [languageCount_def, hwords, ncard_coe_finset, card_sftAdmissibleWords]

omit [DecidableEq α] in
/-- For a finite discrete alphabet and any relation {lean}`A`, if the admissible words of length
$`n + k + 1` are at most {lean}`b` times the words of length $`n + 1` of a set
$`Y \subseteq \mathbb{N} \to \alpha`, then the topological entropy of {lean}`Y` under the shift is
at least $`\log(\operatorname{spectralRadius}(\mathbb{R}, M))` for the $`0`-$`1` transition matrix
$`M` of {lean}`A`. -/
theorem log_spectralRadius_le_coverEntropy_shift_of_card_sftAdmissibleWords_le
    [UniformSpace α] [DiscreteUniformity α] (A : α → α → Bool) {Y : Set (ℕ → α)} {k b : ℕ}
    (h : ∀ n, (sftAdmissibleWords A (n + k)).card ≤ b * languageCount Y (n + 1)) :
    ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) ≤ coverEntropy (shift (1 : ℕ)) Y := by
  classical
  set L : ℕ → ℝ≥0∞ := fun n ↦ (languageCount Y n : ℝ≥0∞)
  set N : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (∑ i, (sftTransitionMatrix ℝ A ^ n *ᵥ 1) i)
  have hmono : Monotone L := fun _ _ h ↦ Nat.cast_le.2 (languageCount_mono _ h)
  have hNL (n : ℕ) : N (n + k) ≤ (b : ℝ≥0∞) * L (n + k + 1) := by
    simp only [N, ← card_sftAdmissibleWords (R := ℝ), ENNReal.ofReal_natCast]
    calc _ ≤ ((b * languageCount Y (n + 1) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (h n)
      _ ≤ (b : ℝ≥0∞) * L (n + k + 1) := by
          rw [Nat.cast_mul]
          gcongr
          exact hmono (by omega)
  rw [coverEntropy_shift_nat_eq_expGrowthSup, ← hmono.expGrowthSup_comp_add 1,
    ← Matrix.expGrowthSup_sum_pow_mulVec_eq (sftTransitionMatrix_nonneg A)]
  refine expGrowthSup_le_of_eventually_le (b := b) (ENNReal.natCast_ne_top _)
    (Filter.eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact hNL n

omit [DecidableEq α] in
/-- *Entropy of a subshift of finite type.* For a finite discrete alphabet and any relation
{lean}`A`, the one-sided subshift of finite type {lean}`sftOneSided A` has topological entropy
$`\log(\operatorname{spectralRadius}(\mathbb{R}, M))` for the $`0`-$`1` transition matrix $`M` of
{lean}`A`. Symbols without successors need not be pruned first: the language counts and the counts
of admissible words differ by at most the factor {lean}`Fintype.card α ^ Fintype.card α` after a
shift of $`\operatorname{card} \alpha`. -/
theorem coverEntropy_shift_sftOneSided [UniformSpace α] [DiscreteUniformity α]
    (A : α → α → Bool) :
    coverEntropy (shift (1 : ℕ)) (sftOneSided A) =
      ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) := by
  classical
  set L : ℕ → ℝ≥0∞ := fun n ↦ (languageCount (sftOneSided A) n : ℝ≥0∞)
  set N : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (∑ i, (sftTransitionMatrix ℝ A ^ n *ᵥ 1) i)
  have hmono : Monotone L := fun _ _ h ↦ Nat.cast_le.2 (languageCount_mono _ h)
  have hLN (n : ℕ) : L (n + 1) ≤ N n := by
    simp only [L, N, ← card_sftAdmissibleWords (R := ℝ), ENNReal.ofReal_natCast, Nat.cast_le]
    exact languageCount_sftOneSided_le A n
  refine le_antisymm ?_ (log_spectralRadius_le_coverEntropy_shift_of_card_sftAdmissibleWords_le A
    (card_sftAdmissibleWords_le_mul_languageCount A))
  rw [coverEntropy_shift_nat_eq_expGrowthSup, ← hmono.expGrowthSup_comp_add 1,
    ← Matrix.expGrowthSup_sum_pow_mulVec_eq (sftTransitionMatrix_nonneg A)]
  exact expGrowthSup_monotone hLN

omit [DecidableEq α] in
/-- The $`\liminf` topological entropy of a subshift of finite type is also
$`\log(\operatorname{spectralRadius}(\mathbb{R}, M))`. -/
theorem coverEntropyInf_shift_sftOneSided [UniformSpace α] [DiscreteUniformity α]
    (A : α → α → Bool) :
    coverEntropyInf (shift (1 : ℕ)) (sftOneSided A) =
      ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) :=
  (coverEntropyInf_eq_coverEntropy _ (mapsTo_shift_sftOneSided A)).trans
    (coverEntropy_shift_sftOneSided A)

end TauCeti
