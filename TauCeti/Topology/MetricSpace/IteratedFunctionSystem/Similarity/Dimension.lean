/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Basic

import TauCeti.InformationTheory.Coding.KraftEquality
import scripts.DocRoles

set_option doc.verso true

/-!
# The similarity dimension of an iterated function system

The _similarity dimension_ of an iterated function system $`F` (a {name}`TauCeti.IFS` indexed by
$`\iota` on $`X`) with finitely many maps is the real number $`s` with
$`\sum_{i} \operatorname{ratio}(F, i)^s = 1`. Since the ratios lie in $`(0, 1)`, it exists and is
unique for a nonempty index type, and it is nonnegative
({name (scope := "TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation")}`NNReal.existsUnique_sum_rpow_eq_one`
and
{name (scope := "TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation")}`NNReal.nonneg_of_sum_rpow_eq_one`,
applied to {name}`TauCeti.IFS.ratio_pos` for $`F` and {name}`TauCeti.IFS.ratio_lt_one` for $`F`).
Its defining equation propagates to words: the $`s`-th powers of the ratios of the words of length
$`n` sum to $`\left(\sum_{i} \operatorname{ratio}(F, i)^s\right)^n`
({forward}`TauCeti.IFS.sum_wordRatio_ofFn_rpow`), hence to $`1`, and they sum to $`1` over every
finite set of words such that each sequence of indices has exactly one of them as a prefix
({forward}`TauCeti.IFS.sum_wordRatio_rpow_eq_one`). Such sets of words, for instance the words whose
ratio is at most $`\rho` but whose longest proper prefix has ratio greater than $`\rho`, index the
covers of the attractor by images of comparable size.

The similarity dimension bounds the dimensions of the attractor from above for every system, and
equals its Hausdorff dimension for a similarity system
({name (scope := "TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic")}`TauCeti.IFS.IsSimilarity`)
under the open set condition. The results of this file hold for every system and use neither
similarities nor Hausdorff measure.

## References

* J. E. Hutchinson, _Fractals and self similarity_, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 5.1.
* C. J. Bishop and Y. Peres, _Fractals in Probability and Analysis_, Lemma 2.2.4.
-/

public section

open scoped NNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] (F : IFS ι X)

/-- The {lean}`s`-th powers of the ratios of the words of length {lean}`n` sum to the {lean}`n`-th
power of the sum of the {lean}`s`-th powers of the ratios. In particular they sum to $`1` when
{lean}`s` is the similarity dimension (Bishop and Peres, Lemma 2.2.4(i)). -/
theorem sum_wordRatio_ofFn_rpow [Fintype ι] (n : ℕ) (s : ℝ) :
    ∑ v : Fin n → ι, F.wordRatio (List.ofFn v) ^ s = (∑ i, F.ratio i ^ s) ^ n := by
  simp [Fintype.sum_pow, NNReal.finsetProd_rpow]

/-- The {lean}`s`-th power of the ratio of a word is the product of the {lean}`s`-th powers of the
ratios of its letters. -/
theorem wordRatio_rpow (w : List ι) (s : ℝ) :
    F.wordRatio w ^ s = (w.map fun i ↦ F.ratio i ^ s).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [NNReal.mul_rpow, ih]

/-- Let {lean}`s` satisfy {lean}`∑ i, F.ratio i ^ s = 1`, and let {lean}`P` be a finite set of words
such that every sequence of indices has exactly one prefix in {lean}`P`. Then the {lean}`s`-th
powers of the ratios of the words of {lean}`P` sum to $`1` (Bishop and Peres, Lemma 2.2.4(i)). -/
theorem sum_wordRatio_rpow_eq_one [Fintype ι] {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1)
    {P : Finset (List ι)}
    (hP : ∀ ω : ℕ → ι, ∃! w, w ∈ P ∧ List.ofFn (fun k : Fin w.length ↦ ω k) = w) :
    ∑ w ∈ P, F.wordRatio w ^ s = 1 := by
  simpa [wordRatio_rpow] using sum_prod_map_eq_one_of_existsUnique_prefix hs hP

end TauCeti.IFS
