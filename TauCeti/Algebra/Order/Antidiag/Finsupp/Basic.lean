/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# Single functions in the finitely supported antidiagonal

For $`i \in s`, the function {forward_lean (ns := Finset)}`Finsupp.single i (n : ℕ)` is supported in
$`s` and has sum $`n`, so it is an element of
{forward_lean (ns := Finset)}`(s : Finset ℕ).finsuppAntidiag (n : ℕ)`. In particular this
antidiagonal is nonempty when $`s` is.

## Main results

* {forward}`Finset.single_mem_finsuppAntidiag`:
  {forward_lean (ns := Finset)}`Finsupp.single i (n : ℕ) ∈ (s : Finset ℕ).finsuppAntidiag n` for
  $`i \in s`.
-/

public section

namespace Finset

/-- For $`i \in s`, the function {lean}`Finsupp.single i n` is supported in {lean}`s` with sum
{lean}`n`, so it lies in {lean}`s.finsuppAntidiag n`. -/
theorem single_mem_finsuppAntidiag {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] (s : Finset ι) {i : ι} (hi : i ∈ s) (n : μ) :
    Finsupp.single i n ∈ s.finsuppAntidiag n :=
  mem_finsuppAntidiag.2 ⟨by simp [Finsupp.single_apply, hi],
    Finsupp.support_single_subset.trans (singleton_subset_iff.2 hi)⟩

end Finset
