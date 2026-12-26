/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

-- Non-public: the degree sum the identity is read off is used only inside the proofs below; no
-- statement here mentions the character table.
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# The sum of the squares of the numbers of standard Young tableaux

For every $`n`,

$`\sum_{\mu \vdash n} (f^{\mu})^2 = n!`,

where $`f^{\mu}` is the number of standard Young tableaux of shape $`\mu`. Both sides count
$`|S_n|`: the right-hand side directly, and the left-hand side because the Specht modules $`S^{\mu}`
are a complete list of the irreducible representations of $`S_n` and $`f^{\mu}` is the degree of
$`S^{\mu}`, so that the sum is the sum of the squares of the degrees of the irreducibles. The
identity has an equivalent bijective reading through the RSK correspondence, which matches a
permutation of {forward_lean}`Fin n` with a pair of standard tableaux of a common shape.

Substituting the hook-length formula writes each summand in terms of the shape alone, and
comparing a single summand with the whole sum bounds $`f^{\mu}` by $`\sqrt{n!}`.

## Main results

* {forward}`TauCeti.sum_sq_standardCount`: *the sum-of-squares identity*
  $`\sum_{\mu \vdash n} (f^{\mu})^2 = n!`.
* {forward}`TauCeti.sum_sq_factorial_div_prod_hookLength`: the same identity with $`f^{\mu}` written
  by the hook-length formula.
* {forward}`TauCeti.standardCount_sq_le_factorial`: the resulting bound $`f^{\mu} \le \sqrt{n!}` for
  a single shape, in the form $`(f^{\mu})^2 \le n!`.

## References

* B. E. Sagan, _The Symmetric Group_, 2nd ed. (2001), Chapter 2 for the classification of the
  irreducibles of $`S_n`, and Chapter 3 for the RSK proof of the identity.
* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 4.
-/

public section

open Finset Nat

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

/-- *The sum-of-squares identity for standard Young tableaux*: the squares of the numbers $`f^{\mu}`
of standard Young tableaux, summed over the partitions $`\mu` of {lean}`n`, give {lean}`n !`.

Both sides count $`|S_n|`. On the left, $`f^{\mu}` is the degree of the Specht module $`S^{\mu}` and
the Specht modules are a complete list of the irreducible representations of $`S_n`, so the sum is
the sum of the squares of the degrees of the irreducibles. Equivalently, by the RSK correspondence
the summands count the pairs of standard tableaux of a common shape. -/
theorem sum_sq_standardCount (n : ℕ) :
    ∑ μ : n.Partition, standardCount (ofPartition μ) ^ 2 = n ! := by
  rw [← sum_finrank_spechtModule_sq (R := ℚ) n]
  exact Finset.sum_congr rfl fun μ _ => by rw [finrank_spechtModule μ]

/-- *The sum-of-squares identity with the hook-length formula substituted*: the shapes alone
determine the summands, each being {lean}`n !` divided by the product of the hook lengths. -/
theorem sum_sq_factorial_div_prod_hookLength (n : ℕ) :
    ∑ μ : n.Partition,
        (n ! / ∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c) ^ 2 = n ! := by
  refine .trans (Finset.sum_congr rfl fun μ _ => ?_) (sum_sq_standardCount n)
  rw [standardCount_eq_factorial_div_prod_hookLength, card_ofPartition]

/-- *A single shape has at most {forward_lean}`√(n !)` standard Young tableaux*, in the form
$`(f^{\mu})^2 \le n!` for a diagram {lean}`μ` with $`n` cells. -/
theorem standardCount_sq_le_factorial (μ : YoungDiagram) :
    standardCount μ ^ 2 ≤ μ.card ! := by
  have h := Finset.single_le_sum
    (f := fun ν : μ.card.Partition => standardCount (ofPartition ν) ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (shapePartition μ))
  simp only [ofPartition_shapePartition] at h
  rw [← sum_sq_standardCount μ.card]
  exact h

end TauCeti
