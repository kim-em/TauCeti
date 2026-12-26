/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The hook-length formula for the rank of a Specht module

Over a nontrivial commutative ring $`R`, the standard polytabloid basis gives the Specht module
$`S^{\mu}` rank equal to the number $`f^{\mu}` of standard Young tableaux of shape $`\mu`
({name}`TauCeti.finrank_spechtModule`). The hook-length formula
({name}`TauCeti.standardCount_mul_prod_hookLength`) computes this rank from the shape alone:

$`\operatorname{rank}_R S^\mu \cdot \prod_{c \in \mu} \operatorname{hookLength}(\mu, c) = n!`.

The quotient $`n! / \prod \text{hooks}` is taken in $`\mathbb{N}`, not in $`R`. For example, in
characteristic three the shape $`(2, 1)` has rank two even though its hook product
$`3 \cdot 1 \cdot 1` vanishes in $`R`. One can also cast the rank into any semifield of
characteristic zero and divide there.

## Main results

* {forward}`TauCeti.finrank_spechtModule_mul_prod_hookLength`: *the hook-length formula for the rank
  of a Specht module*, in multiplicative form.
* {forward}`TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength` and
  {forward}`TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength`: its quotient form
  in $`\mathbb{N}` and in a semifield of characteristic zero.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 20.
* {cite "sagan2001"}[B. E. Sagan, _The Symmetric Group_], Section 3.10.
-/

public section

open Finset Module Nat

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

/-- *The hook-length formula for the rank of a Specht module.* The rank of $`S^{\mu}` times the
product of the hook lengths of the shape {lean}`μ` is {lean}`n !`. -/
theorem finrank_spechtModule_mul_prod_hookLength (μ : n.Partition) :
    finrank R (spechtModule (R := R) μ) *
      ∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c = n ! := by
  rw [finrank_spechtModule, standardCount_mul_prod_hookLength, card_ofPartition]

/-- *The hook-length formula in quotient form*: the rank of $`S^{\mu}` is {lean}`n !` divided by the
product of the hook lengths of the shape {lean}`μ`. The division in $`\mathbb{N}` is exact, by
{name}`YoungDiagram.prod_hookLength_dvd_factorial` at the shape {lean}`YoungDiagram.ofPartition μ`,
which has {lean}`n` cells. -/
theorem finrank_spechtModule_eq_factorial_div_prod_hookLength (μ : n.Partition) :
    finrank R (spechtModule (R := R) μ)
      = n ! / ∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c := by
  rw [finrank_spechtModule, standardCount_eq_factorial_div_prod_hookLength, card_ofPartition]

/-- *The hook-length formula after casting the rank* into a semifield {lean}`K` of characteristic
zero. The coefficient ring {lean}`R` of the Specht module may have arbitrary characteristic. -/
theorem cast_finrank_spechtModule_eq_factorial_div_prod_hookLength
    {K : Type*} [Semifield K] [CharZero K] (μ : n.Partition) :
    (finrank R (spechtModule (R := R) μ) : K)
      = (n ! : K) / ∏ c ∈ (ofPartition μ).cells, ((ofPartition μ).hookLength c : K) := by
  rw [finrank_spechtModule, cast_standardCount_eq_factorial_div_prod_hookLength, card_ofPartition]

end TauCeti
