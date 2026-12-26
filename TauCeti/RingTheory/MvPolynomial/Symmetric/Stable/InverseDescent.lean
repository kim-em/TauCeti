/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InverseDescent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Ribbon
import scripts.DocRoles

set_option doc.verso true

/-!
# Permutations by descents and inverse descents, and the Hall inner product

For a composition $`\alpha = (a_0, \ldots, a_{k-1})` write
$`h_{\alpha} = h_{a_0} \cdots h_{a_{k-1}}` for the product of the complete homogeneous symmetric
functions of its parts. For compositions $`\alpha` and $`\beta` of $`n`, the Hall inner product
$`\langle h_{\alpha}, h_{\beta}\rangle` in the symmetric functions over a commutative ring $`R` is
the image in $`R` of the number of permutations $`w` of {forward_lean}`Fin n` such that $`i + 1` is
a partial sum of $`\alpha` for every descent $`i` of $`w`, and a partial sum of $`\beta` for every
descent $`i` of $`w^{-1}`. Both sides count the matrices of natural numbers with row sums the parts
of $`\alpha` and column sums the parts of $`\beta`.

This is the coarse form of the count of permutations with prescribed descent compositions for $`w`
and $`w^{-1}`. Descents are counted from $`0`, so a descent $`i` corresponds to the partial sum
$`i + 1`. The fine form replaces the $`h_{\alpha}` by the ribbon Schur functions $`r_{\alpha}`: the
Hall inner product $`\langle r_{\alpha}, r_{\beta}\rangle` is the image in $`R` of the number of
permutations $`w` of {forward_lean}`Fin n` such that $`w` has descent composition $`\alpha` and
$`w^{-1}` has descent composition $`\beta`, that is, such that
$`\{i + 1 \mid i \text{ is a descent of } w\}` is the set of interior partial sums of $`\alpha` and
$`\{i + 1 \mid i \text{ is a descent of } w^{-1}\}` is the set of interior partial sums of $`\beta`.
Since $`r_{\alpha} = \sum_{\gamma} (-1)^{\mathcal{l}(\alpha) - \mathcal{l}(\gamma)} h_{\gamma}` over
the compositions $`\gamma` coarser than $`\alpha`
({name}`TauCeti.SymmetricFunction.ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm`), the fine
form follows from the coarse one by inclusion and exclusion
({name}`Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq`).

For instance, for $`n = 3` and $`\alpha = \beta = (2, 1)` the permutations $`w` with descent set
$`\{1\}` are $`0\,2\,1` and $`1\,2\,0` in one-line notation. The inverse of the first is itself, and
the inverse of the second is $`2\,0\,1`, with descent set $`\{0\}`, so
$`\langle r_{2,1}, r_{2,1}\rangle = 1`.

## Main results

* {forward (full := TauCeti.SymmetricFunction.hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset)}`hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset`,
  in the namespace {name}`TauCeti.SymmetricFunction`: $`\langle h_{\alpha}, h_{\beta}\rangle` is the
  image in $`R` of a number of permutations $`w`, counted by the descents of $`w` and of $`w^{-1}`.
* {forward (full := TauCeti.SymmetricFunction.hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq)}`hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq`,
  in the namespace {name}`TauCeti.SymmetricFunction`: $`\langle r_{\alpha}, r_{\beta}\rangle` is the
  image in $`R` of the number of permutations $`w` such that $`w` has descent composition $`\alpha`
  and $`w^{-1}` has descent composition $`\beta`.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.23.
-/

public section

open DirectSum

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *The Hall inner product $`\langle h_{\alpha}, h_{\beta}\rangle` counts permutations by the
descents of $`w` and of $`w^{-1}`*: for compositions {lean}`α` and {lean}`β` of {lean}`n`, it is the
number, cast to the coefficient ring {lean}`R`, of permutations $`w` of {lean}`Fin n` such that
$`i + 1` is a partial sum of {lean}`α` for every descent $`i` of $`w`, and a partial sum of
{lean}`β` for every descent $`i` of $`w^{-1}`. These conditions are stated as inclusions between the
boundaries of compositions. -/
theorem hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset
    {n : ℕ} (α β : Composition n) :
    hallInner R (∏ i, (of _ (α.blocksFun i) (stableHsymm R (α.blocksFun i)) : SymmetricFunction R))
        (∏ j, (of _ (β.blocksFun j) (stableHsymm R (β.blocksFun j)) : SymmetricFunction R)) =
      Nat.card {w : Equiv.Perm (Fin n) //
        (Composition.ofDescentSet n (descentSet w)).boundaries ⊆ α.boundaries ∧
          (Composition.ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ β.boundaries} := by
  rw [α.natCard_perm_descentSet_subset_and_inv_subset_eq_card β,
    hallInner_prod_of_stableHsymm_prod_of_stableHsymm]

/-- *The Hall inner product $`\langle r_{\alpha}, r_{\beta}\rangle` of two ribbon Schur functions
counts permutations by the descent compositions of $`w` and of $`w^{-1}`*: for compositions
{lean}`α` and {lean}`β` of {lean}`n`, it is the number, cast to the coefficient ring {lean}`R`, of
permutations $`w` of {lean}`Fin n` such that $`w` has descent composition {lean}`α` and $`w^{-1}`
has descent composition {lean}`β`. -/
theorem hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq {n : ℕ}
    (α β : Composition n) :
    hallInner R (ribbonSchur R α) (ribbonSchur R β) =
      Nat.card {w : Equiv.Perm (Fin n) //
        Composition.ofDescentSet n (descentSet w) = α ∧
          Composition.ofDescentSet n (descentSet ⇑w⁻¹) = β} := by
  -- Expand `r_α = π(R_α)` and `r_β = π(R_β)` in the `h_γ` and compare with the inclusion and
  -- exclusion formula, term by term.
  rw [Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq,
    ← NoncommSymmetricFunction.toSymmetricFunction_ribbon,
    ← NoncommSymmetricFunction.toSymmetricFunction_ribbon, NoncommSymmetricFunction.ribbon_def,
    NoncommSymmetricFunction.ribbon_def]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    NoncommSymmetricFunction.toSymmetricFunction_hsymmComposition,
    hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

end TauCeti.SymmetricFunction
