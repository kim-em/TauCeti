/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama
import scripts.DocRoles

set_option doc.verso true

/-!
# The Murnaghan–Nakayama rule in the symmetric functions

In the ring $`\Lambda_R` of symmetric functions over a commutative ring, multiplying a Schur
function by the power sum $`p_r`, for $`r \ne 0`, adds rim hooks with signs:

$`p_r \cdot s_{\nu} = \sum_{\mu} (-1)^{ht(\mu/\nu)} s_{\mu}`,

the sum running over the partitions $`\mu` of $`|\nu| + r` whose Young diagram contains that of
$`\nu` with a rim hook as complement ({name}`YoungDiagram.IsRimHook`), and $`ht(\mu/\nu)` being one
less than the number of rows the rim hook meets ({name}`YoungDiagram.rimHookHeight`). The identity
descends from the rule in finitely many variables ({name}`TauCeti.psum_mul_schurPoly`), both in
homogeneous degree $`n + r` ({forward}`TauCeti.stableSymmetricMul_stableSchur_stablePsum`) and in
$`\Lambda_R` ({forward}`TauCeti.SymmetricFunction.of_stablePsum_mul_of_stableSchur`).

## Main results

* {forward}`TauCeti.stableSymmetricMul_stableSchur_stablePsum`,
  {forward}`TauCeti.SymmetricFunction.of_stablePsum_mul_of_stableSchur`: *the Murnaghan–Nakayama
  rule* $`p_r \cdot s_\nu = \sum (-1)^{\operatorname{ht}(\mu/\nu)} s_\mu` over rim hooks.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 3, Example 11.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Theorem 7.17.1.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum YoungDiagram

variable {R : Type*} [CommRing R] {n r : ℕ}

open scoped Classical in
/-- *The Murnaghan–Nakayama rule for Schur functions* in degree $`n + r`: for $`r \ne 0`,
multiplying the Schur function $`s_{\nu}` of a partition {lean}`ν` of {lean}`n` by the power sum
$`p_r` gives the sum of the $`(-1)^{ht(\mu/\nu)} s_{\mu}` over the partitions $`\mu` of $`n + r`
whose Young diagram contains that of {lean}`ν` with a rim hook as complement. -/
theorem stableSymmetricMul_stableSchur_stablePsum (ν : n.Partition) (hr : r ≠ 0) :
    stableSymmetricMul R n r (stableSchur R ν) (stablePsum R hr) =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsRimHook (ofPartition ν),
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition ν) • stableSchur R μ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stablePsum, mul_comm, psum_mul_schurPoly _ (Nat.pos_of_ne_zero hr),
    map_sum, Submodule.coe_sum]
  simp [coe_stableSymmetricProj_stableSchur, smul_eq_C_mul]

namespace SymmetricFunction

open scoped Classical in
/-- *The Murnaghan–Nakayama rule* in the symmetric functions: for a partition {lean}`ν` of {lean}`n`
and $`r \ne 0`, $`p_r \cdot s_{\nu} = \sum_{\mu} (-1)^{ht(\mu/\nu)} s_{\mu}`, the sum running over
the partitions $`\mu` of $`n + r` whose Young diagram contains that of {lean}`ν` with a rim hook as
complement. -/
theorem of_stablePsum_mul_of_stableSchur (ν : n.Partition) (hr : r ≠ 0) :
    DirectSum.of _ r (stablePsum R hr) * DirectSum.of _ n (stableSchur R ν) =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsRimHook (ofPartition ν),
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition ν) •
          (DirectSum.of _ (n + r) (stableSchur R μ) : SymmetricFunction R) := by
  rw [mul_comm, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableSymmetricMul_stableSchur_stablePsum, map_sum]
  simp_rw [DirectSum.of_smul]

end SymmetricFunction

end TauCeti
