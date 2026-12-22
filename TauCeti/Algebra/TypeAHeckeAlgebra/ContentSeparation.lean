/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.GeomSum
public import TauCeti.Combinatorics.Young.Addable
import scripts.DocRoles

set_option doc.verso true

/-!
# Split semisimplicity separates the Jucys–Murphy eigenvalues

On the semisimple Hecke algebra $`H_n(q)` with $`Q = q^2` the Jucys–Murphy elements act on the new
box of a one-box branching $`\mu \subset \mu + c` by the eigenvalue
$`Q^{\operatorname{content}(c)}`, and {name}`YoungDiagram.injOn_zpow_cellContent_iff` says that
these eigenvalues separate the addable cells of every diagram of size less than $`n` exactly when
$`Q^d \ne 1` for $`2 \le d \le n`. This file derives that condition from the split-semisimplicity
criterion: over a commutative ring without zero divisors, it holds whenever $`Q \ne 1` and the
product $`\prod_{d=1}^n [d]_Q` of $`Q`-integers is nonzero.

## Main results

* {forward}`YoungDiagram.injOn_zpow_cellContent_of_prod_geom_sum_ne_zero`: without zero divisors,
  the split-semisimplicity criterion $`\prod_{d=1}^n [d]_Q \ne 0` together with $`Q \ne 1` makes the
  powers $`Q^{\operatorname{content}(c)}` separate the addable cells of every diagram of size less
  than $`n`.

## References

* A. Ram, _Seminormal representations of Weyl groups and Iwahori-Hecke algebras_, Proc. London
  Math. Soc. 75 (1997), 99–133, for the Hecke eigenvalues $`Q^{\operatorname{content}}`.
-/

public section

namespace YoungDiagram

/-- *Split semisimplicity separates the Jucys–Murphy eigenvalues.* Over a commutative ring without
zero divisors, if the unit {lean}`Q` is not $`1` and the product $`\prod_{d=1}^n [d]_Q` of the
{lean}`Q`-integers $`[d]_Q = 1 + Q + \cdots + Q^{d - 1}` is nonzero, then on every Young diagram of
size less than {lean}`n` the powers $`Q^{\operatorname{content}(c)}` of distinct addable cells are
distinct. -/
theorem injOn_zpow_cellContent_of_prod_geom_sum_ne_zero {μ : YoungDiagram} {R : Type*}
    [CommRing R] [NoZeroDivisors R] {Q : Rˣ} {n : ℕ} (hQ : (Q : R) ≠ 1)
    (hprod : ∏ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range d, (Q : R) ^ i ≠ 0) (hμ : μ.card < n) :
    Set.InjOn (fun c ↦ ((Q ^ cellContent c : Rˣ) : R)) {c | IsAddable μ c} := by
  refine Units.val_injective.comp_injOn (injOn_zpow_cellContent (fun d hd hdn hQd ↦ ?_) hμ)
  refine (TauCeti.prod_geom_sum_ne_zero_iff hQ _).mp hprod d
    (Finset.mem_Icc.mpr ⟨by omega, hdn⟩) ?_
  rw [← Units.val_pow_eq_pow_val, hQd, Units.val_one]

end YoungDiagram
