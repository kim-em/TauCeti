/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Jacobson
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular
import scripts.DocRoles

set_option doc.verso true

/-!
# The semisimple quotient of the type-A Hecke algebra

Over a field $`K` and at every unit parameter $`q`, roots of unity included, the quotient of the
Hecke algebra $`H_n(q)` by its Jacobson radical is a product of full matrix algebras over $`K`, one
for each partition $`p` of $`n` whose head $`D^p = S^p / \operatorname{rad} S^p` is nonzero, of size
$`\dim D^p`. Here $`S^p` is the Specht module of Murphy's cellular basis
({name}`TauCeti.TypeAHeckeAlgebra.murphyCellularBasis`) with its bilinear form, and $`D^p \ne 0`
exactly when that form is nonzero ({name}`TauCeti.CellularBasis.cellRadical_eq_top_iff`). This is
the cellular description of the semisimple quotient
({name}`TauCeti.CellularBasis.quotientJacobsonAlgEquiv`) applied to Murphy's basis; it reads the
simple factors off the Specht modules and their forms, and involves no division by quantum integers.

Every partition $`p` whose parts $`p_i` have nonzero quantum factorials $`[p_i]_Q!`, $`Q = q^2`,
indexes a factor ({name}`TauCeti.TypeAHeckeAlgebra.cellForm_murphyCellularBasis_ne_zero`); in
particular the one-column partition $`(1^n)` always does. The one-row partition $`(n)` indexes a
factor exactly when $`[1]_Q [2]_Q \cdots [n]_Q \ne 0`
({name}`TauCeti.TypeAHeckeAlgebra.cellForm_murphyCellularBasis_indiscrete_ne_zero_iff`); then every
partition indexes a factor, since each $`[p_i]_Q!` divides $`[n]_Q!`. Separately, the Hecke algebra
itself is then a product, over all partitions $`p`, of matrix algebras of size the number $`f^p` of
standard tableaux of shape $`p`
({name (scope := "TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split")}`TauCeti.TypeAHeckeAlgebra.nonempty_algEquiv_pi_matrix_of_prod_ne_zero`).

The quotient by the radical has dimension $`\sum_{p, D^p \ne 0} (\dim D^p)^2`
({name}`TauCeti.CellularBasis.finrank_quotient_jacobson`).

## Main results

* {forward}`TauCeti.TypeAHeckeAlgebra.nonempty_quotient_jacobson_algEquiv_pi_matrix`:
  $`H_n(q) / J(H_n(q))`, the quotient of $`H_n(q)` by its Jacobson radical {name}`Ring.jacobson`, is
  isomorphic as a $`K`-algebra to $`\prod_{p,\, D^p \ne 0} M_{\dim D^p}(K)`.

## References

* A. Mathas, _Iwahori–Hecke algebras and Schur algebras of the symmetric group_,
  University Lecture Series 15, AMS (1999), Chapter 3.
* G. E. Murphy, _The representations of Hecke algebras of type $`A_n`_, J. Algebra 173 (1995),
  97–121.
-/

public section

open Module
open scoped TauCeti.PartitionLex

namespace TauCeti.TypeAHeckeAlgebra

variable {K : Type*} [Field K] (q : Kˣ) (n : ℕ)

/-- *The semisimple quotient of the Hecke algebra.* Over a field {lean}`K` and at every unit
parameter {lean}`q`, the quotient of $`H_n(q)` by its Jacobson radical is isomorphic to the product,
over the partitions $`p` of {lean}`n` whose Specht module $`S^p` has nonzero bilinear form, of the
matrix algebras over {lean}`K` of size $`\dim D^p`, where $`D^p = S^p / \operatorname{rad} S^p` is
the head of $`S^p`. -/
theorem nonempty_quotient_jacobson_algEquiv_pi_matrix :
    Nonempty ((TypeAHeckeAlgebra K q n ⧸ Ring.jacobson (TypeAHeckeAlgebra K q n)) ≃ₐ[K]
      ∀ p : {p : (n.Partition)ᵒᵈ // (murphyCellularBasis q n).cellForm p ≠ 0},
        Matrix (Fin (finrank K ((murphyCellularBasis q n).CellModule p.val ⧸
            (murphyCellularBasis q n).cellRadical p.val)))
          (Fin (finrank K ((murphyCellularBasis q n).CellModule p.val ⧸
            (murphyCellularBasis q n).cellRadical p.val))) K) :=
  ⟨(murphyCellularBasis q n).quotientJacobsonAlgEquiv.trans
    (AlgEquiv.piCongrRight fun _ ↦ algEquivMatrix (Module.finBasis K _))⟩

end TauCeti.TypeAHeckeAlgebra
