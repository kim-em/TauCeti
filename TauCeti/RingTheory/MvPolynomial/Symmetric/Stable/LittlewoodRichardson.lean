/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson
import scripts.DocRoles

set_option doc.verso true

/-!
# The Littlewood–Richardson rule in the symmetric functions

In the ring $`\Lambda_R` of symmetric functions over a commutative semiring, the product of the
Schur functions of two Young diagrams $`\lambda` and $`\mu` is

$`s_\lambda s_\mu = \sum_\nu c^\nu_{\lambda\mu} s_\nu`,

the sum running over the partitions $`\nu` of $`|\lambda| + |\mu|`, with the Littlewood–Richardson
coefficient $`c^\nu_{\lambda\mu}`, defined as {name}`Nat.card` of {name}`TauCeti.LRTableau` applied
to $`\lambda`, $`\nu`, $`\mu`, the number of Littlewood–Richardson tableaux of shape $`\nu/\lambda`
and content $`\mu`. The identity descends from the rule in finitely many variables
({name}`TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau`), whose sum already
runs over all partitions of $`|\lambda| + |\mu|`, since a symmetric function is determined by its
specializations to the alphabets {forward_lean}`Fin d`.

## Main results

* {forward}`TauCeti.SymmetricFunction.of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau`:
  *the Littlewood–Richardson rule* $`s_\lambda s_\mu = \sum_\nu c^\nu_{\lambda\mu} s_\nu` in
  $`\Lambda_R`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 9, (9.2).
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Theorem A1.3.3.
-/

public section

namespace TauCeti.SymmetricFunction

open MvPolynomial DirectSum YoungDiagram

variable {R : Type*} [CommSemiring R]

/-- *The Littlewood–Richardson rule* in the symmetric functions: for Young diagrams $`\lambda` and
{lean}`μ`, $`s_\lambda s_\mu = \sum_\nu c^\nu_{\lambda\mu} s_\nu`, the sum running over the
partitions $`\nu` of $`|\lambda| + |\mu|`, with the Littlewood–Richardson coefficient
$`c^\nu_{\lambda\mu}`, defined as {name}`Nat.card` of {name (full := TauCeti.LRTableau)}`LRTableau`
applied to $`\lambda`, $`\nu`, $`\mu`. -/
theorem of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau (lam μ : YoungDiagram) :
    (of _ lam.card (stableSchur R (shapePartition lam)) *
        of _ μ.card (stableSchur R (shapePartition μ)) : SymmetricFunction R) =
      ∑ ν : (lam.card + μ.card).Partition,
        Nat.card (LRTableau lam (ofPartition ν) μ) •
          of _ (lam.card + μ.card) (stableSchur R ν) := by
  refine ext_specialization fun d => ?_
  simp only [map_mul, map_sum, map_nsmul, specialization_of, coe_stableSymmetricProj_stableSchur,
    schurPoly_eq_rename, ofPartition_shapePartition]
  rw [← map_mul, diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau, map_sum]
  simp only [map_nsmul]

end TauCeti.SymmetricFunction
