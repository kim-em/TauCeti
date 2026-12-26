/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Koszul complex of the polynomial variables

Over any commutative ring $`R`, the variables $`X_0, \ldots, X_{n-1}` of
$`S = R[X_0, \ldots, X_{n-1}]` form a weakly regular sequence
({name}`MvPolynomial.isWeaklyRegular_map_X`), so their Koszul complex

$`0 \to \bigwedge^n S^n \to \cdots \to \bigwedge^2 S^n \to S^n \to S`

is acyclic in positive degrees, and with {name}`TauCeti.koszulComplex.homologyZeroEquivSpan` it
resolves $`S / (X_0, \ldots, X_{n-1}) \simeq R`. In degree one this says that every relation
$`\sum_i a_i X_i = 0` with $`a_i \in S` is an $`S`-combination of the Koszul relations
$`X_j e_i - X_i e_j`. Reading $`X_i` as the symbol of the partial derivative $`\partial_i`, this
describes the relations among constant-coefficient differential operators built from the partial
derivatives.

## Main results

* {forward}`TauCeti.koszulComplex.exactAt_X`: the Koszul complex of the polynomial variables is
  exact in every positive degree.

## References

* [The Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F)
-/

public section

namespace TauCeti.koszulComplex

open MvPolynomial

/-- *The Koszul complex of the polynomial variables is acyclic in positive degrees*: for the
variables $`X_0, \ldots, X_{n-1}` of $`R[X_0, \ldots, X_{n-1}]`, over any commutative ring
{lean}`R`, the Koszul complex has $`H_{k+1} = 0` for every {lean}`k`. -/
theorem exactAt_X {R : Type*} [CommRing R] (n k : ℕ) :
    (koszulComplex (Fintype.linearCombination (MvPolynomial (Fin n) R)
      (X : Fin n → MvPolynomial (Fin n) R))).ExactAt (k + 1) :=
  exactAt_of_isWeaklyRegular _
    (by simpa only [List.ofFn_eq_map] using isWeaklyRegular_map_X _ (List.nodup_finRange n)) k

end TauCeti.koszulComplex
