/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur
import scripts.DocRoles

set_option doc.verso true

/-!
# Gessel's expansion of the skew Schur functions

For Young diagrams $`\mu` and $`\lambda`, the skew Schur function $`s_{\lambda/\mu}`, viewed as a
quasisymmetric function, is the sum of the fundamental quasisymmetric functions
$`F_{\operatorname{comp}(T)}` over the standard tableaux $`T` of the skew shape $`\lambda/\mu`:

$`\iota(s_{\lambda/\mu}) = \sum_T F_{\operatorname{comp}(T)}`.

Here $`\operatorname{comp}(T)` is the composition of $`n = |\lambda| - |\mu|` whose descent
positions are the descents of $`T` ({name}`TauCeti.SkewStandardYoungTableau.descents`), the labels
$`i` such that $`i + 1` lies in a row strictly below $`i`, and $`F_{\alpha}` sits in degree $`n`.
Both sides vanish unless $`\mu \le \lambda`: the skew Schur function by
{name}`TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`, and the sum because there are no
standard tableaux of shape $`\lambda/\mu`. Read in the fundamental basis, the coordinate of
$`\iota(s_{\lambda/\mu})` at $`F_{\alpha}`, for a composition $`\alpha` of $`n`, is the number of
standard tableaux of shape $`\lambda/\mu` with descent composition $`\alpha`.

The identity is checked in every finite alphabet: the specialization of $`s_{\lambda/\mu}` is the
skew Schur polynomial ({name}`TauCeti.SymmetricFunction.specialization_skewSchur`), whose expansion
in the fundamental quasisymmetric polynomials is Gessel's expansion in finitely many variables
({name}`TauCeti.skewSchurPoly_eq_sum_fundamentalQuasisymmetric`). For an empty inner diagram this is
the expansion of a Schur function,
{name (scope := "TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Schur")}`TauCeti.SymmetricFunction.toQuasisymmetricFunction_of_stableSchur_shapePartition`,
whose proof this file follows.

## Main results

* {forward}`TauCeti.SymmetricFunction.toQuasisymmetricFunction_skewSchur`: Gessel's expansion of a
  skew Schur function in the ring of quasisymmetric functions.
* {forward}`TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur`: the
  fundamental coordinates of $`\iota(s_{\lambda/\mu})` count the standard tableaux of shape
  $`\lambda/\mu` by descent composition.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti.SymmetricFunction

open Finset

variable {R : Type*} [CommRing R]

/-- *Gessel's expansion of a skew Schur function*: for Young diagrams $`\mu` and $`\lambda`, the
image $`\iota(s_{\lambda/\mu})` of the skew Schur function $`s_{\lambda/\mu}` is the sum, over the
standard tableaux $`T` of shape $`\lambda/\mu`, of the fundamental quasisymmetric function
$`F_{\alpha}` of degree $`|\lambda| - |\mu|` for the composition $`\alpha` of $`|\lambda| - |\mu|`
whose descent positions are the descents of $`T`. -/
theorem toQuasisymmetricFunction_skewSchur (inner outer : YoungDiagram) :
    toQuasisymmetricFunction R (skewSchur R inner outer) =
      ∑ T : SkewStandardYoungTableau inner outer, DirectSum.of _ (outer.card - inner.card)
        (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet (outer.card - inner.card) T.descents)) :=
  QuasisymmetricFunction.ext_specialization fun d => by
    simp [skewSchurPoly_eq_sum_fundamentalQuasisymmetric]

open Classical in
/-- *The fundamental coordinates of a skew Schur function*: for Young diagrams $`\mu` and $`\lambda`
and a composition {lean}`α` of $`|\lambda| - |\mu|`, the coordinate of $`\iota(s_{\lambda/\mu})` at
$`F_{\alpha}` in the fundamental basis is the number of standard tableaux of shape $`\lambda/\mu`
whose descent composition is {lean}`α`. -/
theorem fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur (inner outer : YoungDiagram)
    (α : Composition (outer.card - inner.card)) :
    (QuasisymmetricFunction.fundamentalBasis R).repr
        (toQuasisymmetricFunction R (skewSchur R inner outer)) ⟨outer.card - inner.card, α⟩ =
      #{T : SkewStandardYoungTableau inner outer |
        Composition.ofDescentSet (outer.card - inner.card) T.descents = α} := by
  simp [toQuasisymmetricFunction_skewSchur, ← stableFundamentalQuasisymmetricBasis_apply,
    Finsupp.single_apply, Finset.sum_boole, eq_comm (a := α)]

end TauCeti.SymmetricFunction
