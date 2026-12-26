/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Descent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Gessel's expansion of the Schur functions

For a Young diagram $`\mu` with $`n` cells, the Schur function $`s_{\mu}`, viewed as a
quasisymmetric function, is the sum of the fundamental quasisymmetric functions
$`F_{\operatorname{comp}(T)}` over the standard Young tableaux $`T` of shape $`\mu`:

$`\iota(s_{\mu}) = \sum_T F_{\operatorname{comp}(T)}`.

Here $`\operatorname{comp}(T)` is the composition of $`n` whose descent positions are the descents
of $`T`, the labels $`i` such that $`i + 1` lies in a row strictly below $`i`
({name}`TauCeti.StandardYoungTableau.descents`). Both sides are compatible families of polynomials,
so the identity is Gessel's expansion of the Schur polynomials in every finite alphabet
({name}`TauCeti.diagramSchurPoly_eq_sum_fundamentalQuasisymmetric`). Read in the fundamental basis,
the coordinate of $`\iota(s_{\mu})` at $`F_{\alpha}` is the number of standard Young tableaux of
shape $`\mu` with descent composition $`\alpha`.

## Main results

* {forward}`TauCeti.stableSymmetricToQuasisymmetric_stableSchur_shapePartition`: Gessel's expansion
  in the quasisymmetric functions of degree $`|\mu|`.
* {forward}`TauCeti.SymmetricFunction.toQuasisymmetricFunction_of_stableSchur_shapePartition`:
  Gessel's expansion in the ring of quasisymmetric functions.
* {forward (full := TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_of_stableSchur_shapePartition)}`SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_of_stableSchur_shapePartition`:
  the fundamental coordinates of $`\iota(s_{\mu})` count the standard Young tableaux by descent
  composition.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- *Gessel's expansion of a Schur function*: for a Young diagram {lean}`μ`, the Schur function
$`s_{\mu}`, as a quasisymmetric function of degree $`|\mu|`, is the sum, over the standard Young
tableaux $`T` of shape {lean}`μ`, of the fundamental quasisymmetric function $`F_{\alpha}` of the
composition $`\alpha` of $`|\mu|` whose descent positions are the descents of $`T`. -/
theorem stableSymmetricToQuasisymmetric_stableSchur_shapePartition (μ : YoungDiagram) :
    stableSymmetricToQuasisymmetric R μ.card (stableSchur R (shapePartition μ)) =
      ∑ T : StandardYoungTableau μ,
        stableFundamentalQuasisymmetric R (Composition.ofDescentSet μ.card T.descents) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [schurPoly_fin_shapePartition, diagramSchurPoly_eq_sum_fundamentalQuasisymmetric]

namespace SymmetricFunction

/-- *Gessel's expansion in the quasisymmetric functions*: for a Young diagram {lean}`μ`, the image
$`\iota(s_{\mu})` of the Schur function $`s_{\mu}` is the sum, over the standard Young tableaux $`T`
of shape {lean}`μ`, of the fundamental quasisymmetric function $`F_{\alpha}` of the composition
$`\alpha` of $`|\mu|` whose descent positions are the descents of $`T`. -/
theorem toQuasisymmetricFunction_of_stableSchur_shapePartition (μ : YoungDiagram) :
    toQuasisymmetricFunction R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      ∑ T : StandardYoungTableau μ, DirectSum.of _ μ.card
        (stableFundamentalQuasisymmetric R (Composition.ofDescentSet μ.card T.descents)) := by
  rw [toQuasisymmetricFunction_of, stableSymmetricToQuasisymmetric_stableSchur_shapePartition,
    map_sum]

end SymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

open Finset

namespace SymmetricFunction

open Classical in
/-- *The fundamental coordinates of a Schur function*: for a Young diagram {lean}`μ` and a
composition {lean}`α` of $`|\mu|`, the coordinate of $`\iota(s_{\mu})` at $`F_{\alpha}` in the
fundamental basis is the number of standard Young tableaux of shape {lean}`μ` whose descent
composition is {lean}`α`. -/
theorem fundamentalBasis_repr_toQuasisymmetricFunction_of_stableSchur_shapePartition
    (μ : YoungDiagram) (α : Composition μ.card) :
    (QuasisymmetricFunction.fundamentalBasis R).repr
        (toQuasisymmetricFunction R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))))
        ⟨μ.card, α⟩ =
      #{T : StandardYoungTableau μ | Composition.ofDescentSet μ.card T.descents = α} := by
  simp [stableSymmetricToQuasisymmetric_stableSchur_shapePartition,
    ← stableFundamentalQuasisymmetricBasis_apply, Finsupp.single_apply, Finset.sum_boole,
    eq_comm (a := α)]

end SymmetricFunction

end CommRing

end TauCeti
