/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.NormInnerSq
import scripts.DocRoles

set_option doc.verso true

/-!
# The absolute bound for equiangular lines

An equiangular family of $`n` unit vectors with angle $`\alpha < 1` in a real inner product space of
dimension $`d` has $`2 n \le d (d + 1)`; in a complex inner product space of dimension $`d` it has
$`n \le d^2`.

The classical proof shows that the rank-one operators $`x i \otimes x i` are linearly independent in
the real vector space of self-adjoint operators, whose real dimension is $`d(d + 1) / 2` in the real
case and $`d^2` in the complex case. We argue with matrices instead. The rows of the real matrix
$`\left(\lVert\langle x_i, x_j\rangle\rVert^2\right)` are linearly independent
({name}`TauCeti.IsEquiangular.linearIndependent_norm_inner_sq`), and the dimension bounds
{name}`TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq` and
{name}`TauCeti.card_le_sq_of_linearIndependent_norm_inner_sq` then bound the number of rows through
the rank of $`G \odot G` over $`\mathbb{R}` and of $`G \odot \operatorname{conj}(G)` over
$`\mathbb{C}`, where $`G` is the Gram matrix.

## Main results

* {forward}`TauCeti.two_mul_card_le_of_isEquiangular`: the absolute bound.
* {forward}`TauCeti.card_le_sq_of_isEquiangular`: the absolute bound over $`\mathbb{C}`.

## References

* A. E. Brouwer, W. H. Haemers, _Spectra of graphs_, Springer, 2012, Theorem 10.6.1 and
  Proposition 10.6.2.
* P. W. H. Lemmens, J. J. Seidel, _Equiangular lines_, J. Algebra 24 (1973), 494–512.
-/

public section

open Module

namespace TauCeti

variable {E ι : Type*} [Fintype ι]

/-- The absolute bound: an equiangular family of unit vectors with angle $`\alpha < 1` in a real
inner product space of dimension $`d` has at most $`d(d + 1) / 2` members. -/
theorem two_mul_card_le_of_isEquiangular [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℝ x α) (hα : α < 1) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) :=
  two_mul_card_le_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

/-- The absolute bound over $`\mathbb{C}`: an equiangular family of unit vectors with angle
$`\alpha < 1` in a complex inner product space of dimension $`d` has at most $`d^2` members. -/
theorem card_le_sq_of_isEquiangular [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℂ x α) (hα : α < 1) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 :=
  card_le_sq_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

end TauCeti
