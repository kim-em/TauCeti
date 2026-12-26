/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental basis of the quasisymmetric functions

The fundamental quasisymmetric polynomials $`F_{\alpha}` are stable under setting the last variable
to zero, so each composition $`\alpha` of $`n` gives a quasisymmetric function of degree $`n`, the
*fundamental quasisymmetric function*
{forward}`TauCeti.stableFundamentalQuasisymmetric` applied to $`R` and $`\alpha`. It is the sum of
the monomial quasisymmetric functions $`M_{\beta}` over the compositions $`\beta` refining
$`\alpha`, that is, whose boundaries (partial sums) contain those of $`\alpha`.

Over a commutative ring the $`F_{\alpha}`, for all compositions $`\alpha` of $`n`, form a basis of
the quasisymmetric functions of degree $`n`, and over all $`n` a basis of $`\operatorname{QSym}_R`.
Subtraction is needed: $`M_2 = F_2 - F_{1,1}`, so over $`\mathbb{N}` the $`F_{\alpha}` do not span.
The coordinate of $`f` at $`F_{\beta}` is the alternating sum
$`\sum_{\alpha} (-1)^{\mathcal{l}(\beta) - \mathcal{l}(\alpha)} c_{\alpha}` of its monomial
coordinates $`c_{\alpha}` over the $`\alpha` that $`\beta` refines
({forward}`TauCeti.stableFundamentalQuasisymmetricBasis_repr_apply`).

## Main definitions

* {forward}`TauCeti.stableFundamentalQuasisymmetric` applied to $`R` and $`\alpha`: the
  fundamental quasisymmetric function $`F_{\alpha}`.
* {forward}`TauCeti.stableFundamentalQuasisymmetricBasis` applied to $`R` and $`n`: over a
  commutative ring, the fundamental basis of the quasisymmetric functions of degree $`n`, indexed by
  {forward_lean}`Composition n`.
* {forward}`TauCeti.QuasisymmetricFunction.fundamentalBasis` applied to $`R`: over a commutative
  ring, the fundamental basis of $`\operatorname{QSym}_R`, indexed by {lean}`Σ n, Composition n`.

## Main results

* {forward}`TauCeti.stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric`:
  $`F_{\alpha} = \sum M_{\beta}` over the $`\beta` refining $`\alpha`.
* {forward}`TauCeti.stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric`:
  $`M_{\alpha} = \sum (-1)^{\ell(\beta) - \ell(\alpha)} F_{\beta}` over the $`\beta` refining
  $`\alpha`.
* {forward}`TauCeti.stableSymmetricToQuasisymmetric_stableHsymm`,
  {forward}`TauCeti.stableSymmetricToQuasisymmetric_stableEsymm`: as quasisymmetric functions,
  $`h_n` is $`F_n` and $`e_n` is $`F_{1, \ldots, 1}`.
* {forward}`TauCeti.stableFundamentalQuasisymmetricBasis_repr_apply`: the fundamental coordinates in
  terms of the monomial ones.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Definition 5.2.4 and
  Proposition 5.2.8.
-/

public section

namespace TauCeti

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R) in
/-- *The fundamental quasisymmetric function* $`F_{\alpha}` of a composition {lean}`α` of {lean}`n`:
the compatible family of the fundamental quasisymmetric polynomials of {lean}`α` in all finite
alphabets. -/
noncomputable def stableFundamentalQuasisymmetric (α : Composition n) :
    stableQuasisymmetricSubmodule R n :=
  ⟨fun d => fundamentalQuasisymmetric (Fin d) R α, mem_stableQuasisymmetricSubmodule.mpr fun d =>
    ⟨isQuasisymmetric_fundamentalQuasisymmetric α, isHomogeneous_fundamentalQuasisymmetric α,
      aeval_snoc_zero_fundamentalQuasisymmetric d α⟩⟩

/-- The projection of a fundamental quasisymmetric function to {lean}`d` variables is the
fundamental quasisymmetric polynomial in {lean}`d` variables. -/
@[simp]
theorem stableQuasisymmetricProj_stableFundamentalQuasisymmetric (d : ℕ) (α : Composition n) :
    stableQuasisymmetricProj R n d (stableFundamentalQuasisymmetric R α) =
      fundamentalQuasisymmetric (Fin d) R α := by
  rw [stableFundamentalQuasisymmetric, stableQuasisymmetricProj_mk]

/-- *$`F_{\alpha}` is the sum of the $`M_{\beta}`* over the compositions $`\beta` refining
{lean}`α`, that is, whose boundaries contain those of {lean}`α`. -/
theorem stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric (α : Composition n) :
    stableFundamentalQuasisymmetric R α =
      ∑ β with α.boundaries ⊆ β.boundaries, stableMonomialQuasisymmetric R β :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric]

/-- *The monomial coordinates of a fundamental quasisymmetric function*: the coordinate of
$`F_{\alpha}` at $`M_{\beta}` is $`1` if {lean}`β` refines {lean}`α` and $`0` otherwise. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stableFundamentalQuasisymmetric
    (α β : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stableFundamentalQuasisymmetric R α) β =
      if α.boundaries ⊆ β.boundaries then 1 else 0 := by
  simp [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, Finsupp.single_apply]

/-- *The complete homogeneous symmetric function $`h_n` is $`F_n`*, for {lean}`n` positive. -/
@[simp]
theorem stableSymmetricToQuasisymmetric_stableHsymm (h : 0 < n) :
    stableSymmetricToQuasisymmetric R n (stableHsymm R n) =
      stableFundamentalQuasisymmetric R (Composition.single n h) :=
  stableQuasisymmetricSubmodule_ext fun d => by simp

variable (R n) in
/-- *The elementary symmetric function $`e_n` is $`F_{1, \ldots, 1}`.* -/
@[simp]
theorem stableSymmetricToQuasisymmetric_stableEsymm :
    stableSymmetricToQuasisymmetric R n (stableEsymm R n) =
      stableFundamentalQuasisymmetric R (Composition.ones n) :=
  stableQuasisymmetricSubmodule_ext fun d => by simp

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *The monomial quasisymmetric functions in terms of the fundamental ones*:
$`M_{\alpha} = \sum_{\beta} (-1)^{\mathcal{l}(\beta) - \mathcal{l}(\alpha)} F_{\beta}`, the sum over
the compositions $`\beta` refining {lean}`α`. -/
theorem stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric (α : Composition n) :
    stableMonomialQuasisymmetric R α =
      ∑ β with α.boundaries ⊆ β.boundaries,
        (-1 : ℤ) ^ (β.length - α.length) • stableFundamentalQuasisymmetric R β :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric]

/-- The fundamental quasisymmetric functions of degree {lean}`n` span, since the $`M_{\alpha}` do.
-/
private theorem top_le_span_range_stableFundamentalQuasisymmetric :
    ⊤ ≤ Submodule.span R (Set.range (stableFundamentalQuasisymmetric R (n := n))) := by
  rw [← (stableMonomialQuasisymmetricBasis R n).span_eq, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  rw [stableMonomialQuasisymmetricBasis_apply,
    stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric]
  exact sum_mem fun β _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self β)) _

/-- The fundamental quasisymmetric functions of degree {lean}`n` are linearly independent: they
span, and there are as many of them as of the $`M_{\alpha}`. -/
private theorem linearIndependent_stableFundamentalQuasisymmetric :
    LinearIndependent R (stableFundamentalQuasisymmetric R (n := n)) := by
  nontriviality R
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    top_le_span_range_stableFundamentalQuasisymmetric
    (Module.finrank_eq_card_basis (stableMonomialQuasisymmetricBasis R n)).symm

variable (R n) in
/-- *The fundamental basis of the quasisymmetric functions of degree {lean}`n`*: the fundamental
quasisymmetric functions $`F_{\alpha}`, for all compositions $`\alpha` of {lean}`n`, are an
{lean}`R`-basis. The basis vectors are read off by
{forward}`TauCeti.stableFundamentalQuasisymmetricBasis_apply`, and the coordinates by
{forward}`TauCeti.stableFundamentalQuasisymmetricBasis_repr_apply`. -/
noncomputable def stableFundamentalQuasisymmetricBasis :
    Module.Basis (Composition n) R (stableQuasisymmetricSubmodule R n) :=
  .mk linearIndependent_stableFundamentalQuasisymmetric
    top_le_span_range_stableFundamentalQuasisymmetric

/-- *The vectors of the fundamental basis are the fundamental quasisymmetric functions.* -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_apply (α : Composition n) :
    stableFundamentalQuasisymmetricBasis R n α = stableFundamentalQuasisymmetric R α :=
  Module.Basis.mk_apply _ _ α

/-- *The fundamental coordinates of a fundamental quasisymmetric function*: $`F_{\alpha}` is the
basis vector of index {lean}`α`. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableFundamentalQuasisymmetric
    (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableFundamentalQuasisymmetric R α) =
      Finsupp.single α 1 := by
  rw [← stableFundamentalQuasisymmetricBasis_apply, Module.Basis.repr_self]

/-- *The fundamental coordinates of a monomial quasisymmetric function*: the coordinate of
$`M_{\alpha}` at $`F_{\beta}` is $`(-1)^{\mathcal{l}(\beta) - \mathcal{l}(\alpha)}` if {lean}`β`
refines {lean}`α` and $`0` otherwise. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableMonomialQuasisymmetric
    (α β : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableMonomialQuasisymmetric R α) β =
      if α.boundaries ⊆ β.boundaries then (-1) ^ (β.length - α.length) else 0 := by
  simp [stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric, Finsupp.single_apply]

/-- *The fundamental coordinates in terms of the monomial ones*: the coordinate of {lean}`f` at
$`F_{\beta}` is $`\sum_{\alpha} (-1)^{\mathcal{l}(\beta) - \mathcal{l}(\alpha)} c_{\alpha}`, the sum
over the compositions $`\alpha` that {lean}`β` refines, with $`c_{\alpha}` the coordinate of
{lean}`f` at $`M_{\alpha}`. -/
theorem stableFundamentalQuasisymmetricBasis_repr_apply (f : stableQuasisymmetricSubmodule R n)
    (β : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr f β =
      ∑ α with α.boundaries ⊆ β.boundaries,
        (-1) ^ (β.length - α.length) * (stableMonomialQuasisymmetricBasis R n).repr f α := by
  conv_lhs => rw [← (stableMonomialQuasisymmetricBasis R n).sum_repr f]
  simp [Finset.sum_filter, mul_comm]

namespace QuasisymmetricFunction

variable (R) in
/-- *The fundamental basis of the ring of quasisymmetric functions*: the fundamental quasisymmetric
functions $`F_{\alpha}`, over all compositions $`\alpha` of all degrees $`n`, indexed by
{lean}`Σ n, Composition n`. It collects the fundamental bases
{forward}`TauCeti.stableFundamentalQuasisymmetricBasis` applied to $`R` and $`n` of the homogeneous
components; its vectors are read off by
{forward}`TauCeti.QuasisymmetricFunction.fundamentalBasis_apply`. -/
noncomputable def fundamentalBasis :
    Module.Basis (Σ n : ℕ, Composition n) R (QuasisymmetricFunction R) :=
  DFinsupp.basis fun n => stableFundamentalQuasisymmetricBasis R n

/-- *The vectors of the fundamental basis of $`\operatorname{QSym}_R` are the fundamental
quasisymmetric functions.* -/
@[simp]
theorem fundamentalBasis_apply (α : Σ n : ℕ, Composition n) :
    fundamentalBasis R α = DirectSum.of _ α.1 (stableFundamentalQuasisymmetric R α.2) := by
  rw [fundamentalBasis, DFinsupp.basis_apply, stableFundamentalQuasisymmetricBasis_apply,
    DirectSum.single_eq_lof R, DirectSum.lof_eq_of]

/-- *The fundamental coordinates of a quasisymmetric function are the fundamental coordinates of
its homogeneous components.* -/
@[simp]
theorem fundamentalBasis_repr_apply (x : QuasisymmetricFunction R) (α : Σ n : ℕ, Composition n) :
    (fundamentalBasis R).repr x α =
      (stableFundamentalQuasisymmetricBasis R α.1).repr (x α.1) α.2 :=
  DFinsupp.basis_repr _ x α

end QuasisymmetricFunction

end CommRing

end TauCeti
