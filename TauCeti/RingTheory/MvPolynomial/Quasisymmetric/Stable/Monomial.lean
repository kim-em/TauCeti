/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and symmetric functions in the monomial quasisymmetric functions

This file expands, in the monomial quasisymmetric functions $`M_{\alpha}` of the ring
$`\operatorname{QSym}_R` of quasisymmetric functions over a commutative semiring $`R`, two kinds of
elements: products of two of them, and symmetric functions.

*The product rule.* $`M_{\alpha} M_{\beta} = \sum_{\gamma} c_{\alpha\beta}^{\gamma} M_{\gamma}`,
where $`c_{\alpha\beta}^{\gamma}` is the number of quasi-shuffles of $`\alpha` and $`\beta` with
weight $`\gamma` ({name}`Composition.quasiShuffles`): the pairs of strictly increasing maps
$`f : \operatorname{Fin}(\operatorname{length}(\alpha)) \to \operatorname{Fin}(\operatorname{length}(\gamma))`
and
$`g : \operatorname{Fin}(\operatorname{length}(\beta)) \to \operatorname{Fin}(\operatorname{length}(\gamma))`
such that each part of $`\gamma` is the sum of the parts of $`\alpha` and of $`\beta` sent to it.
For example, $`M_1 M_1 = M_2 + 2 M_{1,1}`. So the quasi-shuffle counts are the structure constants
of $`\operatorname{QSym}_R` in the monomial basis.

*Symmetric functions.* The inclusion $`\iota : \Lambda_R \to \operatorname{QSym}_R` sends the
monomial symmetric function $`m_{\mu}` of a partition $`\mu` of $`n` to the sum of the $`M_{\alpha}`
over the compositions $`\alpha` of $`n` whose parts, rearranged, are those of $`\mu`; for example
$`\iota(m_{2,1}) = M_{2,1} + M_{1,2}`. Summing over $`\mu`, $`\iota(h_n)` is the sum of all the
$`M_{\alpha}` with $`\alpha` a composition of $`n`. Over a commutative ring, the coordinate of
$`\iota(f)` at $`M_{\alpha}` is therefore the coordinate of $`f` at $`m_{\mu}`, for $`\mu` the
partition formed by the parts of $`\alpha`.

These are the stable forms of the identities in a finite alphabet,
{name}`TauCeti.monomialQuasisymmetric_mul`, {name}`TauCeti.msymm_eq_sum_monomialQuasisymmetric` and
{name}`TauCeti.hsymm_eq_sum_monomialQuasisymmetric`.

## Main results

In the namespace {name}`TauCeti.QuasisymmetricFunction`:

* {forward (full := TauCeti.QuasisymmetricFunction.of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric)}`of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric`:
  the product rule $`M_{\alpha} M_{\beta} = \sum_{\gamma} c_{\alpha\beta}^{\gamma} M_{\gamma}` in
  $`\operatorname{QSym}_R`.
* {forward (full := TauCeti.QuasisymmetricFunction.monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric)}`monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric`:
  the coordinate of $`M_{\alpha} M_{\beta}` at $`M_{\gamma}` is the number of quasi-shuffles of
  $`\alpha` and $`\beta` with weight $`\gamma`. The coordinates at compositions of any other
  degree vanish, by the companion
  {forward (full := TauCeti.QuasisymmetricFunction.monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric_of_ne)}`monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric_of_ne`

In the namespace TauCeti:

* {forward (full := TauCeti.stableSymmetricToQuasisymmetric_stableMsymm)}`stableSymmetricToQuasisymmetric_stableMsymm`:
  $`\iota(m_{\mu}) = \sum_{\alpha} M_{\alpha}` over the compositions $`\alpha` whose parts,
  rearranged, form $`\mu`.
* {forward (full := TauCeti.stableSymmetricToQuasisymmetric_stableHsymm_eq_sum_stableMonomialQuasisymmetric)}`stableSymmetricToQuasisymmetric_stableHsymm_eq_sum_stableMonomialQuasisymmetric`:
  $`\iota(h_n) = \sum_{\alpha} M_{\alpha}` over all compositions $`\alpha` of $`n`.
* {forward (full := TauCeti.stableMonomialQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric)}`stableMonomialQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric`:
  the monomial coordinates of $`\iota(f)` are the monomial coordinates of $`f`.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.1, for the product rule and the
  inclusion of $`\Lambda` in $`\operatorname{QSym}`.
* M. E. Hoffman, _Quasi-shuffle products_, J. Algebraic Combin. 11 (2000), 49–68.
-/

public section

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R] {m n : ℕ}

namespace QuasisymmetricFunction

/-- *The product rule for the monomial quasisymmetric functions*: in $`\operatorname{QSym}_R`,
$`M_{\alpha} M_{\beta}` is the sum of the $`M_{\gamma}` over the compositions $`\gamma` of $`n + m`,
each counted as many times as there are quasi-shuffles of {lean}`α` and {lean}`β` with weight
$`\gamma` ({name}`Composition.quasiShuffles`). For example, $`M_1 M_1 = M_2 + 2 M_{1,1}`. -/
theorem of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric (α : Composition n)
    (β : Composition m) :
    (DirectSum.of _ n (stableMonomialQuasisymmetric R α) *
        DirectSum.of _ m (stableMonomialQuasisymmetric R β) : QuasisymmetricFunction R) =
      ∑ γ : Composition (n + m),
        (α.quasiShuffles β γ).card • DirectSum.of _ (n + m) (stableMonomialQuasisymmetric R γ) :=
  ext_specialization fun d => by simp [monomialQuasisymmetric_mul]

/-- *The structure constants of $`\operatorname{QSym}_R` in the monomial basis*: the coordinate of
$`M_{\alpha} M_{\beta}` at $`M_{\gamma}` is the number of quasi-shuffles of {lean}`α` and {lean}`β`
with weight {lean}`γ`. -/
theorem monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric
    (α : Composition n) (β : Composition m) (γ : Composition (n + m)) :
    (monomialBasis R).repr (DirectSum.of _ n (stableMonomialQuasisymmetric R α) *
        DirectSum.of _ m (stableMonomialQuasisymmetric R β)) ⟨n + m, γ⟩ =
      (α.quasiShuffles β γ).card := by
  rw [of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric, map_sum]
  simp only [map_nsmul, monomialBasis_repr_of_stableMonomialQuasisymmetric]
  simp [Finsupp.single_apply]

/-- *The monomial coordinates of $`M_{\alpha} M_{\beta}` outside degree $`n + m` vanish*: the
coordinate of $`M_{\alpha} M_{\beta}` at $`M_{\gamma}`, for a composition {lean}`γ` of
$`k \ne n + m`, is zero. -/
theorem monomialBasis_repr_of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric_of_ne
    (α : Composition n) (β : Composition m) {k : ℕ} (γ : Composition k) (hk : k ≠ n + m) :
    (monomialBasis R).repr (DirectSum.of _ n (stableMonomialQuasisymmetric R α) *
        DirectSum.of _ m (stableMonomialQuasisymmetric R β)) ⟨k, γ⟩ = 0 := by
  rw [of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric, map_sum]
  simp only [map_nsmul, monomialBasis_repr_of_stableMonomialQuasisymmetric]
  simp [hk.symm]

end QuasisymmetricFunction

/-- *The monomial symmetric function in the monomial quasisymmetric functions*:
$`\iota(m_{\mu}) = \sum_{\alpha} M_{\alpha}`, the sum over the compositions $`\alpha` of {lean}`n`
whose parts, rearranged, form the partition {lean}`μ`. For example
$`\iota(m_{2,1}) = M_{2,1} + M_{1,2}`. -/
@[simp]
theorem stableSymmetricToQuasisymmetric_stableMsymm (μ : n.Partition) :
    stableSymmetricToQuasisymmetric R n (stableMsymm R μ) =
      ∑ α : Composition n with Nat.Partition.ofComposition n α = μ,
        stableMonomialQuasisymmetric R α :=
  stableQuasisymmetricSubmodule_ext fun d => by simp [msymm_eq_sum_monomialQuasisymmetric]

/-- *The complete homogeneous symmetric function in the monomial quasisymmetric functions*:
$`\iota(h_n) = \sum_{\alpha} M_{\alpha}`, the sum over all compositions $`\alpha` of {lean}`n`. For
example $`\iota(h_2) = M_2 + M_{1,1}`. -/
theorem stableSymmetricToQuasisymmetric_stableHsymm_eq_sum_stableMonomialQuasisymmetric
    (n : ℕ) :
    stableSymmetricToQuasisymmetric R n (stableHsymm R n) =
      ∑ α : Composition n, stableMonomialQuasisymmetric R α :=
  stableQuasisymmetricSubmodule_ext fun d => by simp [hsymm_eq_sum_monomialQuasisymmetric]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *The monomial coordinates of a symmetric function, as a quasisymmetric function*: the coordinate
of $`\iota(f)` at $`M_{\alpha}` is the coordinate of {lean}`f` at $`m_{\mu}`, for $`\mu` the
partition formed by the parts of {lean}`α`. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stableSymmetricToQuasisymmetric
    (f : stableSymmetricSubmodule R n) (α : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stableSymmetricToQuasisymmetric R n f) α =
      (stableMsymmBasis R n).repr f (Nat.Partition.ofComposition n α) := by
  conv_lhs => rw [← (stableMsymmBasis R n).sum_repr f]
  simp [Finsupp.single_apply]

end CommRing

end TauCeti
