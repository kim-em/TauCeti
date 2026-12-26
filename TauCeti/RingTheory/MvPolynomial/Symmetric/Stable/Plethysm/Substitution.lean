/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.ToMultiplicative
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Substitution of alphabets of monomials

For a commutative monoid $`N` and $`P = \sum c_u [u]` in $`\mathbb{Z}[N]`, the plethysm $`f[P]` of a
symmetric function $`f` over a commutative ring $`A` lies in $`A[N]`
({name}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra`). This file computes it for the alphabets
of the standard substitutions that consist of monomials.

* *Variables.* The polynomial ring $`A[\sigma]` is the monoid algebra of the monomials, through
  {name}`AddMonoidAlgebra.toMultiplicativeAlgEquiv`, and $`x_i` is the letter $`[x_i]`
  ({name}`MvPolynomial.toMultiplicativeAlgEquiv_X`, and
  {name}`Polynomial.toMultiplicativeAlgEquiv_X` for one variable). For
  $`g : \operatorname{Fin}(d) \to \sigma`, the value of $`f` at the variables
  $`x_{g 0}, \ldots, x_{g (d-1)}` is $`f[x_{g 0} + \cdots + x_{g (d-1)}]`; in particular the
  specialization of $`f` to $`d` variables is $`f[x_0 + \cdots + x_{d-1}]`.
* *Sum of alphabets.* The comultiplication is the plethysm by a sum of alphabets,
  $`\Delta f = f[X + Y]`: specializing the two tensor factors of $`\Delta f` to the alphabets
  {forward_lean}`Fin d` and {forward_lean}`Fin e` gives $`f[P]` for $`P = \sum_i x_i + \sum_j y_j`
  in the polynomials on {forward_lean}`Fin d ⊕ Fin e`.
* *Finite geometric alphabets.* For $`q \in N` and $`k \ge 0`, $`f[1 + [q] + \cdots + [q]^{k-1}]` is
  the principal specialization $`f(1, [q], \ldots, [q]^{k-1})`, and $`f[k]` is the value of $`f` at
  $`k` variables equal to $`1`.
* *The alphabet $`1/(1 - q)`.* In $`A[q]`, the monoid algebra of the powers of one letter $`q`, the
  coefficient of $`q^j` in $`f[1 + q + \cdots + q^{k-1}]` does not depend on $`k > j`, and it is the
  coefficient of $`q^j` in the stable principal specialization $`ps_q(f) = f(1, q, q^2, \ldots)`.
  This limit is what $`f[1/(1 - q)]` denotes.

## Main results

* {forward}`TauCeti.SymmetricFunction.toMultiplicativeAlgEquiv_rename_specialization`: the value of
  $`f` at the variables $`x_{g i}` is $`f[\sum_i x_{g i}]`.
* {forward}`TauCeti.SymmetricFunction.toMultiplicativeAlgEquiv_specialization`: the specialization
  of $`f` to $`d` variables is $`f[x_0 + \cdots + x_{d-1}]`.
* {forward}`TauCeti.SymmetricFunction.toMultiplicativeAlgEquiv_splitSpecialization_comul`:
  $`\Delta f = f[X + Y]` in two finite alphabets.
* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra_geom_sum`:
  $`f[1 + [q] + \cdots + [q]^{k-1}]` is the principal specialization.
* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra_natCast`: $`f[k]` is the value of $`f`
  at $`k` variables equal to $`1`.
* {forward}`TauCeti.SymmetricFunction.coeff_plethysmMonoidAlgebra_geom_sum`: the coefficients of
  $`f[1 + q + \cdots + q^{k-1}]` are those of $`ps_q(f)` in degrees below $`k`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public section

open Finset MonoidAlgebra MvPolynomial

namespace TauCeti

namespace SymmetricFunction

variable {A : Type*} [CommRing A]

/-- *Evaluation at variables is plethysm*: for {lean}`g : Fin d → σ`, the value of {lean}`f` at the
variables $`x_{g 0}, \ldots, x_{g (d-1)}` of $`A[\sigma]`, read in the monoid algebra of the
monomials, is $`f[x_{g 0} + \cdots + x_{g (d-1)}]`. -/
theorem toMultiplicativeAlgEquiv_rename_specialization {σ : Type*} {d : ℕ} (g : Fin d → σ)
    (f : SymmetricFunction A) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv A A (σ →₀ ℕ) (rename g (specialization A d f)) =
      plethysmMonoidAlgebra A
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℤ ℤ (σ →₀ ℕ) (∑ i, X (g i))) f := by
  rw [← aeval_X_left_apply (rename g _), aeval_rename, ← AlgEquiv.coe_toAlgHom, comp_aeval_apply,
    map_sum]
  simp only [Function.comp_apply, AlgEquiv.coe_toAlgHom, toMultiplicativeAlgEquiv_X, ← of_apply]
  rw [plethysmMonoidAlgebra_sum_of, eval_apply]

/-- *The specialization to {lean}`d` variables is plethysm*: the specialization of {lean}`f` to
{lean}`d` variables, read in the monoid algebra of the monomials, is $`f[x_0 + \cdots + x_{d-1}]`.
-/
theorem toMultiplicativeAlgEquiv_specialization (d : ℕ) (f : SymmetricFunction A) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv A A (Fin d →₀ ℕ) (specialization A d f) =
      plethysmMonoidAlgebra A
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℤ ℤ (Fin d →₀ ℕ) (∑ i, X i)) f := by
  simpa only [map_sum, rename_id, AlgHom.coe_id, id_eq] using
    toMultiplicativeAlgEquiv_rename_specialization id f

/-- *The comultiplication is plethysm by a sum of alphabets*, $`\Delta f = f[X + Y]`: specializing
the two tensor factors of $`\Delta f` to the alphabets {lean}`Fin d` and {lean}`Fin e` gives, in the
monoid algebra of the monomials on {lean}`Fin d ⊕ Fin e`, the plethysm $`f[P]` for
$`P = \sum_i x_i + \sum_j y_j`. -/
theorem toMultiplicativeAlgEquiv_splitSpecialization_comul (d e : ℕ) (f : SymmetricFunction A) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv A A (Fin d ⊕ Fin e →₀ ℕ)
        (splitSpecialization A d e (Coalgebra.comul f)) =
      plethysmMonoidAlgebra A (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℤ ℤ (Fin d ⊕ Fin e →₀ ℕ)
        (∑ i, X (Sum.inl i) + ∑ j, X (Sum.inr j))) f := by
  rw [splitSpecialization_comul, toMultiplicativeAlgEquiv_rename_specialization,
    finSumFinEquiv.symm.sum_comp X, Fintype.sum_sum_type]

variable {N : Type*} [CommMonoid N]

/-- *Finite geometric alphabets*: for $`q \in N`, $`f[1 + [q] + \cdots + [q]^{k-1}]` is the
principal specialization $`f(1, [q], \ldots, [q]^{k-1})`. -/
theorem plethysmMonoidAlgebra_geom_sum (q : N) (k : ℕ) :
    plethysmMonoidAlgebra A (∑ i ∈ range k, of ℤ N q ^ i) =
      eval A fun i : Fin k => of A N q ^ (i : ℕ) := by
  simp_rw [← map_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun i => of ℤ N (q ^ i)), plethysmMonoidAlgebra_sum_of]

/-- *Integers count letters*: for a natural number {lean}`k`, $`f[k]` is the value of $`f` at
{lean}`k` variables equal to $`1`. -/
theorem plethysmMonoidAlgebra_natCast (k : ℕ) :
    plethysmMonoidAlgebra A (k : MonoidAlgebra ℤ N) = eval A fun _ : Fin k => 1 := by
  simpa only [map_one, one_pow, sum_const, card_range, nsmul_one] using
    plethysmMonoidAlgebra_geom_sum (A := A) (1 : N) k

/-- *The alphabet $`1/(1 - q)`*: in $`A[q]`, the monoid algebra of the powers of the letter $`q`,
the coefficient of $`q^j` in $`f[1 + q + \cdots + q^{k-1}]` is, for every $`k > j`, the coefficient
of $`q^j` in the stable principal specialization $`ps_q(f)`. -/
theorem coeff_plethysmMonoidAlgebra_geom_sum (f : SymmetricFunction A) {j k : ℕ} (h : j < k) :
    (plethysmMonoidAlgebra A (∑ i ∈ range k, of ℤ (Multiplicative ℕ) (.ofAdd 1) ^ i) f).coeff
        (.ofAdd j) =
      PowerSeries.coeff j (stablePrincipalSpecialization A f) := by
  rw [coeff_stablePrincipalSpecialization f h, plethysmMonoidAlgebra_geom_sum, eval_apply]
  simp_rw [of_apply, ← Polynomial.toMultiplicativeAlgEquiv_X (R := A), ← map_pow]
  rw [← AlgEquiv.coe_toAlgHom, ← comp_aeval_apply]
  simp only [AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.coeff_toMultiplicativeAlgEquiv_apply,
    Finsupp.mapDomain_equiv_apply, Multiplicative.ofAdd_symm_eq, toAdd_ofAdd]

end SymmetricFunction

end TauCeti
