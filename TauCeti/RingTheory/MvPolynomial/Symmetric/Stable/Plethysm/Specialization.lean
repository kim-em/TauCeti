/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Monomial
import TauCeti.Algebra.MvPolynomial.Map
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Plethysm of symmetric functions in finite alphabets

Let $`A` be a commutative ring with a pre-λ structure. For symmetric functions $`f` and $`g` over
$`A`, the plethysm $`f[g]` is the value at $`f` of the $`A`-algebra homomorphism
$`\Lambda_A \to \Lambda_A` sending $`e_n` to $`\lambda^n(g)`, for the λ-operations
{name}`TauCeti.PreLambdaStructure.symmetricFunction` on $`\Lambda_A`. These are computed in finite
alphabets, so the plethysm is too: the specialization of $`f[g]` to $`d` variables is $`f[P]` for
$`P = g(x_0, \ldots, x_{d-1})`.

Over $`\mathbb{Z}`, with the binomial structure, $`P = \sum c_s x^s` is an integral combination of
monomials in the $`x_i`, in which the monomial $`x^s` has the integer multiplicity $`c_s`, possibly
negative. When every $`c_s` is nonnegative, $`P` reads as an alphabet in which the letter $`x^s`
occurs $`c_s` times.

When the monomial coordinates of $`g` are nonnegative, every such $`P` is a sum of monomials
$`x^{s(1)} + \cdots + x^{s(k)}` with coefficient $`1`, and $`f[P]` is the value
$`f(x^{s(1)}, \ldots, x^{s(k)})`. If the monomial coordinates of $`f` are nonnegative too, so are
the coefficients of this value. Hence plethysm preserves monomial positivity: $`f[g]` has
nonnegative monomial coordinates whenever $`f` and $`g` have.

For $`g = h_m` the monomials of degree $`m` each occur once, so $`h_n[h_m]` is, in $`d` variables,
$`h_n` evaluated at the monomials of degree $`m` in $`x_0, \ldots, x_{d-1}`. Its monomial coordinate
at $`m_{\gamma}` is therefore the number of multisets of $`n` multisets of $`m` letters in which
each letter $`i` occurs $`\gamma_i` times in total.

## Main results

* {forward}`TauCeti.SymmetricFunction.specialization_plethysm`: the specialization of $`f[g]` to
  $`d` variables is the plethysm of $`f` with the specialization of $`g`, for the line-monomial
  structure on $`A[x_0, \ldots, x_{d-1}]`.
* {forward}`TauCeti.SymmetricFunction.toMultiplicative_specialization_plethysm`: the same over
  $`\mathbb{Z}`, written as the plethysm $`f[P]` by monomials with $`P` the specialization of $`g`.
* {forward}`TauCeti.SymmetricFunction.monomialBasis_repr_plethysm_nonneg`: if $`f` and $`g` have
  nonnegative monomial coordinates, then so has $`f[g]`.
* {forward}`TauCeti.SymmetricFunction.specialization_plethysm_stableHsymm_of_stableHsymm`:
  $`h_n[h_m]` in $`d` variables is $`h_n` at the monomials of degree $`m`.
* {forward}`TauCeti.SymmetricFunction.monomialBasis_repr_plethysm_stableHsymm_of_stableHsymm`: the
  monomial coordinates of $`h_n[h_m]` count multisets of $`n` multisets of $`m` letters.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

open MvPolynomial

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

/-- *Plethysm is computed in finite alphabets*: for {lean}`f` and {lean}`g` over a pre-λ ring
{lean}`A`, the specialization of $`f[g]` to {lean}`d` variables is $`f[P]` for $`P` the
specialization of {lean}`g`, with the line-monomial structure on $`A[x_0, \ldots, x_{d-1}]`. -/
@[simp]
theorem specialization_plethysm {A : Type*} [CommRing A] {Λ : PreLambdaStructure A} (d : ℕ)
    (g f : SymmetricFunction A) :
    specialization A d (plethysm A (symmetricFunction Λ) g f) =
      plethysm A (mvPolynomial Λ (Fin d)) (specialization A d g) f := by
  rw [← coe_symmetricFunctionSpecialization Λ]
  exact (symmetricFunctionSpecialization Λ d).map_plethysm (fun r => by simp) g f

/-- *Plethysm in finite alphabets as plethysm by monomials*: the specialization of $`f[g]` to
{lean}`d` variables is $`f[P]`, where $`P = \sum c_s [x^s]` is the specialization $`\sum c_s x^s` of
{lean}`g`, read in the monoid algebra of the monomials in $`x_0, \ldots, x_{d-1}`. -/
theorem toMultiplicative_specialization_plethysm (d : ℕ) (g f : SymmetricFunction ℤ) :
    -- `MvPolynomial (Fin d) ℤ` is defined as `AddMonoidAlgebra ℤ (Fin d →₀ ℕ)`
    AddMonoidAlgebra.toMultiplicative ℤ (Fin d →₀ ℕ)
        (specialization ℤ d (plethysm ℤ (symmetricFunction (binomial ℤ)) g f)) =
      plethysmMonoidAlgebra ℤ
        (AddMonoidAlgebra.toMultiplicative ℤ (Fin d →₀ ℕ) (specialization ℤ d g)) f := by
  rw [specialization_plethysm, toMultiplicative_plethysm_mvPolynomial]

/-- *Plethysm preserves monomial positivity*: if {lean}`f` and {lean}`g` have nonnegative monomial
coordinates, then so has $`f[g]`. -/
theorem monomialBasis_repr_plethysm_nonneg {f g : SymmetricFunction ℤ}
    (hf : ∀ μ, 0 ≤ (monomialBasis ℤ).repr f μ) (hg : ∀ μ, 0 ≤ (monomialBasis ℤ).repr g μ) :
    ∀ μ, 0 ≤ (monomialBasis ℤ).repr (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) μ := by
  rw [forall_monomialBasis_repr_nonneg_iff] at hf hg ⊢
  intro d
  -- in `d` variables, `g` is a sum of monomials `xˢ⁽¹⁾ + ⋯ + xˢ⁽ᵏ⁾` with coefficient `1`
  obtain ⟨k, s, hs⟩ :=
    exists_eq_sum_monomial_one_of_mem_range_map (mem_range_map_natCast_iff.2 (hg d))
  -- and `f` has natural-number coefficients in `k` variables
  obtain ⟨q, hq⟩ := mem_range_map_natCast_iff.2 (hf k)
  -- so `f[g]` is `f(xˢ⁽¹⁾, …, xˢ⁽ᵏ⁾)`, which has natural-number coefficients
  have h : specialization ℤ d (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) =
      MvPolynomial.map (Nat.castRingHom ℤ) (aeval (fun i => monomial (s i) 1) q) := by
    rw [specialization_plethysm, hs,
      plethysm_sum_of_isLine _ fun i => isLine_mvPolynomial_monomial_one isLine_binomial_one (s i),
      eval_apply, ← hq, map_aeval_eq_aeval_map_map]
    simp_rw [map_monomial, map_one]
  rw [h]
  exact mem_range_map_natCast_iff.1 ⟨_, rfl⟩

/-- *$`h_n[h_m]` in finite alphabets*: the specialization of $`h_n[h_m]` to {lean}`d` variables is
$`h_n` evaluated at the monomials of degree {lean}`m` in $`x_0, \ldots, x_{d-1}`, each once, indexed
by the multisets of {lean}`m` letters. -/
theorem specialization_plethysm_stableHsymm_of_stableHsymm (d m n : ℕ) :
    specialization ℤ d (plethysm ℤ (symmetricFunction (binomial ℤ))
        (DirectSum.of _ m (stableHsymm ℤ m)) (DirectSum.of _ n (stableHsymm ℤ n))) =
      aeval (fun s : Sym (Fin d) m => ((s : Multiset (Fin d)).map X).prod)
        (hsymm (Sym (Fin d) m) ℤ n) := by
  -- the alphabet of `hₘ` in `d` variables consists of the monomials of degree `m`, each once
  rw [specialization_plethysm, specialization_of, coe_stableSymmetricProj_stableHsymm,
    hsymm.eq_1 (Fin d), plethysm_sum_of_stableHsymm_of_isLine _ fun s => ?_]
  · simp only [Sym.val_eq_coe]
  · rw [prod_map_X_eq_monomial]
    exact isLine_mvPolynomial_monomial_one isLine_binomial_one _

/-- *The monomial coordinates of $`h_n[h_m]` count multisets of multisets*: for a partition
{lean}`γ` of any size and any {lean}`d` at least its number of parts, the coordinate of $`h_n[h_m]`
at $`m_{\gamma}` is the number of multisets of {lean}`n` multisets of {lean}`m` letters from
{lean}`Fin d` in which each letter $`i` occurs $`\gamma_i` times in total. In particular it is zero
unless {lean}`γ` is a partition of $`m \cdot n`. -/
theorem monomialBasis_repr_plethysm_stableHsymm_of_stableHsymm (m n : ℕ) {k : ℕ}
    (γ : k.Partition) {d : ℕ} (hd : γ.parts.card ≤ d) :
    (monomialBasis ℤ).repr (plethysm ℤ (symmetricFunction (binomial ℤ))
        (DirectSum.of _ m (stableHsymm ℤ m)) (DirectSum.of _ n (stableHsymm ℤ n))) ⟨k, γ⟩ =
      Nat.card {t : Sym (Sym (Fin d) m) n //
        Multiset.toFinsupp ((t : Multiset (Sym (Fin d) m)).bind (↑)) =
          rowLenWeight d (YoungDiagram.ofPartition γ)} := by
  rw [monomialBasis_repr_eq_coeff_specialization _ ⟨k, γ⟩ hd,
    specialization_plethysm_stableHsymm_of_stableHsymm, coeff_aeval_hsymm_prod_map_X]

end SymmetricFunction

end TauCeti
