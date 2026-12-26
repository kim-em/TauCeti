/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Plethysm with integral combinations of monomials

Let $`N` be a commutative monoid and $`P = \sum c_u [u]` an element of the integral monoid algebra
$`\mathbb{Z}[N]`, read as an alphabet in which the letter $`u` occurs $`c_u` times, where the
multiplicities $`c_u` are integers and may be negative. For the line-monomial pre-λ structure on
$`\mathbb{Z}[N]`, in which every monomial $`[u]` is a line element, the plethysm $`f[P]` of a
symmetric function $`f` over $`\mathbb{Z}` is the evaluation
$`ev_P : \Lambda_{\mathbb{Z}} \to \mathbb{Z}[N]` with $`ev_P(e_n) = \lambda^n(P)`. For a symmetric
function $`f` over any commutative ring $`A`, the plethysm $`f[P] \in A[N]` is the image of $`f`
under the $`A`-linear extension of $`ev_P`: the coefficients of $`f` pass through the bracket, and
no λ-structure on $`A` is used.

The plethysm is described by substitution of monomials: $`f \mapsto f[P]` is the specialization of
$`\Lambda_A` with

$`\sum_n h_n[P] t^n = \prod_u (1 - [u] t)^{-c_u}`, $`\sum_n e_n[P] t^n = \prod_u (1 + [u] t)^{c_u}`,

the products over the support of $`P`, and $`p_n[P] = \sum_u c_u [u]^n` for $`n \ge 1`. When every
multiplicity is nonnegative, $`P = [l_0] + \cdots + [l_{d-1}]` for a family $`l` in which each
letter $`u` occurs $`c_u` times, and $`f[P]` is the value of $`f` at $`([l_0], \ldots, [l_{d-1}])`.

The polynomial ring $`\mathbb{Z}[\sigma]` is the integral monoid algebra of the monomials, with the
line-monomial structure $`\operatorname{mvPolynomial}(\operatorname{binomial}(\mathbb{Z}), \sigma)`;
so for an integral polynomial $`p = \sum c_s x^s`, the plethysm $`f[p]` is the plethysm by monomials
$`f[\sum c_s [x^s]]`.

Integers count letters while elements of $`N` are letters: with $`q \in N`, $`h_2[2] = 3` but
$`h_2[[q]] = [q]^2`. A negative multiplicity is not a letter with a negative value: $`h_2[-1] = 0`,
from the series $`1 - t`, while the value of $`h_2` at one variable equal to $`-1` is $`1`.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra` $`A` $`P`: the plethysm
  $`f \mapsto f[P]`, as a specialization an $`A`-algebra homomorphism from $`\Lambda_A` to $`A[N]`.

## Main results

* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra_int`: over $`\mathbb{Z}`,
  $`f \mapsto f[P]` is the evaluation $`ev_P` for the line-monomial structure.
* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra_map_algebraMap`: for $`f` with integer
  coefficients, $`f[P]` is $`ev_P(f)` with its coefficients mapped to $`A`.
* {forward}`TauCeti.SymmetricFunction.hsymmSeriesHom_plethysmMonoidAlgebra`,
  {forward}`TauCeti.SymmetricFunction.mk_plethysmMonoidAlgebra_of_stableEsymm`: the generating
  series $`\sum_n h_n[P] t^n = \prod_u (1 - [u] t)^{-c_u}` and
  $`\sum_n e_n[P] t^n = \prod_u (1 + [u] t)^{c_u}`.
* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra_of_stablePsum`:
  $`p_n[P] = \sum_u c_u [u]^n`.
* {forward}`TauCeti.SymmetricFunction.plethysmMonoidAlgebra_sum_of`:
  $`f[[l_0] + \cdots + [l_{d-1}]]` is the value of $`f` at $`([l_0], \ldots, [l_{d-1}])`.
* {forward}`TauCeti.SymmetricFunction.toMultiplicative_plethysm_mvPolynomial`: plethysm with an
  integral polynomial is plethysm by its monomials.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

open Finset MonoidAlgebra PowerSeries WithConv

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

variable {N : Type*} [CommMonoid N] {A : Type*} [CommRing A]

variable (A) in
/-- *The plethysm with an integral combination of monomials* $`P = \sum c_u [u] \in \mathbb{Z}[N]`:
the specialization $`f \mapsto f[P]` of $`\Lambda_A` into $`A[N]` sending $`e_n` to $`\lambda^n(P)`,
computed with the line-monomial structure on $`\mathbb{Z}[N]` and with its coefficients mapped to
{lean}`A`.
-/
noncomputable def plethysmMonoidAlgebra (P : MonoidAlgebra ℤ N) :
    SymmetricFunction A →ₐ[A] MonoidAlgebra A N :=
  liftEsymm A fun r =>
    mapRingHom N (algebraMap ℤ A) ((lineMonomial (binomial ℤ) N).lambda (r + 1) P)

/-- *The plethysm of $`e_n` is the λ-operation*: $`e_n[P] = \lambda^n(P)`, with its coefficients
mapped to {lean}`A`. -/
@[simp]
theorem plethysmMonoidAlgebra_of_stableEsymm (P : MonoidAlgebra ℤ N) (n : ℕ) :
    plethysmMonoidAlgebra A P (DirectSum.of _ n (stableEsymm A n)) =
      mapRingHom N (algebraMap ℤ A) ((lineMonomial (binomial ℤ) N).lambda n P) := by
  cases n with
  | zero => rw [of_stableEsymm_zero, map_one, lambda_zero, map_one]
  | succ n => exact liftEsymm_apply_of_stableEsymm _ n

/-- *The coefficients of the outer function pass through the bracket*: for a symmetric function $`f`
with integer coefficients, $`f[P] \in A[N]` is the evaluation $`ev_P(f) \in \mathbb{Z}[N]` with its
coefficients mapped to {lean}`A`. -/
theorem plethysmMonoidAlgebra_map_algebraMap (P : MonoidAlgebra ℤ N) (x : SymmetricFunction ℤ) :
    plethysmMonoidAlgebra A P (map (algebraMap ℤ A) x) =
      mapRingHom N (algebraMap ℤ A) (plethysm ℤ (lineMonomial (binomial ℤ) N) P x) := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective ℤ x
  have h : (plethysmMonoidAlgebra A P).comp (esymmAlgHom A) =
      MvPolynomial.aeval fun r =>
        mapRingHom N (algebraMap ℤ A) ((lineMonomial (binomial ℤ) N).lambda (r + 1) P) :=
    MvPolynomial.algHom_ext fun r => by simp
  rw [map_esymmAlgHom, ← AlgHom.comp_apply, h, plethysm_esymmAlgHom,
    MvPolynomial.map_aeval_eq_aeval_map (algebraMap ℤ A) _ (RingHom.ext_int _ _)]

/-- *Over $`\mathbb{Z}`, the plethysm with {lean}`P` is the evaluation $`ev_P`* of the line-monomial
structure on $`\mathbb{Z}[N]`. -/
theorem plethysmMonoidAlgebra_int (P : MonoidAlgebra ℤ N) :
    plethysmMonoidAlgebra ℤ P = plethysm ℤ (lineMonomial (binomial ℤ) N) P :=
  algHom_ext fun r => by simp

/-- *The plethysm of $`h_n`*: $`h_n[P] = (-1)^n \lambda^n(-P)`, with its coefficients mapped to
{lean}`A`. -/
@[simp]
theorem plethysmMonoidAlgebra_of_stableHsymm (P : MonoidAlgebra ℤ N) (n : ℕ) :
    plethysmMonoidAlgebra A P (DirectSum.of _ n (stableHsymm A n)) =
      mapRingHom N (algebraMap ℤ A) ((-1) ^ n * (lineMonomial (binomial ℤ) N).lambda n (-P)) := by
  rw [← stableSymmetricMap_stableHsymm (algebraMap ℤ A), ← map_of,
    plethysmMonoidAlgebra_map_algebraMap, plethysm_of_stableHsymm]

/-- *The plethysm of $`p_n`*: $`p_n[P] = \sum_u c_u [u]^n` for $`n \ne 0`, where $`c_u` is the
coefficient of $`[u]` in {lean}`P`. -/
@[simp]
theorem plethysmMonoidAlgebra_of_stablePsum (P : MonoidAlgebra ℤ N) {n : ℕ} (hn : n ≠ 0) :
    plethysmMonoidAlgebra A P (DirectSum.of _ n (stablePsum A hn)) =
      ∑ u ∈ P.coeff.support, P.coeff u • of A N u ^ n := by
  rw [← stableSymmetricMap_stablePsum (algebraMap ℤ A), ← map_of,
    plethysmMonoidAlgebra_map_algebraMap, plethysm_of_stablePsum, lineMonomial_adams hn]
  simp [of_apply]

/-- *The generating series of the $`h_n[P]`* is $`\prod_u (1 - [u] t)^{-c_u}`, the product over the
support of $`P = \sum c_u [u]`. -/
theorem hsymmSeriesHom_plethysmMonoidAlgebra (P : MonoidAlgebra ℤ N) :
    hsymmSeriesHom A (MonoidAlgebra A N) (toConv (plethysmMonoidAlgebra A P)) =
      ∏ u ∈ P.coeff.support, rescale (-of A N u) (binomialSeries _ (-P.coeff u)) := by
  have h : hsymmSeriesHom A (MonoidAlgebra A N) (toConv (plethysmMonoidAlgebra A P)) =
      (rescale (-1) ((lineMonomial (binomial ℤ) N).totalSeries (-P))).map
        (mapRingHom N (algebraMap ℤ A)) := by
    ext n
    simp [coeff_rescale]
  simp only [h, totalSeries_lineMonomial_binomial_int, map_prod, coeff_neg, Finsupp.support_neg]
  refine prod_congr rfl fun u _ => ?_
  rw [rescale_rescale, map_rescale_binomialSeries]
  simp [of_apply]

/-- *The generating series of the $`e_n[P]`* is $`\prod_u (1 + [u] t)^c_u`, the product over the
support of $`P = \sum c_u [u]`. -/
theorem mk_plethysmMonoidAlgebra_of_stableEsymm (P : MonoidAlgebra ℤ N) :
    PowerSeries.mk (fun n => plethysmMonoidAlgebra A P (DirectSum.of _ n (stableEsymm A n))) =
      ∏ u ∈ P.coeff.support, rescale (of A N u) (binomialSeries _ (P.coeff u)) := by
  have h : PowerSeries.mk
      (fun n => plethysmMonoidAlgebra A P (DirectSum.of _ n (stableEsymm A n))) =
      ((lineMonomial (binomial ℤ) N).totalSeries P).map (mapRingHom N (algebraMap ℤ A)) := by
    ext n
    simp
  rw [h, totalSeries_lineMonomial_binomial_int, map_prod]
  refine prod_congr rfl fun u _ => ?_
  rw [map_rescale_binomialSeries]
  simp [of_apply]

/-- *The plethysm with a sum of monomials is evaluation*: $`f[[l_0] + \cdots + [l_{d-1}]]` is the
value of $`f` at $`([l_0], \ldots, [l_{d-1}])`. An element $`P = \sum c_u [u]` of $`\mathbb{Z}[N]`
with every multiplicity $`c_u` nonnegative is such a sum, for a family {lean}`l` in which each
letter $`u` occurs $`c_u` times. -/
theorem plethysmMonoidAlgebra_sum_of {d : ℕ} (l : Fin d → N) :
    plethysmMonoidAlgebra A (∑ i, of ℤ N (l i)) = eval A fun i => of A N (l i) := by
  refine algHom_ext fun r => ?_
  -- compute both sides from the evaluation over `ℤ` given by `plethysm_sum_of_isLine`
  rw [← stableSymmetricMap_stableEsymm (algebraMap ℤ A), ← map_of,
    plethysmMonoidAlgebra_map_algebraMap,
    plethysm_sum_of_isLine _ fun i => isLine_lineMonomial_of isLine_binomial_one (l i)]
  rw [eval_apply, eval_apply, specialization_map,
    MvPolynomial.map_aeval_eq_aeval_map (algebraMap ℤ A) _ (RingHom.ext_int _ _)]
  simp [of_apply]

/-- *Plethysm with an integral polynomial is plethysm by its monomials*: for $`p = \sum c_s x^s` in
$`\mathbb{Z}[\sigma]` with the line-monomial structure, $`f[p]` is $`f[\sum c_s [x^s]]` in the
monoid algebra of the monomials. -/
theorem toMultiplicative_plethysm_mvPolynomial {σ : Type*} (p : MvPolynomial σ ℤ)
    (f : SymmetricFunction ℤ) :
    -- `MvPolynomial σ ℤ` is defined as `AddMonoidAlgebra ℤ (σ →₀ ℕ)`, so `toMultiplicative`
    -- applies to `p` directly
    AddMonoidAlgebra.toMultiplicative ℤ (σ →₀ ℕ) (plethysm ℤ (mvPolynomial (binomial ℤ) σ) p f) =
      plethysmMonoidAlgebra ℤ (AddMonoidAlgebra.toMultiplicative ℤ (σ →₀ ℕ) p) f := by
  -- `toMultiplicative` sends the monomial `xˢ` to the line element `[s]`; the cast to a ring hom
  -- on `MvPolynomial σ ℤ` and the rewrite by `single_eq_monomial` use the same unfolding
  have h := (mvPolynomialHomOfIsLine (Λ' := lineMonomial (binomial ℤ) (Multiplicative (σ →₀ ℕ)))
    (AddMonoidAlgebra.toMultiplicative ℤ (σ →₀ ℕ) : MvPolynomial σ ℤ →+* _) fun s => by
      simpa [← MvPolynomial.single_eq_monomial, of_apply] using
        isLine_lineMonomial_of isLine_binomial_one (Multiplicative.ofAdd s)).map_plethysm_int p f
  rw [coe_mvPolynomialHomOfIsLine] at h
  rw [plethysmMonoidAlgebra_int]
  exact h

end SymmetricFunction

end TauCeti
