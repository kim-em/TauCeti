/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on evaluated multivariate Hasse derivatives

The Hasse derivative $`\partial^d (c X^\mu)` is
$`c \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot X^{\mu - d}`, so the triangle inequality
bounds the norm of $`\partial^d F` at a point $`a` by a product-binomial-weighted sum of the
coefficient norms of $`F`. This file records the resulting bound
$`H \sum_{\mu \in T} \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot A(s)^{\mu(s) - d(s)}` for a
polynomial supported on a finite set $`T` of exponents with coefficients of norm at most $`H` on
$`T`, evaluated at a point with $`\|a s\| \le A s`, and the bounds on the family
$`\mu \mapsto \partial^d (X^\mu)(a)` over a finite set of exponents, which is a row of a
multivariate jet matrix. The one-variable bounds are in
{module -checked}`TauCeti.Analysis.Polynomial.HasseDerivBound`.

For an absolute value $`v` (an {name}`AbsoluteValue` on $`R` with values in $`\mathbb{R}`), a coarse
bound in terms of a bound $`B` on the absolute values of all coefficients and partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)`,
$`v((\partial^d P)(a)) \le B \prod_i (L(i) + 1) \prod_i (2 \max(v(a_i), 1))^{L(i)}`, is
{name (scope := "TauCeti.RingTheory.MvPolynomial.Abv.Taylor")}`AbsoluteValue.apply_eval_hasseDeriv_le`;
the norm on a seminormed commutative ring need not be multiplicative, and this file does not restate
that bound for it.

## Main results

* {forward}`MvPolynomial.norm_eval_hasseDeriv_monomial_le`: the entry bound
  $`\|\partial^d (c X^\mu)(a)\| \le \|c\| \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot \|a(s)\|^{\mu(s) - d(s)}`.
* {forward}`MvPolynomial.norm_eval_hasseDeriv_le`: for $`F` supported on a finite set $`T` of
  exponents,
  $`\|\partial^d F(a)\| \le H \sum_{\mu \in T} \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot A(s)^{\mu(s) - d(s)}`.
* {forward}`MvPolynomial.norm_eval_hasseDeriv_monomial_one_le_sup'` and
  {forward}`MvPolynomial.sum_sq_norm_eval_hasseDeriv_monomial_one_le`: for $`\|a s\| \le A s` and a
  finite set $`T` of exponents, the bounds on the family $`\mu \mapsto \partial^d (X^\mu)(a)`,
  $`\mu \in T`, in the maximum form consumed by row-dependent determinant bounds and the Euclidean
  form consumed by Hadamard's inequality. The row of the jet $`(a, d)` of the jet matrix on
  $`T`-supported polynomials in the monomial basis is this family.

## References

* L. Pottmeyer, _Diophantine Approximation_, lecture notes, version of 17 January 2022,
  Lemma 2.6.1 and (2.34), pp. 68–69, for the product of binomial coefficients in several
  variables.
-/

public section

open Finset

namespace MvPolynomial

variable {R σ : Type*} [SeminormedCommRing R] [Fintype σ]

/-- The entry bound of a multivariate jet matrix:
$`\|\partial^d (c X^\mu)(a)\| \le \|c\| \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot \|a(s)\|^{\mu(s) - d(s)}`.
-/
theorem norm_eval_hasseDeriv_monomial_le (d μ : σ →₀ ℕ) (c : R) (a : σ → R) :
    ‖eval a (hasseDeriv d (monomial μ c))‖ ≤
      ‖c‖ * ∏ s, ((μ s).choose (d s) : ℝ) * ‖a s‖ ^ (μ s - d s) := by
  rw [hasseDeriv_monomial, eval_monomial,
    Finsupp.prod_fintype _ _ fun s ↦ Nat.choose_zero_right (μ s),
    Finsupp.prod_fintype _ _ fun s ↦ pow_zero (a s), ← nsmul_eq_mul, smul_mul_assoc]
  simp only [Finsupp.tsub_apply]
  calc
    _ ≤ ((∏ s, (μ s).choose (d s) : ℕ) : ℝ) * ‖c * ∏ s, a s ^ (μ s - d s)‖ := norm_nsmul_le
    _ ≤ ((∏ s, (μ s).choose (d s) : ℕ) : ℝ) * (‖c‖ * ∏ s, ‖a s‖ ^ (μ s - d s)) := by
      gcongr
      exact Finset.norm_mul_prod_pow_le _ _ _ _
    _ = ‖c‖ * ∏ s, ((μ s).choose (d s) : ℝ) * ‖a s‖ ^ (μ s - d s) := by
      rw [prod_mul_distrib, Nat.cast_prod]
      ring

/-- The entry bound of a multivariate jet matrix with coefficient $`1`:
$`\|\partial^d (X^\mu)(a)\| \le \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot \|a(s)\|^{\mu(s) - d(s)}`.
-/
theorem norm_eval_hasseDeriv_monomial_one_le [NormOneClass R] (d μ : σ →₀ ℕ) (a : σ → R) :
    ‖eval a (hasseDeriv d (monomial μ (1 : R)))‖ ≤
      ∏ s, ((μ s).choose (d s) : ℝ) * ‖a s‖ ^ (μ s - d s) := by
  simpa using norm_eval_hasseDeriv_monomial_le d μ (1 : R) a

/-- *The multivariate evaluated Hasse derivative bound*: for {lean}`F` supported on a finite set
{lean}`T` of exponents, with coefficients of norm at most {lean}`H` on {lean}`T`, and a point with
$`\|a s\| \le A s`,
$`\|\partial^d F(a)\| \le H \sum_{\mu \in T} \prod_s \operatorname{choose}(\mu(s), d(s)) \cdot A(s)^{\mu(s) - d(s)}`.
-/
theorem norm_eval_hasseDeriv_le {T : Finset (σ →₀ ℕ)} {F : MvPolynomial σ R}
    (hF : F ∈ restrictSupport R (T : Set (σ →₀ ℕ))) {H : ℝ} (hcoeff : ∀ μ ∈ T, ‖F.coeff μ‖ ≤ H)
    {a : σ → R} {A : σ → ℝ} (ha : ∀ s, ‖a s‖ ≤ A s) (d : σ →₀ ℕ) :
    ‖eval a (hasseDeriv d F)‖ ≤
      H * ∑ μ ∈ T, ∏ s, ((μ s).choose (d s) : ℝ) * A s ^ (μ s - d s) := by
  have hT : F.support ⊆ T := fun μ hμ ↦ (mem_restrictSupport_iff R).1 hF hμ
  have hF' : F = ∑ μ ∈ T, monomial μ (F.coeff μ) := F.as_sum.trans <|
    sum_subset hT fun μ _ hμ ↦ by rw [notMem_support_iff.1 hμ, map_zero]
  conv_lhs => rw [hF', map_sum, map_sum]
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun μ hμ ↦ ?_)
  refine (norm_eval_hasseDeriv_monomial_le d μ _ a).trans ?_
  gcongr with s
  · exact (norm_nonneg _).trans (hcoeff μ hμ)
  · exact hcoeff μ hμ
  · exact ha s

section Row

variable [NormOneClass R] {a : σ → R} {A : σ → ℝ}

/-- The row bound of a multivariate jet matrix in maximum form: for $`\|a s\| \le A s` and an
exponent {lean}`μ` in a finite set {lean}`T`, $`\|\partial^d (X^\mu)(a)\|` is at most the maximum
over $`\nu \in T` of $`\prod_s \operatorname{choose}(\nu(s), d(s)) \cdot A(s)^{\nu(s) - d(s)}`. -/
theorem norm_eval_hasseDeriv_monomial_one_le_sup' (ha : ∀ s, ‖a s‖ ≤ A s) (d : σ →₀ ℕ)
    {T : Finset (σ →₀ ℕ)} {μ : σ →₀ ℕ} (hμ : μ ∈ T) :
    ‖eval a (hasseDeriv d (monomial μ (1 : R)))‖ ≤
      T.sup' ⟨μ, hμ⟩ fun ν ↦ ∏ s, ((ν s).choose (d s) : ℝ) * A s ^ (ν s - d s) :=
  (norm_eval_hasseDeriv_monomial_one_le d μ a).trans <|
    le_sup'_of_le _ hμ (by gcongr with s; exact ha s)

/-- The row bound of a multivariate jet matrix in Euclidean form: for $`\|a s\| \le A s` and a
finite set {lean}`T` of exponents, $`\sum_{\mu \in T} \|\partial^d (X^\mu)(a)\|^2` is at most
$`\sum_{\mu \in T} \left(\prod_s \operatorname{choose}(\mu(s), d(s)) \cdot A(s)^{\mu(s) - d(s)}\right)^2`.
-/
theorem sum_sq_norm_eval_hasseDeriv_monomial_one_le (ha : ∀ s, ‖a s‖ ≤ A s) (d : σ →₀ ℕ)
    (T : Finset (σ →₀ ℕ)) :
    ∑ μ ∈ T, ‖eval a (hasseDeriv d (monomial μ (1 : R)))‖ ^ 2 ≤
      ∑ μ ∈ T, (∏ s, ((μ s).choose (d s) : ℝ) * A s ^ (μ s - d s)) ^ 2 :=
  sum_le_sum fun μ _ ↦ by
    gcongr
    exact (norm_eval_hasseDeriv_monomial_one_le d μ a).trans
      (by gcongr with s; exact ha s)

end Row

end MvPolynomial
