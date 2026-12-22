/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# Monomials in multivariate polynomial rings

Multiplying together a multiset of variables, one factor per element, gives the monomial whose
exponent vector is the multiplicity function of the multiset:
{forward}`TauCeti.prod_map_X_eq_monomial`. Mathlib's {name}`MvPolynomial.prod_X_pow_eq_monomial`
says the same thing for a product indexed by the support of an exponent vector; this is the
multiset-indexed form, which is how the monomials of
{name (scope := "Mathlib.RingTheory.MvPolynomial.Symmetric.Defs")}`MvPolynomial.hsymm` and
{name (scope := "Mathlib.RingTheory.MvPolynomial.Symmetric.Defs")}`MvPolynomial.msymm` are written.

The file also computes Mathlib's embedding {name}`Polynomial.toMvPolynomial` at the index $`i`,
which places a univariate polynomial in the variable $`X_i`, on monomials.

## Main results

* {forward}`TauCeti.prod_map_X_eq_monomial`: the product of a multiset of variables is the monomial
  with coefficient $`1` at the multiplicity function of the multiset.
* {forward}`TauCeti.prod_X_pow_eq_monomial_equivFunOnFinite_symm`: $`(X_1 \cdots X_n)^k` is the
  monomial with all exponents $`k`.
* {forward}`MvPolynomial.C_mul_X_add_C_mul_X_pow`: the binomial theorem for a linear form
  $`x X_i + y X_j`, as a sum of monomials.
* {forward}`MvPolynomial.coeff_prod_univ_X_pow`: the coefficients of the monomial
  $`\prod_i X_i^{L_i}` in finitely many variables.
* {forward}`MvPolynomial.prod_X_pow_ne_zero`, {forward}`MvPolynomial.prod_X_pow_eq_one_iff` and
  {forward}`MvPolynomial.isUnit_prod_X_pow_iff`: a monomial $`\prod_i X_i^{e_i}` in finitely many
  variables is nonzero, it is $`1` exactly when every exponent is $`0`, and it is a unit exactly
  when it is $`1`.
* {forward}`MvPolynomial.coeff_prod_X_pow_mul_prod_X_pow`: the coefficients of a product $`X^a Y^b`
  of monomials in two disjoint groups of variables.
* {forward}`MvPolynomial.coeff_prod_X_mul_X_pow_eq_zero`: the monomials
  $`\prod_{(i, j)} (X_iY_j)^l_{ij}` with $`\sum l = d` have no coefficient outside bidegree
  $`(d, d)` in the two groups of variables.
* {forward}`MvPolynomial.monomial_eq_X_pow_mul_monomial_erase`: a monomial splits off its power of
  $`X(b)`.
* {forward}`MvPolynomial.monomial_extendDomain`: the monomial of an exponent on a finite subtype,
  extended by zero, is $`C(a) \cdot \prod X(i)^{p(i)}` over that subtype.
* {forward}`MvPolynomial.prod_pow_ite_monomial`: substituting a monomial for $`X(i)` in a monomial.
* {forward}`MvPolynomial.eval₂_monomial_sumElim_of_eq_one`: evaluating $`c X^a Y^e` with every $`X`
  variable occurring in $`X^a` set to $`1` gives the value of $`c Y^e`.
* {forward}`Polynomial.toMvPolynomial_monomial`: a univariate monomial placed in $`X_i` is the
  multivariate monomial with exponent $`n e_i`.
-/

public section

namespace TauCeti

open MvPolynomial

/-- *A monomial is the product of the variables it uses, with multiplicity.* This is the form in
which the monomials of
{name (scope := "Mathlib.RingTheory.MvPolynomial.Symmetric.Defs")}`MvPolynomial.hsymm` and
{name (scope := "Mathlib.RingTheory.MvPolynomial.Symmetric.Defs")}`MvPolynomial.msymm` are written.
-/
theorem prod_map_X_eq_monomial {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial s.toFinsupp (1 : R) := by
  rw [Finset.prod_multiset_map_count, ← prod_X_pow_eq_monomial, Multiset.toFinsupp_support]
  exact Finset.prod_congr rfl fun a _ => by rw [Multiset.toFinsupp_apply]

/-- A power of the product of all variables is the monomial with all exponents equal to that
power. -/
theorem prod_X_pow_eq_monomial_equivFunOnFinite_symm {σ R : Type*} [CommSemiring R]
    [Fintype σ] (k : ℕ) :
    (∏ i, X i : MvPolynomial σ R) ^ k = monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ k) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), ← Finset.prod_pow]
  simp

end TauCeti

namespace MvPolynomial

variable {ι A : Type*} [CommSemiring A]

/-- The binomial theorem for a linear form in two variables, as a sum of monomials:
$`(x X_i + y X_j)^n = \sum_l C(n, l) x^l y^{n-l} X_i^l X_j^{n-l}`. -/
theorem C_mul_X_add_C_mul_X_pow (x y : A) (i j : ι) (n : ℕ) :
    (C x * X i + C y * X j) ^ n = ∑ l ∈ Finset.range (n + 1),
      monomial (Finsupp.single i l + Finsupp.single j (n - l))
        (x ^ l * y ^ (n - l) * n.choose l) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
    monomial_mul_monomial, ← map_natCast C, mul_comm, C_mul_monomial, mul_comm]

/-- The coefficient of $`X^K` in the monomial $`\prod_i X_i^{L_i}` in finitely many variables is
$`1` when the exponents agree and $`0` otherwise. -/
theorem coeff_prod_univ_X_pow [Fintype ι] (L : ι → ℕ) (K : ι →₀ ℕ) :
    (∏ i, (X i : MvPolynomial ι A) ^ L i).coeff K = if ∀ i, L i = K i then 1 else 0 := by
  classical
  simp [coeff_prod_X_pow, Finsupp.ext_iff, eq_comm]

/-- Over a nontrivial semiring, no product of powers of the variables vanishes. -/
theorem prod_X_pow_ne_zero [Nontrivial A] [Fintype ι] (e : ι → ℕ) :
    ∏ i, (X i : MvPolynomial ι A) ^ e i ≠ 0 := by
  rw [prod_X_pow, Ne, monomial_eq_zero]
  exact one_ne_zero

/-- Over a nontrivial semiring, a product of powers of the variables is $`1` exactly when every
exponent is $`0`. -/
theorem prod_X_pow_eq_one_iff [Nontrivial A] [Fintype ι] {e : ι → ℕ} :
    ∏ i, (X i : MvPolynomial ι A) ^ e i = 1 ↔ ∀ i, e i = 0 := by
  rw [prod_X_pow, ← C_1, C_apply, monomial_left_inj one_ne_zero, Finsupp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [Finsupp.indicator_of_mem (Finset.mem_univ i), FunLike.coe_zero, Pi.zero_apply]

/-- A product of powers of the variables is a unit exactly when it is $`1`. -/
theorem isUnit_prod_X_pow_iff [Fintype ι] {e : ι → ℕ} :
    IsUnit (∏ i, (X i : MvPolynomial ι A) ^ e i) ↔ ∏ i, (X i : MvPolynomial ι A) ^ e i = 1 := by
  nontriviality A
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h => h ▸ isUnit_one⟩
  have h0 := congr_arg (fun p : MvPolynomial ι A => p.coeff 0) u.mul_inv
  rw [hu, prod_X_pow, coeff_monomial_mul', ← C_1, coeff_zero_C] at h0
  split_ifs at h0 with hle
  · rw [prod_X_pow, nonpos_iff_eq_zero.mp hle, ← C_1, C_apply]
  · exact absurd h0.symm one_ne_zero

/-- The coefficient of $`X^e` in the product $`X^a Y^b` of monomials in two disjoint groups of
finitely many variables $`X_i = X(\operatorname{inl}(i))` and $`Y_j = X(\operatorname{inr}(j))` is
$`1` when {lean}`a` and {lean}`b` are the restrictions of {lean}`e` and $`0` otherwise. -/
theorem coeff_prod_X_pow_mul_prod_X_pow {κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℕ)
    (b : κ → ℕ) (e : ι ⊕ κ →₀ ℕ) :
    ((∏ i, (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) A) ^ a i) *
        ∏ j, (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) A) ^ b j).coeff e =
      if (∀ i, a i = e (Sum.inl i)) ∧ ∀ j, b j = e (Sum.inr j) then 1 else 0 := by
  have h := Fintype.prod_sum_type (fun k ↦ (X k : MvPolynomial (ι ⊕ κ) A) ^ Sum.elim a b k)
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [← h, coeff_prod_univ_X_pow]
  simp [Sum.forall]

/-- The monomials $`\prod_{(i, j)} (X_iY_j)^l_{ij}` with $`\sum l = d` have weight {lean}`d` in each
group of variables, so they have no coefficient outside bidegree $`(d, d)`. -/
theorem coeff_prod_X_mul_X_pow_eq_zero {d : ℕ} {κ : Type*} [Fintype ι] [Fintype κ]
    {l : ι × κ →₀ ℕ} (hl : ∑ p, l p = d) {e : ι ⊕ κ →₀ ℕ}
    (h : ¬((∑ i, e (Sum.inl i) = d) ∧ ∑ j, e (Sum.inr j) = d)) :
    (∏ p, (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (ι ⊕ κ) A) ^ l p).coeff e = 0 := by
  have hw (w : ι ⊕ κ → ℕ) : IsWeightedHomogeneous w
      (∏ p, (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (ι ⊕ κ) A) ^ l p)
      (∑ p, l p • (w (Sum.inl p.1) + w (Sum.inr p.2))) :=
    IsWeightedHomogeneous.prod _ _ _ fun p _ ↦
      ((isWeightedHomogeneous_X A w _).mul (isWeightedHomogeneous_X A w _)).pow (l p)
  have hweight (w : ι ⊕ κ → ℕ) : Finsupp.weight w e =
      ∑ i, e (Sum.inl i) * w (Sum.inl i) + ∑ j, e (Sum.inr j) * w (Sum.inr j) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type]
  rcases not_and_or.mp h with h | h
  · exact (hw (Sum.elim 1 0)).coeff_eq_zero e (by simpa [hweight, hl] using h)
  · exact (hw (Sum.elim 0 1)).coeff_eq_zero e (by simpa [hweight, hl] using h)

/-- A monomial splits off its power of $`X(b)`: $`r X^s = X(b)^{s_b} \cdot r X^{s - s_b e_b}`. -/
theorem monomial_eq_X_pow_mul_monomial_erase {σ : Type*} (b : σ) (s : σ →₀ ℕ) (r : A) :
    monomial s r = X b ^ s b * monomial (s.erase b) r := by
  rw [← monomial_single_add, Finsupp.single_add_erase]

/-- The monomial whose exponent is a function {lean}`p` on a finite subtype {lean}`{i // P i}`,
extended by zero to all of {lean}`ι`, is $`C(a) \cdot \prod X(i)^{p(i)}`, the product running over
that subtype.
-/
theorem monomial_extendDomain {P : ι → Prop} [DecidablePred P] [Fintype (Subtype P)]
    (p : Subtype P → ℕ) (a : A) :
    monomial (Finsupp.equivFunOnFinite.symm p).extendDomain a =
      C a * ∏ i : Subtype P, X (i : ι) ^ p i := by
  simp [Finsupp.extendDomain_eq_embDomain_subtype, monomial_eq, Finsupp.prod_embDomain,
    Finsupp.prod_fintype]

/-- Substituting a monomial $`c X^m` for $`X(i)` turns $`X^{\eta}` into a monomial: the exponent
{lean}`η i` of $`X(i)` is replaced by {lean}`η i • m`, and the coefficient is {lean}`c ^ η i`. -/
theorem prod_pow_ite_monomial {σ : Type*} [Fintype σ] [DecidableEq σ] {i : σ} (m : σ →₀ ℕ)
    (c : A) (η : σ →₀ ℕ) :
    ∏ l, (if l = i then monomial m c else X l : MvPolynomial σ A) ^ η l =
      monomial (η.erase i + η i • m) (c ^ η i) := by
  have h : ∏ l, (X l : MvPolynomial σ A) ^ η.erase i l = monomial (η.erase i) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rw [add_comm, ← mul_one (c ^ η i), ← monomial_mul_monomial, ← monomial_pow, ← h,
    Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, ite_eq_left rfl,
    Finsupp.erase_same, pow_zero, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
  have hl : l ≠ i := by simpa using hl
  rw [ite_eq_right hl, Finsupp.erase_ne hl]

/-- Evaluating the monomial $`c X^a Y^e` in the variables $`\tau \oplus \sigma` at a point whose
{name}`Sum.inl` coordinates are $`1` wherever {lean}`a` is nonzero gives the value of $`c Y^e` at
the {name}`Sum.inr` coordinates. -/
theorem eval₂_monomial_sumElim_of_eq_one {σ τ R T : Type*} [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (x : τ ⊕ σ → T) {a : τ →₀ ℕ} (hx : ∀ h ∈ a.support, x (.inl h) = 1)
    (e : σ →₀ ℕ) (c : R) :
    eval₂ φ x (monomial (a.sumElim e) c) = eval₂ φ (x ∘ Sum.inr) (monomial e c) := by
  have ha : (a.prod fun h n ↦ x (.inl h) ^ n) = 1 :=
    Finset.prod_eq_one fun h hh ↦ by simp [hx h hh]
  simp [eval₂_monomial, Finsupp.prod_sumElim, Function.comp_def, ha]

end MvPolynomial

namespace Polynomial

/-- A univariate monomial placed in the variable $`X_i` is the monomial with exponent $`n e_i`. -/
@[simp]
theorem toMvPolynomial_monomial {R σ : Type*} [CommSemiring R] (i : σ) (n : ℕ) (a : R) :
    (monomial n a).toMvPolynomial i = MvPolynomial.monomial (Finsupp.single i n) a := by
  simp [toMvPolynomial, MvPolynomial.X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial]

end Polynomial
