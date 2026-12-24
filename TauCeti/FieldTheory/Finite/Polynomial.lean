/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.Algebra.Polynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Hasse derivatives of $`q`-th powers, and evaluation, over a finite field

Over a finite field $`K` with $`q` elements, the Hasse derivatives of $`f^q` vanish at every order
not divisible by $`q` ({forward}`Polynomial.hasseDeriv_pow_natCard_eq_zero` with
{forward_lean}`q = Nat.card K`, and {forward}`Polynomial.hasseDeriv_pow_card_eq_zero` with $`q`
equal to {name}`Fintype.card` of $`K`). The {name}`Nat.card` form also holds over an infinite field,
where {forward_lean}`Nat.card K = 0`. In particular they vanish at every order $`k` with
$`0 < k < q`, since {name}`Nat.not_dvd_of_pos_of_lt` shows that $`q` does not divide such a $`k`.
Mathlib's {name}`FiniteField.card'` writes $`q` as a power of the characteristic, which reduces the
claim to {name}`Polynomial.hasseDeriv_pow_expChar_pow_eq_zero`. Consequently a Hasse derivative of
order $`k < q` commutes with multiplication by a $`q`-th power
({forward}`Polynomial.hasseDeriv_mul_pow_natCard`).

The polynomial $`X^{q^n} - X` is separable for $`n \ne 0` over any commutative ring with $`q`
elements ({forward}`Polynomial.separable_X_pow_card_pow_sub_X`). Over a finite field its splitting
field has degree $`n` ({forward}`TauCeti.finrank_splittingField_X_pow_card_pow_sub_X`).

Over a finite field with $`q` elements, $`(X - a)^q = X^q - a`
({forward}`Polynomial.X_sub_C_pow_natCard`), so $`(X - a)^q` divides $`A(X, X^q) - A(X, a)` for
$`A \in K[X][Y]` ({forward}`Polynomial.X_sub_C_pow_natCard_dvd_eval_sub_eval`). In particular
$`f^q \equiv f(a)` modulo $`(X - a)^q` for $`f \in K[X]`
({forward}`Polynomial.X_sub_C_pow_natCard_dvd_pow_natCard_sub_C_eval`).

For any polynomial $`c \in K[X]` over a finite field $`K`, the real product
$`\prod_{P \in \operatorname{normalizedFactors}(c)} (|K|^{\deg P} - 1)` is strictly positive
({forward}`Polynomial.prod_map_pow_natDegree_sub_one_pos`).

For multivariate polynomials over an integral domain $`K` (finite or infinite) in any
universe-independent index type $`\sigma`, the evaluation map {name}`MvPolynomial.evalₗ` is
injective on the submodule {name}`MvPolynomial.restrictDegree` of polynomials in $`K[\sigma]` whose
degree in each variable is at most $`\operatorname{Nat.card}(K) - 1`
({forward}`TauCeti.ker_evalₗ_restrictDegree_natCard_sub_one_eq_bot`), generalizing Mathlib's
{name}`MvPolynomial.ker_evalₗ` and {name}`MvPolynomial.eq_zero_of_eval_eq_zero`. When both $`K` and
$`\kappa` are finite, every submodule $`W` of the corresponding submodule
{name}`MvPolynomial.restrictDegree` of $`K[\kappa]` contains a polynomial vanishing outside a
prescribed finset $`S` that evaluates to a nonzero value at at least
$`\operatorname{finrank}_K(W) - (|K|^{|\kappa|} - |S|)` points of $`S`
({forward}`Submodule.exists_mem_forall_notMem_eval_eq_zero_and_finrank_sub_le_card_filter_ne_zero`).
-/

public section

namespace Polynomial

/-- $`X^{q^n} - X` is separable over a commutative ring with $`q` elements, for $`n \ne 0`: its
derivative is $`q^n X^{q^n - 1} - 1 = -1` (Mathlib's {name}`galois_poly_separable`). Over an
infinite ring, where {lean}`Nat.card R = 0`, the polynomial is $`1 - X`, also separable. -/
theorem separable_X_pow_card_pow_sub_X {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (X ^ Nat.card R ^ n - X : R[X]).Separable := by
  refine galois_poly_separable (ringChar R) _ (dvd_pow ?_ hn)
  rw [← CharP.cast_eq_zero_iff R, ← nsmul_one, card_nsmul_eq_zero']

variable {K : Type*} [Field K]

/-- Over a finite field with {forward_lean}`q = Nat.card K` elements, the Hasse derivatives of
$`f^q` vanish at every order {lean}`k` not divisible by $`q`, for instance at every {lean}`k` with
$`0 < k < q`. The statement also holds over an infinite field, where {lean}`Nat.card K = 0`,
$`k \ne 0` and $`f^0 = 1`. -/
@[simp]
theorem hasseDeriv_pow_natCard_eq_zero {k : ℕ} (hk : ¬Nat.card K ∣ k) (f : K[X]) :
    hasseDeriv k (f ^ Nat.card K) = 0 := by
  cases finite_or_infinite K with
  | inl _ =>
    have := Fintype.ofFinite K
    -- Mathlib's `FiniteField.card'` writes `q` as a power `p ^ n` of the characteristic.
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_eq_fintype_card, hcard] at hk ⊢
    exact hasseDeriv_pow_expChar_pow_eq_zero hk f
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, zero_dvd_iff] at hk
    rw [Nat.card_eq_zero_of_infinite, pow_zero, hasseDeriv_apply_one k (Nat.pos_of_ne_zero hk)]

/-- Over a finite field with {forward_lean}`q = Nat.card K` elements, a Hasse derivative of order
$`k < q` commutes with multiplication by a $`q`-th power. -/
@[simp]
theorem hasseDeriv_mul_pow_natCard {k : ℕ} (hk : k < Nat.card K) (f g : K[X]) :
    hasseDeriv k (f * g ^ Nat.card K) = hasseDeriv k f * g ^ Nat.card K := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  -- Mathlib's `FiniteField.card'` writes `q` as a power `p ^ n` of the characteristic.
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have hq : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  -- `g ^ q` is the expansion of `g` by `q = p ^ n`, which `hasseDeriv_expand_mul` pulls out.
  have hg : g ^ Nat.card K = expand K (p ^ (n : ℕ)) g := by
    rw [← hq, Nat.card_eq_fintype_card, FiniteField.Polynomial.expand_card]
  rw [hq] at hk
  simpa only [hg, mul_comm] using hasseDeriv_expand_mul hk g f

/-- Over a finite field with $`q` equal to {name}`Fintype.card` of $`K` elements, the Hasse
derivatives of $`f^q` vanish at every order {lean}`k` not divisible by $`q`, for instance at every
{lean}`k` with $`0 < k < q`.
-/
@[simp]
theorem hasseDeriv_pow_card_eq_zero [Fintype K] {k : ℕ} (hk : ¬Fintype.card K ∣ k) (f : K[X]) :
    hasseDeriv k (f ^ Fintype.card K) = 0 := by
  rw [← Nat.card_eq_fintype_card] at hk ⊢
  exact hasseDeriv_pow_natCard_eq_zero hk f

/-- Over a finite field with $`q` elements, $`(X - a)^q = X^q - a`. -/
theorem X_sub_C_pow_natCard [Finite K] (a : K) :
    (X - C a) ^ Nat.card K = X ^ Nat.card K - C a := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, ← FiniteField.Polynomial.expand_card, map_sub, expand_X, expand_C]

/-- Over a finite field with $`q` elements, $`(X - a)^q` divides $`A(X, X^q) - A(X, a)` for every
$`A \in K[X][Y]`. Over an infinite field {lean}`Nat.card K = 0`, and the statement is {lean}`1 ∣ _`.
-/
theorem X_sub_C_pow_natCard_dvd_eval_sub_eval (a : K) (A : K[X][X]) :
    (X - C a) ^ Nat.card K ∣ A.eval (X ^ Nat.card K) - A.eval (C a) := by
  cases finite_or_infinite K with
  | inl _ =>
    rw [X_sub_C_pow_natCard]
    exact sub_dvd_eval_sub _ _ _
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact one_dvd _

/-- Over a finite field with $`q` elements, $`f^q \equiv f(a)` modulo $`(X - a)^q` for every
$`f \in K[X]`: $`f^q = f(X^q)` with the coefficients of {lean}`f` fixed, so this is
{name}`X_sub_C_pow_natCard_dvd_eval_sub_eval` for {lean}`f` read in $`K[X][Y]`. Over an infinite
field {lean}`Nat.card K = 0`, and the statement is {lean}`1 ∣ _`. -/
theorem X_sub_C_pow_natCard_dvd_pow_natCard_sub_C_eval (a : K) (f : K[X]) :
    (X - C a) ^ Nat.card K ∣ f ^ Nat.card K - C (f.eval a) := by
  cases finite_or_infinite K with
  | inl _ =>
    have := Fintype.ofFinite K
    have h : f ^ Nat.card K = (f.map C).eval (X ^ Nat.card K) := by
      rw [eval_map, Nat.card_eq_fintype_card, ← FiniteField.Polynomial.expand_card, coe_expand]
    rw [h, ← eval₂_at_apply, ← eval_map]
    exact X_sub_C_pow_natCard_dvd_eval_sub_eval a _
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact one_dvd _

open scoped Classical in
/-- Over a finite field {lean}`K` with {forward_lean}`q = Nat.card K` elements, the real product
$`\prod_{P \in \operatorname{normalizedFactors}(c)} (q^{\deg P} - 1)` over the normalized
irreducible factors of any polynomial $`c \in K[X]` is strictly positive. -/
theorem prod_map_pow_natDegree_sub_one_pos [Finite K] (c : K[X]) :
    0 < ((UniqueFactorizationMonoid.normalizedFactors c).map fun P ↦
      (Nat.card K : ℝ) ^ P.natDegree - 1).prod := by
  have hq : (1 : ℝ) < Nat.card K := Nat.one_lt_cast.mpr Finite.one_lt_card
  refine Multiset.prod_pos fun z hz ↦ ?_
  rcases Multiset.mem_map.mp hz with ⟨P, hP, rfl⟩
  exact sub_pos.mpr (one_lt_pow₀ hq
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP).natDegree_pos.ne')

end Polynomial

namespace TauCeti

open Polynomial

/-- For a finite field with $`q` elements and $`n \ne 0`, the splitting field of $`X^{q^n} - X`
has degree {lean}`n` over the base field. -/
theorem finrank_splittingField_X_pow_card_pow_sub_X {K : Type*} [Field K] [Finite K]
    {n : ℕ} (hn : n ≠ 0) :
    Module.finrank K (X ^ Nat.card K ^ n - X : K[X]).SplittingField = n := by
  have : NeZero n := ⟨hn⟩
  have : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let e := IsSplittingField.algEquiv (FiniteField.Extension K (ringChar K) n)
    (X ^ Nat.card K ^ n - X : K[X])
  exact e.symm.toLinearEquiv.finrank_eq.trans (FiniteField.finrank_extension K (ringChar K) n)

end TauCeti

namespace TauCeti

open MvPolynomial

/-- Evaluation {lean}`MvPolynomial.evalₗ K σ` is injective on
{lean}`restrictDegree σ K (Nat.card K - 1)` for every integral domain {lean}`K` and every index type
{lean}`σ`, generalizing Mathlib's {name}`MvPolynomial.ker_evalₗ` and
{name}`MvPolynomial.eq_zero_of_eval_eq_zero` ({module}`Mathlib.FieldTheory.Finite.Polynomial`)
without requiring {lean}`σ` and {lean}`K` to share a universe. Over an infinite integral domain
{lean}`Nat.card K = 0` and {lean}`restrictDegree σ K 0` consists only of constants. -/
@[simp]
theorem ker_evalₗ_restrictDegree_natCard_sub_one_eq_bot {σ : Type u₁} {K : Type u₂} [CommRing K]
    [IsDomain K] :
    LinearMap.ker ((evalₗ K σ).comp (restrictDegree σ K (Nat.card K - 1)).subtype) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨p, hp⟩ hker
  suffices p = 0 from Subtype.ext this
  rw [LinearMap.mem_ker] at hker
  have heval : ∀ v : σ → K, eval v p = 0 := fun v => by
    have hv := congr_fun hker v
    rwa [LinearMap.comp_apply, Submodule.subtype_apply, evalₗ_apply] at hv
  cases finite_or_infinite K with
  | inl _ =>
    classical
    have := Fintype.ofFinite K
    obtain ⟨n, f, hf, q, rfl⟩ := p.exists_fin_rename
    have hq_eval : ∀ v : Fin n → K, (∀ i, v i ∈ (Finset.univ : Finset K)) → eval v q = 0 := by
      intro v _
      obtain ⟨u, rfl⟩ := hf.surjective_comp_right v
      simpa [eval_rename] using heval u
    have hq_deg : ∀ i : Fin n, q.degreeOf i < (Finset.univ : Finset K).card := fun i => by
      rw [restrictDegree] at hp
      have hp' := mem_restrictSupport_iff_degreeOf_le.mp hp (f i)
      rw [degreeOf_rename_of_injective hf i] at hp'
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact Nat.lt_of_le_of_lt hp' (Nat.sub_lt Nat.card_pos one_pos)
    rw [eq_zero_of_eval_zero_at_prod_finset q (fun _ => Finset.univ) hq_deg hq_eval, map_zero]
  | inr _ =>
    exact MvPolynomial.funext fun v => by rw [heval v, map_zero]

end TauCeti

open MvPolynomial in
/-- In any submodule {lean}`W ≤ restrictDegree κ K (Nat.card K - 1)` over a finite integral domain
{lean}`K` and finite index type {lean}`κ`, there exists $`P \in W` vanishing outside a prescribed
finset {lean}`S` that evaluates to a nonzero value at at least
{lean}`Module.finrank K W - (Nat.card K ^ Nat.card κ - S.card)` points of {lean}`S`. -/
theorem Submodule.exists_mem_forall_notMem_eval_eq_zero_and_finrank_sub_le_card_filter_ne_zero
    {K κ : Type*} [CommRing K] [IsDomain K] [Finite K] [Finite κ] [DecidableEq K]
    (W : Submodule K (MvPolynomial κ K)) (hW : W ≤ restrictDegree κ K (Nat.card K - 1))
    (S : Finset (κ → K)) :
    ∃ P ∈ W, (∀ x ∉ S, eval x P = 0) ∧
      Module.finrank K W - (Nat.card K ^ Nat.card κ - S.card) ≤
        (S.filter fun x => eval x P ≠ 0).card := by
  let evalW : W →ₗ[K] ((κ → K) → K) :=
    ((evalₗ K κ).comp (restrictDegree κ K (Nat.card K - 1)).subtype).comp
      (Submodule.inclusion hW)
  have hevalW_inj : Function.Injective evalW := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp,
      TauCeti.ker_evalₗ_restrictDegree_natCard_sub_one_eq_bot, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hW)
  obtain ⟨f, hf, hvan, hcard⟩ :=
    Submodule.exists_mem_forall_notMem_apply_eq_zero_and_finrank_sub_le_card_filter_ne_zero
      (LinearMap.range evalW) S
  obtain ⟨P, rfl⟩ := LinearMap.mem_range.mp hf
  have hevalW_P (x : κ → K) : evalW P x = eval x P.val := by
    simp only [evalW, LinearMap.comp_apply, Submodule.inclusion_apply, Submodule.subtype_apply,
      evalₗ_apply]
  simp_rw [hevalW_P] at hvan hcard
  rw [LinearMap.finrank_range_of_inj hevalW_inj, Nat.card_fun] at hcard
  exact ⟨P.val, P.prop, hvan, hcard⟩
