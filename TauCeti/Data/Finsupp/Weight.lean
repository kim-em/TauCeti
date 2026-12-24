/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Option
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Algebra.Order.Ring.Int
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.MapDomain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights of finitely supported functions

If every variable occurring in a monomial {forward_lean (ns := Finsupp)}`(f : σ →₀ ℕ)` has weight at
most $`c`, then the weight of $`f` is at most $`\operatorname{degree}(f) \cdot c`. With $`c = -1`
over $`\mathbb{Z}`, this says that a monomial all of whose variables have negative weight has weight
at most minus its total degree, which is how negatively graded variables bound the degree of
elements of powers of the ideal of the variables.

The weight of a multiset multiplicity function is the sum of the weights of its entries.

Weights also respect scaling of the weight vector and decompose into contributions before, at,
and after a chosen coordinate in a linear order. These identities support comparisons between
lexicographic order and weighted degree.

On a product $`\iota \times \kappa` of blocks indexed by $`\iota`, the weight given by the indicator
of block $`b` sums the coefficients in that block. For natural-valued exponents, this is the degree
in block $`b`. All the blocks of the second factor of $`\iota \times \kappa` are read off at once
from the vector-valued weight in $`\kappa \to R` that {name}`Pi.single` gives the coordinates
in block $`l`, the indicator of $`l`. More generally, for a block map $`b : \sigma \to \tau`, the
indicator weight of the fibre over $`h` is the value at $`h` of the pushforward
{name}`Finsupp.mapDomain` along $`b`.

Reindexing by an index equivalence identifies the weight fibres for the pulled-back weights.
For nonzero natural weights, a finite degree sublevel gives a finite weight fibre, even when
the full variable type is infinite.

## Main results

* {forward}`Equiv.finsuppWeightEquiv`: reindexing is a bijection between the corresponding weight
  fibres.
* {forward}`Finsupp.finite_of_nat_weight_eq_of_finite_le`: nonzero natural weights with a finite
  sublevel have finite fibres of the given weight.

* {forward}`Finsupp.weight_toFinsupp`: multiset multiplicities recover the sum of entry weights.
* {forward}`Finsupp.prod_pow_eq_pow_degree`: $`\prod_i a^{t_i} = a^{\operatorname{degree}(t)}`.
* {forward}`Finsupp.prod_pow_eq_prod_sigma`, {forward}`Finsupp.sum_nsmul_eq_sum_sigma`: expanding
  $`\prod_i f(i)^{s(i)}` (resp. $`\sum_i s(i) \cdot f(i)`) over
  {forward_lean (ns := Finsupp)}`(s : σ →₀ ℕ).support.sigma fun i ↦ Finset.range (s i)`.
* {forward}`Finsupp.card_sigma_range_eq_degree`:
  {forward_lean (ns := Finsupp)}`((s : σ →₀ ℕ).support.sigma fun i ↦ Finset.range (s i)).card = s.degree`.
* {forward}`Finsupp.card_support_le_degree`: a monomial involves at most as many variables as its
  degree.
* {forward}`Finsupp.degree_optionElim`: extending by $`y` at {name}`none` adds $`y` to the degree.
* {forward}`Finsupp.degree_add_add_eq_of_add_eq`:
  {forward_lean (ns := Finsupp)}`((β + ν : σ →₀ ℕ)).degree + (μ : σ →₀ ℕ).degree = β.degree + (ρ : σ →₀ ℕ).degree`
  when $`\nu + \mu = \rho`.
* {forward}`Finsupp.degree_eq_zero_add_tail`, {forward}`Finsupp.degree_tail_of_apply_zero`,
  {forward}`Finsupp.unique_single_degree`:
  {forward_lean (ns := Finsupp)}`degree (α : Fin (n + 1) →₀ ℕ) = α 0 + degree α.tail`, vanishing at
  $`0` preserves degree under {name}`Finsupp.tail`, and in one variable
  $`\gamma = \operatorname{single}(\operatorname{default}, \operatorname{degree}(\gamma))`.
* {forward}`Finsupp.mapDomain_apply_eq_degree`: pushed forward to a type with a single element,
  a finitely supported function takes its degree as value.
* {forward}`Finsupp.prod_pow_sumElim`: splitting variables splits the weighted product into two
  factors.
* {forward}`Finsupp.prod_pow_optionElim`, {forward}`Finsupp.sum_nsmul_optionElim`: extending by $`n`
  at {name}`none` splits off the factor $`c(\operatorname{none})^n` from the weighted product
  $`\prod_i c(i)^{\operatorname{optionElim}(f, n)(i)}`, and the summand
  $`n \cdot c(\operatorname{none})` from the weighted sum.
* {forward}`Finsupp.pow_degree_le_pow_degree_optionElim`:
  $`a^{\operatorname{degree}(f)} \le b^{\operatorname{degree}(\operatorname{optionElim}(f, m))}` for
  $`0 \le a \le b` and $`1 \le b`.
* {forward}`Finsupp.weight_le_degree_nsmul`: if $`w s \le c` for all $`s`, then
  $`\operatorname{weight}(w, f) \le \operatorname{degree}(f) \cdot c`.
* {forward}`Finsupp.weight_le_degree_nsmul_of_mem_support`: the same bound, assuming $`w s \le c`
  only for the variables $`s` occurring in $`f`.
* {forward}`Finsupp.weight_le_degree_nsmul_of_monotone`: for monotone weights $`w`, if every
  variable occurring in $`f` is at most $`i`, then
  $`\operatorname{weight}(w, f) \le \operatorname{degree}(f) \cdot w(i)`.
* {forward}`Finsupp.weight_mono_of_nonneg`: if $`\forall s,\ 0 \le w(s)`, then
  $`\operatorname{weight}(w) : (\sigma \to_0 \mathbb{N}) \to M` is monotone.
* {forward}`Finsupp.weight_nonneg`: if $`\forall s,\ 0 \le w(s)`, then
  $`0 \le \operatorname{weight}(w, f)` for every {forward_lean (ns := Finsupp)}`(f : σ →₀ ℕ)`.
* {forward}`Finsupp.weight_filter_lt_add_smul_add_weight_filter_gt`: split a weight at a coordinate.
* {forward}`Finsupp.weight_smul_left`, {forward}`Finsupp.weight_neg`: scaling or negating the weight
  vector does the same to the weight.
* {forward}`Finsupp.weight_add_const`: translating the weight vector $`c` by $`m` adds
  $`\operatorname{degree}(w) \cdot m` to the weight of $`w`.
* {forward}`Finsupp.weight_eq_linearCombination`: the weight of $`u` for $`w` is
  $`\operatorname{linearCombination}(R, w, u)`.
* {forward}`Finsupp.weight_comp`: the weight of $`u` for the weights $`f \circ w` is
  $`f(\operatorname{weight}(w, u))`, for an additive map $`f`.
* {forward}`Finsupp.weight_lt_weight_of_toLex_lt`: for integer weights $`y \ge 0` with
  $`B \cdot y(j) < y(i)` whenever $`i < j`, the weight $`\operatorname{weight}(y)` is strictly
  monotone for the lexicographic order on exponent vectors of a fixed degree at most $`B`.
* {forward}`Finsupp.weight_ite_eq_mapDomain_apply`: the indicator weight of a fibre of
  $`b : \sigma \to \tau` is the corresponding value of {name}`Finsupp.mapDomain` along $`b`.
* {forward}`Finsupp.weight_ite_fst_eq_sum`: the indicator weight of a block sums its coefficients;
  for natural-valued exponents, this is the degree in that block.
* {forward}`Finsupp.weight_ite_sigma_snd_eq_sum`: the same for the blocks $`\langle i, l\rangle` of
  the coordinates $`\langle i, (a, l)\rangle` of a sigma type of products.
* {forward}`Finsupp.weight_pi_single_snd_apply`: the same for the blocks of the second factor, read
  off componentwise from the vector-valued weight in $`\kappa \to R` that
  {name}`Pi.single` gives the coordinates in block $`l`, the indicator of $`l`.
* {forward}`Finsupp.weight_ite_sumElim_eq_add_mapDomain_apply`: for the block map
  {forward_lean}`Sum.elim id b` on $`\tau \oplus \sigma`, the indicator weight of block $`h` of
  $`\operatorname{sumElim}(a, e)` is $`a(h) + \operatorname{mapDomain}(b, e)(h)`.
* {forward}`Finsupp.natCast_weight_eq_of_support_subset`: on monomials supported in a finite set
  $`s`, the weight $`\operatorname{weight}(w)` agrees with any additive functional on
  $`s \to \mathbb{Z}` taking the value $`w(i)` on the $`i`-th coordinate vector.
* {forward}`Finsupp.finite_degree_eq`, {forward}`Finsupp.finite_degree_le`: in finitely many
  variables there are finitely many exponent vectors of each degree, and of degree at most $`n`.
* {forward}`Finsupp.fintypeDegreeEq`: for a fintype of variables with decidable equality, the
  exponent vectors of degree $`n` form a fintype, enumerated by {name}`Finset.finsuppAntidiag`.
* {forward}`Finsupp.ncard_setOf_degree_eq`: in $`d` variables there are
  {forward_lean}`(d : ℕ).multichoose n` exponent vectors of degree $`n`.
* {forward}`Finsupp.ncard_setOf_support_subset_degree_eq`: there are
  {forward_lean}`(T : Set σ).ncard.multichoose n` exponent vectors of degree $`n` supported in a
  finite set $`T`.
* {forward}`Finsupp.card_degree_le_eq_choose`: there are $`\binom{m + d}{d}` exponent vectors of
  degree at most $`m` in $`d` variables.
* {forward}`Finsupp.weight_vecCons_one`, {forward}`Finsupp.injOn_weight_vecCons_one`: the weight
  {forward_lean}`![1, B]` sends {forward_lean}`(μ : Fin 2 →₀ ℕ)` to $`\mu(0) + B \cdot \mu(1)`, and
  is injective on the exponents with $`\mu 0 < B`.
* {forward}`Finsupp.single_mod_add_single_div`: for $`\mu 0 < B`, division with remainder by $`B`
  recovers $`\mu` from $`\mu(0) + B \cdot \mu(1)`.
* {forward}`Finsupp.injOn_weight_pow`: uniqueness of base-$`B` digits; the weight $`i \mapsto B^i`
  on {forward_lean}`Fin m`, $`d \mapsto \sum_i d(i) \cdot B^i`, is injective on the exponent vectors
  with entries $`< B`.
* {forward}`Finsupp.finite_weightedStrip`: the weighted strip
  {forward_lean (ns := Finsupp)}`{μ : Fin 2 →₀ ℕ | μ 0 < B ∧ weight ![1, B] μ < N}` is finite.
  Polynomials in $`Z = X(0)` and $`W = X(1)` supported on it have $`Z`-degree below $`B`, which is
  the condition under which the power substitution $`Z \mapsto X, W \mapsto X^B` is injective.
-/

public section

namespace Equiv

section FinsuppWeight

variable {σ τ A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]

/-- Reindexing is a bijection between the corresponding weight fibres. -/
def finsuppWeightEquiv (e : σ ≃ τ) (w : τ → M) (j : M) :
    {d : σ →₀ A // Finsupp.weight (w ∘ e) d = j} ≃ {d : τ →₀ A // Finsupp.weight w d = j} :=
  Equiv.subtypeEquiv (Finsupp.equivCongrLeft e) fun d ↦ by
    simp only [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.weight_mapDomain]

/-- The underlying exponent function is reindexed by the canonical Finsupp map. -/
@[simp] theorem finsuppWeightEquiv_apply (e : σ ≃ τ) (w : τ → M) (j : M)
    (d : {d : σ →₀ A // Finsupp.weight (w ∘ e) d = j}) :
    (finsuppWeightEquiv e w j d).val = Finsupp.equivMapDomain e d.val := by
  simp only [finsuppWeightEquiv, Equiv.subtypeEquiv_apply, Finsupp.equivCongrLeft_apply]


end FinsuppWeight

end Equiv

namespace Finsupp


/-- Adding the {lean}`j`-coordinate to the {lean}`i`-coordinate changes the weight as if {lean}`w i`
were added to {lean}`w j`. -/
theorem weight_add_single_apply_eq_weight_update {σ M : Type*} [DecidableEq σ] [AddCommMonoid M]
    (w : σ → M) (d : σ →₀ ℕ) (i j : σ) :
    weight w (d + single i (d j)) = weight (Function.update w j (w i + w j)) d := by
  have hw : Function.update w j (w i + w j) = w + Pi.single j (w i) := by
    ext k
    by_cases hk : k = j <;> simp [hk, add_comm]
  rw [map_add, weight_single, hw, ← weight_single_index]
  simp [weight_apply, Finsupp.sum, Finset.sum_add_distrib]

/-- The weight of the multiplicity function of a multiset is the sum of its entry weights. -/
@[simp]
theorem weight_toFinsupp {σ M : Type*} [DecidableEq σ] [AddCommMonoid M]
    (w : σ → M) (s : Multiset σ) :
    weight w s.toFinsupp = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, map_add, weight_single]
    simpa using congrArg (w i + ·) ih

/-- For block weights (each variable has weight at most $`1`, and a nonzero weight for at most one
$`k`), a monomial of multidegree at most $`D + E` splits as the product of a monomial of multidegree
at most {lean}`D` and one of multidegree at most {lean}`E`. -/
theorem exists_add_eq_of_weight_le_add {σ κ : Type*} {w : κ → σ → ℕ} (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) {D E : κ → ℕ} {u : σ →₀ ℕ}
    (hu : ∀ k, Finsupp.weight (w k) u ≤ D k + E k) :
    ∃ u₁ u₂ : σ →₀ ℕ, u₁ + u₂ = u ∧ (∀ k, Finsupp.weight (w k) u₁ ≤ D k) ∧
      ∀ k, Finsupp.weight (w k) u₂ ≤ E k := by
  classical
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective u
  induction s using Multiset.induction_on generalizing D E with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | cons i s ih =>
    simp only [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      Finsupp.weight_single, smul_eq_mul, one_mul] at hu ⊢
    obtain ⟨u₁, u₂, hu₁₂, h₁, h₂⟩ := ih fun k ↦ (Nat.le_add_left _ _).trans (hu k)
    obtain ⟨k₀, hk₀⟩ := hw i
    have hw' (k : κ) (u : σ →₀ ℕ) :
        Finsupp.weight (w k) (Finsupp.single i 1 + u) = w k i + Finsupp.weight (w k) u := by
      simp [Finsupp.weight_single]
    -- The new variable only counts in the block `k₀`, where one of the two halves has room.
    by_cases hD : Finsupp.weight (w k₀) u₁ < D k₀
    · refine ⟨Finsupp.single i 1 + u₁, u₂, by rw [← hu₁₂, add_assoc], fun k ↦ ?_, h₂⟩
      rw [hw']
      obtain rfl | hk := eq_or_ne k k₀
      · have := hw₁ k i; omega
      · simpa [hk₀ k hk] using h₁ k
    · refine ⟨u₁, Finsupp.single i 1 + u₂, by rw [← hu₁₂, add_left_comm], h₁, fun k ↦ ?_⟩
      rw [hw']
      obtain rfl | hk := eq_or_ne k k₀
      · have := hw₁ k i; have := hu k; rw [← hu₁₂, map_add] at this; omega
      · simpa [hk₀ k hk] using h₂ k

/-- A product of powers of one fixed element {lean}`a`, with exponents given by {lean}`t`, is
{lean}`a` raised to the degree of {lean}`t`. It is a simp lemma, so that {tactic}`simp` turns
Mathlib's
{name (scope := "Mathlib.RingTheory.MvPowerSeries.Substitution")}`MvPowerSeries.coeff_rescale` for a
constant family into the total-degree form
$`\operatorname{coeff}(t, \operatorname{rescale}(\_ \mapsto c, f)) = c^{\operatorname{degree}(t)} \cdot \operatorname{coeff}(t, f)`.
-/
@[simp]
theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (t : σ →₀ ℕ) (a : M) :
    (t.prod fun _ n ↦ a ^ n) = a ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, degree_apply]

/-- Expanding a product of powers {lean}`s.prod (fun i e ↦ f i ^ e)` as a product over the sigma
finset {lean}`s.support.sigma fun i ↦ Finset.range (s i)` repeats each factor $`f(i)` exactly
$`s(i)` times. -/
@[to_additive
  /-- Expanding a sum of multiples `s.sum (fun i e ↦ e • f i)` as a sum over the sigma finset
  `s.support.sigma fun i ↦ Finset.range (s i)` repeats each term `f i` exactly `s i` times. -/]
theorem prod_pow_eq_prod_sigma {σ M : Type*} [CommMonoid M] (s : σ →₀ ℕ) (f : σ → M) :
    (s.prod fun i e ↦ f i ^ e) =
      ∏ q ∈ s.support.sigma (fun i ↦ Finset.range (s i)), f q.1 := by
  simp [Finset.prod_sigma, Finsupp.prod]

/-- The cardinality of the sigma finset {lean}`s.support.sigma fun i ↦ Finset.range (s i)` is the
degree of {lean}`s`. This is not a {tactic}`simp` lemma: {name}`Finset.card_sigma` and
{name}`Finset.card_range` already simplify the left-hand side to {lean}`∑ i ∈ s.support, s i`, so
tagging it would leave it out of simp-normal form. -/
theorem card_sigma_range_eq_degree {σ : Type*} (s : σ →₀ ℕ) :
    (s.support.sigma fun i ↦ Finset.range (s i)).card = s.degree := by
  rw [Finset.card_sigma, degree_apply]
  simp_rw [Finset.card_range]

/-- Dividing a monomial {lean}`v` by a variable $`X(q)` occurring in it lowers its degree by one. -/
theorem degree_tsub_single_add_one {σ : Type*} {v : σ →₀ ℕ} {q : σ} (hq : v q ≠ 0) :
    (v - single q 1).degree + 1 = v.degree := by
  rw [degree_eq_weight_one (R := ℕ)]
  exact weight_sub_single_add hq

/-- The number of variables occurring in a monomial {lean}`s` is at most its degree, since each of
them occurs with a positive exponent. -/
theorem card_support_le_degree {σ : Type*} (s : σ →₀ ℕ) : s.support.card ≤ s.degree := by
  simpa [degree_apply] using Finset.card_nsmul_le_sum s.support s 1 fun i hi =>
    Nat.one_le_iff_ne_zero.mpr (by simpa using hi)

/-- Extending {lean}`f` to {lean}`Option σ` by the value {lean}`y` at {name}`none` adds {lean}`y` to
the degree. -/
@[simp]
theorem degree_optionElim {σ R : Type*} [AddCommMonoid R] (f : σ →₀ R) (y : R) :
    (f.optionElim y).degree = y + f.degree := by
  have h (g : Option σ →₀ R) : g.degree = g.sum fun _ e ↦ e := degree_apply g
  rw [h, sum_option_index _ _ (fun _ ↦ rfl) fun _ _ _ ↦ rfl, optionElim_apply_none,
    some_optionElim, degree_apply, Finsupp.sum]

/-- The degrees of the two parenthesizations of $`\beta + \nu + \mu` agree, with $`\nu + \mu`
written {lean}`ρ`. -/
theorem degree_add_add_eq_of_add_eq {σ R : Type*} [AddCommMonoid R] (β : σ →₀ R)
    {ν μ ρ : σ →₀ R} (h : ν + μ = ρ) : (β + ν).degree + μ.degree = β.degree + ρ.degree := by
  rw [← h, map_add, map_add, add_assoc]

/-- The degree of a finitely supported function on {lean}`Fin (n + 1)` splits into its head at $`0`
plus the degree of its tail. -/
theorem degree_eq_zero_add_tail {n : ℕ} {M : Type*} [AddCommMonoid M] (γ : Fin (n + 1) →₀ M) :
    γ.degree = γ 0 + γ.tail.degree := by
  conv_lhs => rw [← cons_tail γ]
  simpa only [degree_apply, Finsupp.sum] using Finsupp.sum_cons n γ.tail (γ 0)

/-- If {lean}`α : Fin (n + 1) →₀ M` vanishes at coordinate $`0`, then {lean}`α.tail` has the same
degree as {lean}`α`. -/
theorem degree_tail_of_apply_zero {n : ℕ} {M : Type*} [AddCommMonoid M] {α : Fin (n + 1) →₀ M}
    (hα : α 0 = 0) : α.tail.degree = α.degree := by rw [degree_eq_zero_add_tail α, hα, zero_add]

/-- In a single variable, any finitely supported function equals
$`\operatorname{single}(\operatorname{default}, \operatorname{degree}(\gamma))`. -/
theorem unique_single_degree {σ M : Type*} [Unique σ] [AddCommMonoid M] (γ : σ →₀ M) :
    γ = single default γ.degree := by
  have h := congrArg degree (unique_single γ)
  rw [degree_single] at h
  rw [h]
  exact unique_single γ

/-- Pushed forward to a type with a single element, a finitely supported function takes its
degree as value. -/
theorem mapDomain_apply_eq_degree {σ τ M : Type*} [Unique τ] [AddCommMonoid M]
    (f : σ → τ) (e : σ →₀ M) (a : τ) : e.mapDomain f a = e.degree := by
  rw [Unique.eq_default a, ← degree_mapDomain f e, degree_eq_sum, Fintype.sum_unique]

/-- The weighted product of {lean}`f.optionElim n` splits off the factor {lean}`c none ^ n`. This is
the form of Mathlib's {name}`Finsupp.prod_option_index` used to separate one variable from the
monomial weights of multivariate series. -/
@[to_additive /-- The weighted sum of {lean}`f.optionElim n` splits off the summand
{lean}`n • c none`. -/]
theorem prod_pow_optionElim {α N : Type*} [CommMonoid N] (c : Option α → N) (n : ℕ)
    (f : α →₀ ℕ) :
    (f.optionElim n).prod (c · ^ ·) = c none ^ n * f.prod (fun i k ↦ c (Option.some i) ^ k) := by
  rw [prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    optionElim_apply_none, some_optionElim]

/-- The weighted product on a disjoint union of variables is the product of the weights
on each set of variables. -/
theorem prod_pow_sumElim {α β N : Type*} [CommMonoid N] (a : α →₀ ℕ) (b : β →₀ ℕ)
    (c : α → N) (d : β → N) :
    (a.sumElim b).prod (Sum.elim c d · ^ ·) = a.prod (c · ^ ·) * b.prod (d · ^ ·) := by
  simp only [prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- A weighted product on disjoint variables, multiplied by {lean}`x`, can be evaluated with the
inner weight first and the outer weight last. -/
theorem mul_prod_pow_sumElim {α β N : Type*} [CommMonoid N] (x : N)
    (a : α →₀ ℕ) (b : β →₀ ℕ) (c : α → N) (d : β → N) :
    x * (a.sumElim b).prod (Sum.elim c d · ^ ·) =
      x * b.prod (d · ^ ·) * a.prod (c · ^ ·) := by
  rw [prod_pow_sumElim, mul_comm (a.prod (c · ^ ·)) (b.prod (d · ^ ·)), ← mul_assoc]

/-- A power {lean}`a ^ degree f` is bounded by the power {lean}`b ^ degree (f.optionElim m)` of a
larger base $`b \ge 1`, for any value {lean}`m` at {name}`none`. -/
theorem pow_degree_le_pow_degree_optionElim {σ R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) (f : σ →₀ ℕ) (m : ℕ) :
    a ^ f.degree ≤ b ^ (f.optionElim m).degree := by
  rw [degree_optionElim, pow_add]
  exact (pow_le_pow_left₀ ha hab _).trans (le_mul_of_one_le_left (pow_nonneg (ha.trans hab) _)
    (one_le_pow₀ hb))

end Finsupp

namespace Finsupp

variable {σ M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]

/-- If every variable occurring in {lean}`f` has weight at most {lean}`c`, then the weight of
{lean}`f` is at most its degree times {lean}`c`. -/
theorem weight_le_degree_nsmul_of_mem_support (f : σ →₀ ℕ) {w : σ → M} {c : M}
    (hw : ∀ s ∈ f.support, w s ≤ c) : weight w f ≤ degree f • c := by
  rw [weight_apply, degree_apply, Finsupp.sum, ← Finset.sum_nsmul_assoc]
  gcongr with s hs
  exact hw s hs

/-- If every variable has weight at most {lean}`c`, then the weight of {lean}`f` is at most its
degree times {lean}`c`. -/
theorem weight_le_degree_nsmul (f : σ →₀ ℕ) {w : σ → M} {c : M} (hw : ∀ s, w s ≤ c) :
    weight w f ≤ degree f • c :=
  weight_le_degree_nsmul_of_mem_support f fun s _ ↦ hw s

/-- If the weights {lean}`w` are monotone and every variable occurring in {lean}`f` is at most
{lean}`i`, then the weight of {lean}`f` is at most its degree times {lean}`w i`. -/
theorem weight_le_degree_nsmul_of_monotone [Preorder σ] (f : σ →₀ ℕ) {w : σ → M}
    (hw : Monotone w) {i : σ} (hf : ∀ s ∈ f.support, s ≤ i) : weight w f ≤ degree f • w i :=
  weight_le_degree_nsmul_of_mem_support f fun s hs ↦ hw (hf s hs)

/-- A weight with nonnegative coordinates is monotone on {lean}`σ →₀ ℕ`. -/
theorem weight_mono_of_nonneg {w : σ → M} (hw : ∀ s, 0 ≤ w s) :
    Monotone (weight w : (σ →₀ ℕ) → M) := fun f g hfg ↦ by
  classical
  -- `Finsupp.sum_le_sum_index` expects `IsOrderedAddMonoid M`, derived here from `AddLeftMono M`.
  have := IsOrderedAddMonoid.of_addLeftMono (α := M)
  rw [weight_apply, weight_apply]
  exact sum_le_sum_index hfg (fun s _ _ _ ↦ nsmul_le_nsmul_left (hw s)) fun _ _ ↦ zero_nsmul _

/-- A weight with nonnegative coordinates takes nonnegative values on {lean}`σ →₀ ℕ`. -/
theorem weight_nonneg {w : σ → M} (hw : ∀ s, 0 ≤ w s) (f : σ →₀ ℕ) :
    0 ≤ weight w f := by
  simpa using weight_mono_of_nonneg hw (zero_le (a := f))

end Finsupp

namespace Finsupp

variable {σ M : Type*}

/-- The {lean}`c`-weight of a finitely supported function {lean}`w` splits into the weights before
{lean}`i`, at {lean}`i`, and after {lean}`i`. -/
theorem weight_filter_lt_add_smul_add_weight_filter_gt [LinearOrder σ] {R : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (c : σ → M) (w : σ →₀ R) (i : σ) :
    weight c (w.filter (· < i)) + w i • c i + weight c (w.filter (i < ·)) = weight c w := by
  conv_rhs => rw [← filter_lt_add_single_add_filter_gt w i]
  rw [map_add, map_add, weight_single]

/-- Scaling the weight vector scales the weight. -/
theorem weight_smul_left {R S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DistribSMul S M] [SMulCommClass R S M] (s : S) (c : σ → M) (w : σ →₀ R) :
    weight (s • c) w = s • weight c w := by
  simp only [weight_apply, smul_sum, Pi.smul_apply]
  exact sum_congr fun _ _ ↦ smul_comm _ s _

/-- Negating the weight vector negates the weight of a finitely supported function. -/
@[simp] theorem weight_neg {R : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (f : σ →₀ R) (c : σ → M) : weight (-c) f = -weight c f := by
  simpa only [neg_smul, one_smul] using weight_smul_left (-1 : ℤ) c f

/-- Translating the weight vector {lean}`c` by {lean}`m` adds {lean}`degree w • m` to the weight of
{lean}`w`. -/
@[simp]
theorem weight_add_const {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (c : σ → M)
    (m : M) (w : σ →₀ R) : weight (fun i ↦ c i + m) w = weight c w + w.degree • m := by
  simp [weight_apply, degree_apply, Finsupp.sum, smul_add, Finset.sum_add_distrib,
    Finset.sum_smul]

/-- The weight of {lean}`u` for the weights {lean}`w` is the linear combination
$`\sum_i u(i) \cdot w(i)`. This holds by definition: Mathlib defines $`\operatorname{weight}(w)` as
{lean}`linearCombination R w` viewed as an additive map. -/
theorem weight_eq_linearCombination {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (w : σ → M) (u : σ →₀ R) : weight w u = linearCombination R w u :=
  rfl

/-- The weight of {lean}`u` for the weights $`f \circ w` is the image under {lean}`f` of the weight
of {lean}`u` for {lean}`w`. -/
@[simp]
theorem weight_comp {D : Type*} [AddCommMonoid M] [AddCommMonoid D] (f : M →+ D) (w : σ → M)
    (u : σ →₀ ℕ) : weight (f ∘ w) u = f (weight w u) := by
  simp [weight_apply, map_finsuppSum]

end Finsupp

namespace Finsupp

/-- A weight on a product of finite types can be summed over each block first. -/
theorem weight_prod_eq_sum {κ ι R M : Type*} [Fintype κ] [Fintype ι] [Semiring R]
    [AddCommMonoid M] [Module R M] (n : κ × ι →₀ R) (w : κ × ι → M) :
    weight w n = ∑ h, ∑ i, n (h, i) • w (h, i) := by
  rw [weight_eq_sum, Fintype.sum_prod_type]

/-- The indicator weight of the fibre of {lean}`b` over {lean}`h` is the value at {lean}`h` of the
pushforward of {lean}`e` along {lean}`b`, that is, the sum of the coefficients of {lean}`e` at the
indices lying over {lean}`h`. -/
theorem weight_ite_eq_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (e : σ →₀ R) (h : τ) :
    weight (fun j ↦ if b j = h then (1 : R) else 0) e = e.mapDomain b h := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, mapDomain_add, add_apply]
  | single j n => by_cases hj : b j = h <;> simp [weight_single, mapDomain_single, hj]

/-- The indicator weight of block {lean}`b` of a finitely supported function on
$`\iota \times \kappa` is the sum of its coefficients in block {lean}`b`. -/
theorem weight_ite_fst_eq_sum {ι κ R : Type*} [Fintype κ] [DecidableEq ι] [Semiring R]
    (e : ι × κ →₀ R) (b : ι) :
    weight (fun p : ι × κ ↦ if p.1 = b then (1 : R) else 0) e = ∑ l, e (b, l) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_apply, Finset.sum_add_distrib]
  | single p n =>
    obtain ⟨h, l⟩ := p
    by_cases hb : h = b
    · subst hb
      classical
      simp [Finsupp.weight_single, Finsupp.single_apply]
    · simp [Finsupp.weight_single, hb]

/-- The indicator weight of the coordinates of {lean}`Σ i, α i × β i` lying over
$`\langle i, l\rangle` in {lean}`Σ i, β i` is the sum of the coefficients at
$`\langle i, (a, l)\rangle` over $`a : \alpha i`; for natural-valued exponents, this is the degree
in block {lean}`l` at index {lean}`i`. -/
theorem weight_ite_sigma_snd_eq_sum {ι R : Type*} {α β : ι → Type*}
    [DecidableEq (Σ i, β i)] [Semiring R] (e : (Σ i, α i × β i) →₀ R) (i : ι)
    [Fintype (α i)] (l : β i) :
    weight (fun p : Σ i, α i × β i ↦
        if (⟨p.1, p.2.2⟩ : Σ i, β i) = ⟨i, l⟩ then (1 : R) else 0) e = ∑ a, e ⟨i, (a, l)⟩ := by
  classical
  rw [weight_ite_eq_mapDomain_apply (fun p : Σ i, α i × β i ↦ (⟨p.1, p.2.2⟩ : Σ i, β i)),
    mapDomain_apply, Finsupp.sum]
  simp_rw [single_apply]
  rw [← Finset.sum_filter]
  let g : α i ↪ Σ i, α i × β i := ⟨fun a ↦ ⟨i, (a, l)⟩, fun a b h ↦ by simpa using h⟩
  -- Reindex the sum over `α i` as a sum over the image of `g` in the sigma type.
  have hmap : ∑ x ∈ Finset.univ.map g, e x = ∑ a, e ⟨i, (a, l)⟩ := Finset.sum_map _ g ⇑e
  rw [← hmap]
  refine Finset.sum_subset ?_ fun x hx hnx ↦ ?_
  · rintro ⟨j, a, b⟩ hx
    simp only [Finset.mem_filter, Sigma.mk.inj_iff] at hx
    obtain ⟨-, rfl, hb⟩ := hx
    obtain rfl := eq_of_heq hb
    exact Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact not_not.1 fun h ↦ hnx (Finset.mem_filter.2 ⟨mem_support_iff.2 h, rfl⟩)

/-- For the vector-valued weight {lean}`(Pi.single l 1 : κ → R)` of the coordinate $`(a, l)` of
$`\iota \times \kappa`, recording its block {lean}`l` of the second factor, the component at
{lean}`l` of the weight of {lean}`e` is the sum of the coefficients of {lean}`e` in block {lean}`l`;
for natural-valued exponents, this is the degree in that block. -/
theorem weight_pi_single_snd_apply {ι κ R : Type*} [Fintype ι] [DecidableEq κ] [Semiring R]
    (e : ι × κ →₀ R) (l : κ) :
    weight (fun p : ι × κ ↦ (Pi.single p.2 1 : κ → R)) e l = ∑ a, e (a, l) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg, add_apply,
      Finset.sum_add_distrib]
  | single p n =>
    obtain ⟨b, h⟩ := p
    by_cases hl : h = l
    · subst hl
      classical
      simp [Finsupp.weight_single, Finsupp.single_apply]
    · simp [Finsupp.weight_single, Ne.symm hl]

end Finsupp

namespace Finsupp

/-- On $`\tau \oplus \sigma`, with the block map {lean}`Sum.elim id b` that puts the coordinate
{lean}`(Sum.inl h : τ ⊕ σ)` into block {lean}`h`, the indicator weight of block {lean}`h` of
{lean}`a.sumElim e` is {lean}`a h + e.mapDomain b h`. -/
theorem weight_ite_sumElim_eq_add_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (a : τ →₀ R) (e : σ →₀ R) (h : τ) :
    weight (fun v ↦ if Sum.elim id b v = h then (1 : R) else 0) (a.sumElim e) =
      a h + e.mapDomain b h := by
  rw [weight_ite_eq_mapDomain_apply, sumElim_eq_add, mapDomain_add, ← mapDomain_comp,
    ← mapDomain_comp]
  simp

end Finsupp

namespace Finsupp

/-- If an additive functional {lean}`μ` on the integer vectors indexed by a finite set {lean}`s`
takes the value $`w(i)` on the $`i`-th coordinate vector, then {lean}`μ` agrees with the weight
$`\operatorname{weight}(w)` on every monomial supported in {lean}`s`. -/
theorem natCast_weight_eq_of_support_subset {σ : Type*} [DecidableEq σ] {s : Finset σ}
    (μ : (s → ℤ) →+ ℤ) {w : σ → ℕ} (hμ : ∀ i : s, μ (Pi.single i 1) = w i) {a : σ →₀ ℕ}
    (ha : a.support ⊆ s) : (weight w a : ℤ) = μ fun i ↦ (a i : ℤ) := by
  rw [weight_apply, Finsupp.sum_of_support_subset a ha _ (by simp), Nat.cast_sum,
    ← Finset.sum_coe_sort s]
  conv_rhs => rw [← Finset.univ_sum_single fun i : s ↦ (a i : ℤ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (Pi.single i (a i : ℤ) : s → ℤ) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul', Nat.smul_one_eq_cast]
  rw [hc, map_nsmul, hμ]
  simp

end Finsupp

namespace Finsupp

/-- In finitely many variables there are finitely many exponent vectors of each degree. -/
instance finite_degree_eq {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree = n} :=
  (finite_of_degree_eq n).to_subtype

/-- In finitely many variables there are finitely many exponent vectors of degree at most {lean}`n`.
-/
instance finite_degree_le {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree ≤ n} :=
  (finite_of_degree_le n).to_subtype

/-- For a fintype of variables with decidable equality, the exponent vectors of degree {lean}`n`
form a fintype, enumerated by {name}`Finset.finsuppAntidiag`. -/
instance fintypeDegreeEq {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    Fintype {s : σ →₀ ℕ // s.degree = n} :=
  Fintype.ofFinset (p := {s : σ →₀ ℕ | s.degree = n}) ((Finset.univ : Finset σ).finsuppAntidiag n)
    fun s ↦ by simp [Finset.mem_finsuppAntidiag, degree_eq_sum]

/-- There are {lean}`T.ncard.multichoose n` exponent vectors of degree {lean}`n` supported in a
finite set {lean}`T` of variables. -/
theorem ncard_setOf_support_subset_degree_eq {σ : Type*} (T : Set σ) [Finite T] (n : ℕ) :
    {s : σ →₀ ℕ | ↑s.support ⊆ T ∧ s.degree = n}.ncard = T.ncard.multichoose n := by
  classical
  have h : {s : σ →₀ ℕ | ↑s.support ⊆ T ∧ s.degree = n} =
      (T.toFinite.toFinset.finsuppAntidiag n : Set (σ →₀ ℕ)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_finsuppAntidiag', degree_apply,
      Finsupp.sum, ← Finset.coe_subset, Set.Finite.coe_toFinset, and_comm]
  rw [h, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_multichoose,
    Set.ncard_eq_toFinset_card T T.toFinite]

/-- In $`d = \operatorname{card} \sigma` variables there are {forward_lean}`(d : ℕ).multichoose n`
exponent vectors of degree {lean}`n`. -/
theorem ncard_setOf_degree_eq {σ : Type*} [Fintype σ] (n : ℕ) :
    {s : σ →₀ ℕ | s.degree = n}.ncard = (Fintype.card σ).multichoose n := by
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    ncard_setOf_support_subset_degree_eq (Set.univ : Set σ) n

/-- For a fintype of variables with decidable equality, the exponent vectors of degree at most
{lean}`n` form a fintype, enumerated degree by degree by {name}`Finset.finsuppAntidiag`. -/
instance fintypeDegreeLe {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    Fintype {s : σ →₀ ℕ // s.degree ≤ n} :=
  Fintype.ofFinset (p := {s : σ →₀ ℕ | s.degree ≤ n})
    ((Finset.range (n + 1)).biUnion fun m ↦ (Finset.univ : Finset σ).finsuppAntidiag m)
    fun s ↦ by simp [Finset.mem_finsuppAntidiag, degree_eq_sum]

/-- There are $`\binom{m + d}{d}` exponent vectors of degree at most {lean}`m` in
$`d = \operatorname{card} \sigma` variables. -/
theorem card_degree_le_eq_choose (σ : Type*) [Fintype σ] (m : ℕ) :
    Nat.card {s : σ →₀ ℕ // s.degree ≤ m} = (m + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  have hset : {s : σ →₀ ℕ | s.degree ≤ m} =
      ↑((Finset.range (m + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)) := by
    ext s
    simp [Finset.mem_finsuppAntidiag, degree_eq_sum]
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
    rw [Finset.mem_finsuppAntidiag] at hk hl
    exact hk.1.symm.trans hl.1

end Finsupp

namespace Finsupp

/-- The weight {lean}`![1, B]` sends the exponent {lean}`μ` of $`Z^{\mu} 0 W^{\mu} 1` to
{lean}`μ 0 + B * μ 1`. -/
theorem weight_vecCons_one (B : ℕ) (μ : Fin 2 →₀ ℕ) : weight ![1, B] μ = μ 0 + B * μ 1 := by
  simp [weight_apply, Finsupp.sum_fintype, mul_comm]

/-- The weight {lean}`![1, B]` is injective on the exponents $`\mu` with $`\mu 0 < B`: $`\mu 0` and
$`\mu 1` are the remainder and the quotient of $`\mu(0) + B \cdot \mu(1)` on division by {lean}`B`.
-/
theorem injOn_weight_vecCons_one (B : ℕ) :
    Set.InjOn (weight ![1, B]) {μ : Fin 2 →₀ ℕ | μ 0 < B} := by
  intro μ hμ ν hν h
  simp only [Set.mem_ofPred_eq] at hμ hν
  rw [weight_vecCons_one, weight_vecCons_one] at h
  have hB : 0 < B := (Nat.zero_le _).trans_lt hμ
  have h0 : μ 0 = ν 0 := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hμ, Nat.mod_eq_of_lt hν] using
      congrArg (· % B) h
  have h1 : μ 1 = ν 1 := by
    simpa [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hμ, Nat.div_eq_of_lt hν] using
      congrArg (· / B) h
  exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Division with remainder by {lean}`B` recovers an exponent {lean}`μ` with {lean}`μ 0 < B` from
its weight {lean}`μ 0 + B * μ 1`: the remainder is {lean}`μ 0` and the quotient is {lean}`μ 1`. -/
theorem single_mod_add_single_div {B : ℕ} {μ : Fin 2 →₀ ℕ} (hμ : μ 0 < B) :
    single 0 ((μ 0 + B * μ 1) % B) + single 1 ((μ 0 + B * μ 1) / B) = μ := by
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [Nat.mod_eq_of_lt hμ]
  · simp [Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt hμ), Nat.div_eq_of_lt hμ]

/-- *Uniqueness of base-{lean}`B` digits.* The base-{lean}`B` weight
$`d \mapsto \sum_i d(i) \cdot B^i` of exponent vectors in {lean}`m` variables is injective on the
vectors all of whose entries are $`< B`. For $`B \le 1` this box has at most one element. -/
theorem injOn_weight_pow (m B : ℕ) :
    Set.InjOn (weight fun i : Fin m ↦ B ^ (i : ℕ)) {d | ∀ i, d i < B} := by
  have key (d : Fin m →₀ ℕ) (hd : ∀ i, d i < B) :
      weight (fun i : Fin m ↦ B ^ (i : ℕ)) d =
        finFunctionFinEquiv fun i ↦ (⟨d i, hd i⟩ : Fin B) := by
    simp [weight_eq_sum]
  intro d hd d' hd' h
  have := finFunctionFinEquiv.injective (Fin.ext ((key d hd).symm.trans (h.trans (key d' hd'))))
  exact Finsupp.ext fun i ↦ congrArg Fin.val (congrFun this i)

/-- The weighted strip {lean}`{μ | μ 0 < B ∧ weight ![1, B] μ < N}` of two-variable exponents is
finite. It is empty when $`B = 0`; otherwise both weights are nonzero. -/
theorem finite_weightedStrip (B N : ℕ) :
    {μ : Fin 2 →₀ ℕ | μ 0 < B ∧ weight ![1, B] μ < N}.Finite := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp
  · exact (finite_of_nat_weight_lt ![1, B] (Fin.forall_fin_two.2 ⟨one_ne_zero, hB.ne'⟩) N).subset
      fun _ h ↦ h.2

/-- Nonzero natural weights with a finite sublevel set at degree n have a finite exponent fibre. -/
theorem finite_of_nat_weight_eq_of_finite_le {σ : Type*} (w : σ → ℕ)
    (hw : ∀ x, w x ≠ 0) (n : ℕ) (hfin : {x | w x ≤ n}.Finite) :
    {d : σ →₀ ℕ | weight w d = n}.Finite := by
  classical
  let s : Set σ := {x | w x ≤ n}
  let e : s ↪ σ := Function.Embedding.subtype _
  have : Finite s := hfin.to_subtype
  refine ((finite_of_nat_weight_eq (fun x : s => w x) (fun x => hw x) n).image
    (embDomain e)).subset ?_
  intro d hd
  have hs : ↑d.support ⊆ Set.range e := by
    intro x hx
    have hxw : w x ≤ n := (le_weight_of_ne_zero' w (mem_support_iff.mp hx)).trans_eq hd
    exact ⟨⟨x, hxw⟩, rfl⟩
  refine ⟨comapDomain e d e.injective.injOn, ?_, embDomain_comapDomain hs⟩
  rw [Set.mem_ofPred_eq]
  calc
    _ = weight w (embDomain e (comapDomain e d e.injective.injOn)) := by
      simp only [weight_apply, sum_embDomain, e, Function.Embedding.subtype_apply]
    _ = n := by rw [embDomain_comapDomain hs]; exact hd

end Finsupp

section LexWeight

open Finset

variable {σ : Type*}

/-- Let $`a, b` be integers, {lean}`b` nonnegative, with equal sums over a finite set {lean}`s`,
agreeing below $`j \in s`, with {lean}`a j < b j`. Then the sum of the $`a(i)` with $`j < i` is at
least $`1`. -/
private theorem one_le_sum_ite_lt [LinearOrder σ] {s : Finset σ} {j : σ} (hjs : j ∈ s)
    {a b : σ → ℤ} (hb : ∀ i, 0 ≤ b i) (h_eq : ∀ i < j, a i = b i) (h_j : a j < b j)
    (h_sum : ∑ i ∈ s, a i = ∑ i ∈ s, b i) : 1 ≤ ∑ i ∈ s, if j < i then a i else 0 := by
  have h : ∑ i ∈ s, ((if i = j then 1 else 0) - if j < i then a i else 0) ≤
      ∑ i ∈ s, (b i - a i) := by
    refine sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h.not_gt, h_eq i h]
    · simp only [lt_irrefl, ite_true, ite_false]
      lia
    · simp only [h, h.ne', ite_true, ite_false]
      linarith [hb i]
  rw [sum_sub_distrib, sum_sub_distrib, h_sum, sub_self] at h
  simp only [sum_ite_eq', hjs, ite_true] at h
  lia

/-- Let {lean}`y` be nonnegative integers with $`B \cdot y(j) < y(i)` whenever $`i < j`, and let
$`a, b` be nonnegative integers on a finite set {lean}`s` with equal sums at most {lean}`B`,
agreeing below $`j \in s`, with {lean}`a j < b j`. Then
{lean}`∑ i ∈ s, a i * y i < ∑ i ∈ s, b i * y i`. -/
private theorem sum_mul_lt_sum_mul [LinearOrder σ] {B : ℕ} {y : σ → ℤ} (hy : ∀ i, 0 ≤ y i)
    (h_gap : ∀ i j, i < j → B * y j < y i) {s : Finset σ} {j : σ} (hjs : j ∈ s)
    {a b : σ → ℤ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h_eq : ∀ i < j, a i = b i)
    (h_j : a j < b j) (h_sum : ∑ i ∈ s, a i = ∑ i ∈ s, b i) (hB : ∑ i ∈ s, a i ≤ B) :
    ∑ i ∈ s, a i * y i < ∑ i ∈ s, b i * y i := by
  -- `F i` is `a i` for `i > j` and `0` otherwise.
  set F : σ → ℤ := fun i ↦ if j < i then a i else 0
  have h_one : 1 ≤ ∑ i ∈ s, F i := one_le_sum_ite_lt hjs hb h_eq h_j h_sum
  -- The difference of the sums is at least `y j - ∑ F i * y i`.
  have h_diff : y j - ∑ i ∈ s, F i * y i ≤ ∑ i ∈ s, (b i - a i) * y i := by
    rw [show y j = ∑ i ∈ s, (if i = j then y j else 0) by simp [hjs], ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [F, h.ne, h.not_gt, h_eq i h]
    · simp only [F, lt_irrefl, ite_true, ite_false]
      nlinarith [hy i]
    · simp only [F, h, h.ne', ite_true, ite_false]
      nlinarith [hy i, hb i]
  have h_le : ∑ i ∈ s, F i ≤ B :=
    (sum_le_sum fun i _ ↦ by by_cases h : j < i <;> simp [F, h, ha i]).trans hB
  -- Each term `F i * y i` is at most `F i * (y j - 1) / B`.
  have h_term : (B : ℤ) * ∑ i ∈ s, F i * y i ≤ (∑ i ∈ s, F i) * (y j - 1) := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h : j < i
    · simp only [F, h, ite_true]
      nlinarith [h_gap j i h, ha i]
    · simp [F, h]
  have h_small : ∑ i ∈ s, F i * y i < y j := by
    refine lt_of_mul_lt_mul_left ?_ (show (0 : ℤ) ≤ B by lia)
    nlinarith [mul_le_mul_of_nonneg_right h_le (hy j)]
  simp only [sub_mul, sum_sub_distrib] at h_diff
  linarith

namespace Finsupp

/-- Let {lean}`y` be nonnegative integers with $`B \cdot y(j) < y(i)` whenever $`i < j`. If
{lean}`(α : σ →₀ ℕ)` and {lean}`(β : σ →₀ ℕ)` have the same degree at most {lean}`B` and
{lean}`toLex α < toLex β`, then the weight of {lean}`α` with respect to {lean}`y` is less than that
of {lean}`β`. -/
theorem weight_lt_weight_of_toLex_lt [LinearOrder σ] {B : ℕ} {y : σ → ℤ} (hy : ∀ i, 0 ≤ y i)
    (h_gap : ∀ i j, i < j → B * y j < y i) {α β : σ →₀ ℕ} (h_deg : α.degree = β.degree)
    (hB : β.degree ≤ B) (h_lt : toLex α < toLex β) : weight y α < weight y β := by
  obtain ⟨j, h_eq, h_j⟩ := Lex.lt_iff.1 h_lt
  simp only [ofLex_toLex] at h_eq h_j
  classical
  -- Write all sums over `s = supp α ∪ supp β`.
  set s := α.support ∪ β.support
  have hjs : j ∈ s := mem_union_right _ (mem_support_iff.2 (by lia))
  have h_weight (γ : σ →₀ ℕ) (hγ : γ.support ⊆ s) : weight y γ = ∑ i ∈ s, (γ i : ℤ) * y i := by
    rw [weight_apply, sum_of_support_subset _ hγ _ (by simp)]
    simp
  have h_degree (γ : σ →₀ ℕ) (hγ : γ.support ⊆ s) : (γ.degree : ℤ) = ∑ i ∈ s, (γ i : ℤ) := by
    rw [degree_apply, sum_subset hγ (by simp_all), Nat.cast_sum]
  rw [h_weight α subset_union_left, h_weight β subset_union_right]
  refine sum_mul_lt_sum_mul hy h_gap hjs (fun i ↦ (α i).cast_nonneg)
    (fun i ↦ (β i).cast_nonneg) (fun i hi ↦ by rw [h_eq i hi]) (by exact_mod_cast h_j) ?_ ?_
  · rw [← h_degree α subset_union_left, ← h_degree β subset_union_right, h_deg]
  · rw [← h_degree α subset_union_left]
    exact_mod_cast h_deg ▸ hB

end Finsupp

end LexWeight

namespace Finsupp

/-- For positive natural weights, weight one is a single factor of weight one. -/
theorem weight_eq_one_iff_of_pos {σ : Type*} (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    {d : σ →₀ ℕ} : weight w d = 1 ↔ ∃ i, w i = 1 ∧ d = single i 1 := by
  classical
  constructor
  · intro hd
    let : NonTorsionWeight ℕ w := nonTorsionWeight_of ℕ w (fun i ↦ (hw i).ne')
    have hne : d ≠ 0 := by intro h; simp [h] at hd
    obtain ⟨i, hi⟩ := ne_iff.mp hne
    have hwi : w i = 1 := Nat.le_antisymm ((le_weight_of_ne_zero' w hi).trans_eq hd) (hw i)
    have hs := weight_sub_single_add (w := w) hi
    rw [hd, hwi] at hs
    have hz : weight w (d - single i 1) = 0 := by omega
    have hsub := (weight_eq_zero_iff_eq_zero w).mp hz
    refine ⟨i, hwi, ?_⟩
    have he := sub_add_single_one_cancel hi
    rw [hsub, zero_add] at he
    exact he.symm
  · rintro ⟨i, hi, rfl⟩
    simp only [weight_single, one_smul, hi]

end Finsupp
