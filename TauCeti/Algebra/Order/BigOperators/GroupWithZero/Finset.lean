/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing exponents in finite products

{forward}`Nat.eq_of_prod_pow_eq_of_le` shows that ordered exponent families on natural-number bases
above $`1` agree on a finite set if their products of powers over that set agree. It is used to
compare the numbers of maps between finite semisimple modules in
{module -checked}`TauCeti.RingTheory.Semisimple.Multiplicity`.

{forward}`Finset.prod_nonneg_of_nonempty` and {forward}`Finset.prod_le_prod_of_nonneg_of_le` are the
nonnegativity and monotonicity of finite products, which need no {name}`ZeroLEOneClass`.
Nonnegativity needs a nonempty index set, since the empty product $`1` is the only place where
$`0 \le 1` would be used; monotonicity holds for every index set, the empty case being $`1 \le 1`.

{forward}`Finset.prod_le_pow_card_sdiff_mul_prod` bounds a product over $`t \subseteq B` by its
product over $`B`: if $`1 \le C \cdot f(k)` for every $`k \in B \setminus t`, dropping these factors
costs at most $`C^{\#(B \setminus t)}`. {forward}`Finset.prod_eq_prod_iff_of_le₀` is the equality
case of {name}`Finset.prod_le_prod₀` for positive factors: if $`0 < f i \le g i` on $`s`, the two
products agree exactly when $`f = g` on $`s`.

{forward}`Finset.exists_mul_le_mul_of_prod_le_prod` compares consecutive factors along a self-map
$`\sigma` that maps a nonempty finset $`s` injectively into itself: if $`f` and $`g` are nonnegative
on $`s` and $`\prod_{i \in s} f(i) \le \prod_{i \in s} g(i)`, then
$`f(i) \cdot f(\sigma(i)) \le g(i) \cdot g(\sigma(i))` for some $`i \in s`, because the products
over $`s` of $`f(i) \cdot f(\sigma(i))` and of $`g(i) \cdot g(\sigma(i))` are the squares of the two
products.
-/

public section

namespace Nat

/-- If {lean}`1 < C i` and {lean}`f i ≤ g i` for every $`i \in s`, and
{lean}`∏ i ∈ s, C i ^ f i = ∏ i ∈ s, C i ^ g i`, then {lean}`f i = g i` for every $`i \in s`. -/
theorem eq_of_prod_pow_eq_of_le {ι : Type*} {s : Finset ι} {C f g : ι → ℕ}
    (hC : ∀ i ∈ s, 1 < C i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (h : ∏ i ∈ s, C i ^ f i = ∏ i ∈ s, C i ^ g i) (i : ι) (hi : i ∈ s) : f i = g i := by
  by_contra hne
  refine (Finset.prod_lt_prod₀ (fun j hj ↦ Nat.pow_pos (zero_lt_one.trans (hC j hj)))
    (fun j hj ↦ Nat.pow_le_pow_right (zero_lt_one.trans (hC j hj)) (hfg j hj))
    ⟨i, hi, Nat.pow_lt_pow_right (hC i hi) ((hfg i hi).lt_of_ne hne)⟩).ne h

end Nat

namespace Finset

variable {ι R : Type*} [CommMonoidWithZero R] {s : Finset ι} {f g : ι → R}

section PosMulMono

variable [Preorder R] [PosMulMono R]

/-- A product of nonnegative terms over a nonempty finset is nonnegative, without
{name}`ZeroLEOneClass`. -/
theorem prod_nonneg_of_nonempty (hs : s.Nonempty) (h0 : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∏ i ∈ s, f i :=
  prod_induction_nonempty _ (0 ≤ ·) (fun _ _ ha hb ↦ mul_nonneg ha hb) hs h0

/-- *Monotonicity of finite products.* If $`0 \le f i \le g i` on a finset {lean}`s`, then
{lean}`∏ i ∈ s, f i ≤ ∏ i ∈ s, g i`, without {name}`ZeroLEOneClass`: the empty product is
$`1 \le 1`. -/
theorem prod_le_prod_of_nonneg_of_le (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  have := PosMulMono.toMulPosMono (α := R)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h1 a (by simp)
  | cons a s ha hs ih =>
    rw [prod_cons, prod_cons]
    exact mul_le_mul (h1 a (by simp)) (ih (fun i hi ↦ h0 i (by simp [hi]))
      fun i hi ↦ h1 i (by simp [hi]))
      (prod_nonneg_of_nonempty hs fun i hi ↦ h0 i (by simp [hi]))
      ((h0 a (by simp)).trans (h1 a (by simp)))

/-- If $`t \subseteq B`, the values $`f(k)` are nonnegative on {lean}`t` and $`1 \le C \cdot f(k)`
for every $`k \in B \setminus t`, then the product of {lean}`f` over {lean}`t` is at most
{lean}`C ^ #(B \ t)` times its product over {lean}`B`. -/
theorem prod_le_pow_card_sdiff_mul_prod [ZeroLEOneClass R] [DecidableEq ι] {t B : Finset ι}
    (htB : t ⊆ B) (hf : ∀ k ∈ t, 0 ≤ f k) {C : R} (hC : ∀ k ∈ B \ t, 1 ≤ C * f k) :
    ∏ k ∈ t, f k ≤ C ^ #(B \ t) * ∏ k ∈ B, f k := by
  have := PosMulMono.toMulPosMono (α := R)
  rw [← prod_sdiff htB]
  calc ∏ k ∈ t, f k = 1 * ∏ k ∈ t, f k := (one_mul _).symm
    _ ≤ (∏ k ∈ B \ t, C * f k) * ∏ k ∈ t, f k :=
        mul_le_mul_of_nonneg_right (one_le_prod₀ hC) (prod_nonneg hf)
    _ = C ^ #(B \ t) * ((∏ k ∈ B \ t, f k) * ∏ k ∈ t, f k) := by
        rw [prod_mul_distrib, prod_const, mul_assoc]

end PosMulMono

section PosMulStrictMono

variable [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R] [Nontrivial R]

/-- If $`0 < f i \le g i` on a finset {lean}`s`, then {lean}`∏ i ∈ s, f i = ∏ i ∈ s, g i` exactly
when $`f(i) = g(i)` for every $`i \in s`: the analogue of
{name (scope := "Mathlib.Algebra.Order.BigOperators.Group.Finset")}`Finset.prod_eq_prod_iff_of_le`
for positive factors in an ordered semiring. -/
theorem prod_eq_prod_iff_of_le₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i := by
  refine ⟨fun h ↦ ?_, prod_congr rfl⟩
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, hfgi⟩ := hne
  exact (prod_lt_prod₀ hf hfg ⟨i, hi, (hfg i hi).lt_of_ne hfgi⟩).ne h

end PosMulStrictMono

section LinearOrder

variable [LinearOrder R] [ZeroLEOneClass R] [PosMulStrictMono R]

/-- Let {lean}`σ` map a nonempty finset {lean}`s` injectively into itself, and let {lean}`f` and
{lean}`g` be nonnegative on {lean}`s`. If {lean}`∏ i ∈ s, f i ≤ ∏ i ∈ s, g i`, then
$`f(i) \cdot f(\sigma(i)) \le g(i) \cdot g(\sigma(i))` for some $`i \in s`. -/
theorem exists_mul_le_mul_of_prod_le_prod {σ : ι → ι} (hσ : Set.MapsTo σ s s)
    (hσi : Set.InjOn σ s) (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (h : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i) : ∃ i ∈ s, f i * f (σ i) ≤ g i * g (σ i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, (Subsingleton.elim _ _).le⟩
  have := PosMulMono.toMulPosMono (α := R)
  -- `σ` restricts to a bijection of `s`, so it reindexes each product over `s`
  have hcomp (u : ι → R) : ∏ i ∈ s, u (σ i) = ∏ i ∈ s, u i :=
    prod_nbij σ hσ hσi (surjOn_of_injOn_of_card_le σ hσ hσi le_rfl) fun _ _ ↦ rfl
  have hle : ∏ i ∈ s, f i * f (σ i) ≤ ∏ i ∈ s, g i * g (σ i) := by
    rw [prod_mul_distrib, prod_mul_distrib, hcomp f, hcomp g]
    exact mul_self_le_mul_self (prod_nonneg hf) h
  have hg₂ (i : ι) (hi : i ∈ s) : 0 ≤ g i * g (σ i) := mul_nonneg (hg i hi) (hg _ (hσ hi))
  by_contra! hlt
  by_cases hpos : ∀ i ∈ s, 0 < g i * g (σ i)
  · exact (prod_lt_prod_of_nonempty₀ hpos hlt hs).not_ge hle
  · push Not at hpos
    obtain ⟨i, hi, hgi⟩ := hpos
    have h0 : ∏ i ∈ s, g i * g (σ i) = 0 := prod_eq_zero hi (le_antisymm hgi (hg₂ i hi))
    exact (h0 ▸ hle).not_gt (prod_pos fun j hj ↦ (hg₂ j hj).trans_lt (hlt j hj))

end LinearOrder

end Finset
