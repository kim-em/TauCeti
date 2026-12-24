/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weighted
import scripts.DocRoles

set_option doc.verso true

/-!
# Bipartite perfect matchings

A bijection $`e : \alpha \simeq \beta` defines the perfect matching
{forward_lean (ns := TauCeti.PerfectMatching)}`PerfectMatching.ofEquiv e` of $`\alpha \oplus \beta`
joining each $`a` to $`e(a)`. These are exactly the perfect matchings with no arc inside $`\alpha`
and none inside $`\beta`. Consequently, for edge weights that vanish on the distinct pairs inside
$`\alpha` and inside $`\beta`, the sum over all perfect matchings of $`\alpha \oplus \beta` of the
products of edge weights is the sum over the bijections $`e : \alpha \simeq \beta` of
$`\prod_a w(s(a, e(a)))`, a permanent. This is the combinatorial step from the Wick formula for real
Gaussian observables to the Wick formula for circular complex Gaussian vectors.

## Main definitions

* {forward_lean}`TauCeti.PerfectMatching.ofEquiv e`: the perfect matching of $`\alpha \oplus \beta`
  given by $`e : \alpha \simeq \beta`.
* {forward}`TauCeti.PerfectMatching.toEquiv`: the bijection read off a matching with no arc inside
  either summand.

## Main results

* {forward}`TauCeti.PerfectMatching.exists_eq_ofEquiv_iff`: a perfect matching of
  $`\alpha \oplus \beta` is {forward_lean (ns := TauCeti.PerfectMatching)}`ofEquiv e` for some $`e`
  exactly when it has no arc inside $`\alpha` and none inside $`\beta`.
* {forward}`TauCeti.PerfectMatching.prod_edgeFinset_ofEquiv`: the product of the edge weights of
  {forward_lean (ns := TauCeti.PerfectMatching)}`ofEquiv e`.
* {forward}`TauCeti.PerfectMatching.sum_prod_edgeFinset_eq_sum_equiv`: the sum of products of edge
  weights vanishing on distinct pairs inside $`\alpha` and inside $`\beta` is a sum over bijections
  $`\alpha \simeq \beta`.
-/

public section

open Finset

namespace TauCeti.PerfectMatching

variable {α β R : Type*}

/-- The perfect matching of $`\alpha \oplus \beta` joining each $`a : \alpha` to $`e a : \beta`. -/
def ofEquiv (e : α ≃ β) : PerfectMatching (α ⊕ β) :=
  .mk ((Equiv.sumComm α β).trans (Equiv.sumCongr e.symm e)) (fun x ↦ by cases x <;> simp)
    (fun x ↦ by cases x <;> simp)

/-- {lean}`ofEquiv e` matches $`a : \alpha` with {lean}`e a`. -/
@[simp]
theorem ofEquiv_apply_inl (e : α ≃ β) (a : α) : (ofEquiv e).val (.inl a) = .inr (e a) := by
  simp [ofEquiv]

/-- {lean}`ofEquiv e` matches $`b : \beta` with {lean}`e.symm b`. -/
@[simp]
theorem ofEquiv_apply_inr (e : α ≃ β) (b : β) : (ofEquiv e).val (.inr b) = .inl (e.symm b) := by
  simp [ofEquiv]

/-- Distinct bijections give distinct matchings. -/
theorem ofEquiv_injective : Function.Injective (ofEquiv : α ≃ β → PerfectMatching (α ⊕ β)) :=
  fun e e' h ↦ Equiv.ext fun a ↦ Sum.inr_injective <| by
    rw [← ofEquiv_apply_inl, h, ofEquiv_apply_inl]

/-- Two bijections give the same matching exactly when they are equal. -/
@[simp]
theorem ofEquiv_inj {e e' : α ≃ β} : ofEquiv e = ofEquiv e' ↔ e = e' :=
  ofEquiv_injective.eq_iff

/-- The bijection read off a perfect matching with no arc inside either summand, sending
$`a : \alpha` to its partner in {lean}`β`. -/
def toEquiv (D : PerfectMatching (α ⊕ β))
    (hα : ∀ a, (D.val (.inl a)).isRight) (hβ : ∀ b, (D.val (.inr b)).isLeft) : α ≃ β where
  toFun a := (D.val (.inl a)).getRight (hα a)
  invFun b := (D.val (.inr b)).getLeft (hβ b)
  left_inv a := by simp only [Sum.inr_getRight, D.apply_apply, Sum.getLeft_inl]
  right_inv b := by simp only [Sum.inl_getLeft, D.apply_apply, Sum.getRight_inr]

/-- The bijection read off {lean}`D` sends {lean}`a` to its partner in the right summand. -/
@[simp]
theorem toEquiv_apply (D : PerfectMatching (α ⊕ β))
    (hα : ∀ a, (D.val (.inl a)).isRight) (hβ : ∀ b, (D.val (.inr b)).isLeft) (a : α) :
    D.toEquiv hα hβ a = (D.val (.inl a)).getRight (hα a) := (rfl)

/-- The inverse bijection read off {lean}`D` sends {lean}`b` to its partner in the left summand. -/
@[simp]
theorem toEquiv_symm_apply (D : PerfectMatching (α ⊕ β))
    (hα : ∀ a, (D.val (.inl a)).isRight) (hβ : ∀ b, (D.val (.inr b)).isLeft) (b : β) :
    (D.toEquiv hα hβ).symm b = (D.val (.inr b)).getLeft (hβ b) := (rfl)

/-- Reconstructing the matching from its bijection gives the original matching. -/
@[simp]
theorem ofEquiv_toEquiv (D : PerfectMatching (α ⊕ β))
    (hα : ∀ a, (D.val (.inl a)).isRight) (hβ : ∀ b, (D.val (.inr b)).isLeft) :
    ofEquiv (D.toEquiv hα hβ) = D := by
  refine Subtype.ext <| Equiv.ext fun x ↦ ?_
  cases x with
  | inl a => rw [ofEquiv_apply_inl, toEquiv_apply, Sum.inr_getRight]
  | inr b => rw [ofEquiv_apply_inr, toEquiv_symm_apply, Sum.inl_getLeft]

/-- Reading off the bijection from its matching gives the original bijection. -/
@[simp]
theorem toEquiv_ofEquiv (e : α ≃ β) :
    (ofEquiv e).toEquiv (fun a ↦ by simp) (fun b ↦ by simp) = e :=
  ofEquiv_injective (ofEquiv_toEquiv _ _ _)

/-- A perfect matching of $`\alpha \oplus \beta` is given by a bijection $`\alpha \simeq \beta`
exactly when it has no arc inside {lean}`α` and none inside {lean}`β`. -/
theorem exists_eq_ofEquiv_iff (D : PerfectMatching (α ⊕ β)) :
    (∃ e, D = ofEquiv e) ↔ (∀ a, (D.val (.inl a)).isRight) ∧ ∀ b, (D.val (.inr b)).isLeft := by
  refine ⟨?_, fun ⟨hα, hβ⟩ ↦ ⟨D.toEquiv hα hβ, (ofEquiv_toEquiv D hα hβ).symm⟩⟩
  rintro ⟨e, rfl⟩
  exact ⟨fun a ↦ by simp, fun b ↦ by simp⟩

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The edges of {lean}`ofEquiv e` are the pairs $`s(a, e(a))`, each once. -/
theorem edgeFinset_ofEquiv (e : α ≃ β) :
    (ofEquiv e).edgeFinset = univ.image fun a ↦ s(.inl a, .inr (e a)) := by
  ext z
  induction z using Sym2.inductionOn with
  | _ x y =>
    rw [mk_mem_edgeFinset]
    simp only [mem_image, mem_univ, true_and]
    cases x <;> cases y <;> simp [eq_comm, Equiv.eq_symm_apply]

/-- The product of the edge weights of {lean}`ofEquiv e` is $`\prod_a w(s(a, e(a)))`. -/
@[simp]
theorem prod_edgeFinset_ofEquiv [CommMonoid R] (e : α ≃ β) (w : Sym2 (α ⊕ β) → R) :
    ∏ z ∈ (ofEquiv e).edgeFinset, w z = ∏ a, w s(.inl a, .inr (e a)) := by
  rw [edgeFinset_ofEquiv, prod_image]
  intro a _ a' _ h
  simpa using h

/-- *Sums over bipartite matchings.* If the edge weights vanish on distinct pairs inside {lean}`α`
and inside {lean}`β`, the sum over the perfect matchings of $`\alpha \oplus \beta` of the products
of edge weights is the sum over the bijections $`e : \alpha \simeq \beta` of
$`\prod_a w(s(a, e(a)))`. It is $`0` when {lean}`α` and {lean}`β` have different cardinalities. -/
theorem sum_prod_edgeFinset_eq_sum_equiv [CommSemiring R] (w : Sym2 (α ⊕ β) → R)
    (hα : ∀ a a', a ≠ a' → w s(.inl a, .inl a') = 0)
    (hβ : ∀ b b', b ≠ b' → w s(.inr b, .inr b') = 0) :
    ∑ D : PerfectMatching (α ⊕ β), ∏ z ∈ D.edgeFinset, w z =
      ∑ e : α ≃ β, ∏ a, w s(.inl a, .inr (e a)) := by
  simp_rw [← prod_edgeFinset_ofEquiv]
  rw [← sum_image (f := fun D ↦ ∏ z ∈ D.edgeFinset, w z) (s := univ)
    (fun e _ e' _ h ↦ ofEquiv_injective h)]
  refine (sum_subset (subset_univ _) fun D _ hD ↦ ?_).symm
  have hne : ¬∃ e, D = ofEquiv e := fun ⟨e, he⟩ ↦ hD (mem_image.2 ⟨e, mem_univ _, he.symm⟩)
  rw [exists_eq_ofEquiv_iff, not_and_or] at hne
  simp only [not_forall, Sum.not_isRight, Sum.not_isLeft] at hne
  rcases hne with ⟨a, ha⟩ | ⟨b, hb⟩
  · refine prod_eq_zero ((D.mk_mem_edgeFinset _ _).2 (Sum.inl_getLeft _ ha).symm) ?_
    apply hα
    intro h
    exact D.apply_ne (.inl a) (by rw [← Sum.inl_getLeft _ ha, ← h])
  · refine prod_eq_zero ((D.mk_mem_edgeFinset _ _).2 (Sum.inr_getRight _ hb).symm) ?_
    apply hβ
    intro h
    exact D.apply_ne (.inr b) (by rw [← Sum.inr_getRight _ hb, ← h])

end TauCeti.PerfectMatching
