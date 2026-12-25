/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Order.Filter.TendstoCofinite
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback and pushforward along maps with finite fibres

For a map $`f : \alpha \to \beta` with finite fibres ({forward_lean}`Filter.TendstoCofinite f`),
precomposition with $`f` sends finitely supported functions on $`\beta` to finitely supported
functions on $`\alpha`; this is the linear map {forward}`Filter.TendstoCofinite.lcomapDomain`. In
the other direction Mathlib's {name}`Filter.TendstoCofinite.mapDomain` sums an arbitrary function on
$`\alpha` over the fibres of $`f`; {forward}`Filter.TendstoCofinite.lmapDomain` is that pushforward
as a linear map.

The two are transposes of each other for the pairing {name}`Finsupp.linearCombination`
({forward}`Filter.TendstoCofinite.linearCombination_mapDomain`). Precomposition is functorial in
$`f` ({forward}`Filter.TendstoCofinite.lcomapDomain_id`,
{forward}`Filter.TendstoCofinite.lcomapDomain_comp`); the functoriality of
{forward_lean (ns := Filter.TendstoCofinite)}`mapDomain` is
{name}`Filter.TendstoCofinite.mapDomain_id` and {name}`Filter.TendstoCofinite.mapDomain_comp` in
{module}`TauCeti.Order.Filter.TendstoCofinite`.
-/

public section

namespace Filter.TendstoCofinite

variable {α β γ : Type*} (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

section lcomapDomain

variable (f : α → β) [TendstoCofinite f]

/-- Precomposition with a map {lean}`f` with finite fibres, as a linear map from finitely supported
functions on {lean}`β` to finitely supported functions on {lean}`α`. -/
noncomputable def lcomapDomain : (β →₀ M) →ₗ[R] α →₀ M where
  toFun c := Finsupp.ofSupportFinite (c ∘ f) <| by
    rw [Function.support_comp_eq_preimage]
    exact finite_preimage f c.hasFiniteSupport
  map_add' c c' := by
    ext a
    simp
  map_smul' r c := by
    ext a
    simp

variable {M}

/-- The pullback of {lean}`c` along {lean}`f` takes the value {lean}`c (f a)` at {lean}`a`. -/
@[simp]
theorem lcomapDomain_apply (c : β →₀ M) (a : α) : lcomapDomain R M f c a = c (f a) := by
  simp [lcomapDomain]

/-- Pulling back along the identity is the identity. -/
@[simp]
theorem lcomapDomain_id : lcomapDomain R M (_root_.id : α → α) = LinearMap.id := by
  ext c a
  simp

/-- Pulling back along $`g \circ f` is pulling back along {lean}`g`, then along {lean}`f`. -/
theorem lcomapDomain_comp (g : β → γ) [TendstoCofinite g] :
    lcomapDomain R M (g ∘ f) = lcomapDomain R M f ∘ₗ lcomapDomain R M g := by
  ext c a
  simp

end lcomapDomain

section mapDomain

variable {R M}

variable (R M) in
/-- {name}`Filter.TendstoCofinite.mapDomain`, the sum over the fibres of a map with finite fibres,
as a linear map. -/
noncomputable def lmapDomain (f : α → β) [TendstoCofinite f] : (α → M) →ₗ[R] β → M where
  toFun := mapDomain f
  map_add' := mapDomain_add f
  map_smul' := mapDomain_smul f

@[simp]
theorem lmapDomain_apply (f : α → β) [TendstoCofinite f] (v : α → M) :
    lmapDomain R M f v = mapDomain f v := by
  rfl

/-- Summing over the fibres of {lean}`f` is the transpose of precomposition with {lean}`f`: pairing
the pushforward of {lean}`v` with a finitely supported {lean}`c` is pairing {lean}`v` with
$`c \circ f`. -/
theorem linearCombination_mapDomain (f : α → β) [TendstoCofinite f] (v : α → M) (c : β →₀ R) :
    Finsupp.linearCombination R (mapDomain f v) c =
      Finsupp.linearCombination R v (lcomapDomain R R f c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp [hc, hc']
  | single b r =>
    have hs : (lcomapDomain R R f (Finsupp.single b r)).support ⊆
        (finite_preimage_singleton f b).toFinset := by
      intro a ha
      simp only [Finsupp.mem_support_iff, lcomapDomain_apply, Finsupp.single_apply, ne_eq,
        ite_eq_right_iff, Classical.not_imp] at ha
      simp [ha.1]
    rw [Finsupp.linearCombination_single, mapDomain_apply, Finset.smul_sum,
      Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (hs := hs) (h := fun a _ ↦ zero_smul R (v a))]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha
    simp [ha]

end mapDomain

end Filter.TendstoCofinite
