/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.Group.Subgroup.Map

set_option doc.verso true

/-!
# Completely reducible subgroups of an affine group

Let $`G` be an affine group over $`k` and let $`\Gamma` be a subgroup of $`G(k)`. Each cocharacter
$`\lambda` of $`G` has the dynamic parabolic $`P(\lambda)`, on which
$`\lim_{t \to 0} \lambda(t) g \lambda(t)^{-1}` exists, and the Levi subgroup $`Z(\lambda)`, the
centralizer of $`\lambda`. Conjugation by a point $`p` of $`P(\lambda)` preserves $`P(\lambda)` and
gives the subgroup $`Z(p \lambda p^{-1})` of $`P(\lambda)`.

The subgroup $`\Gamma` is *$`G`-completely reducible* if, for each $`P(\lambda)` that contains
$`\Gamma`, one of these conjugates $`Z(p \lambda p^{-1})` of $`Z(\lambda)` contains $`\Gamma`. This
file proves that the condition is invariant under conjugation, and that it holds exactly when, for
each $`P(\lambda)` that contains $`\Gamma`, the limit map of $`P(\lambda)` agrees on $`\Gamma` with
conjugation by a point of $`P(\lambda)`. For a subgroup with given generators it is enough to test
the generators.

The group $`G` need not be connected or reductive. In general the condition concerns only the
conjugates of the Levi subgroup $`Z(\lambda)` of the given cocharacter. It has its usual meaning
when $`k` is an algebraically closed field and the identity component of $`G` is reductive: then the
$`Z(p \lambda p^{-1})` are all Levi subgroups of $`P(\lambda)`. Over an algebraically closed field,
$`\Gamma` satisfies the condition exactly when its Zariski closure does, because $`P(\lambda)` and
$`Z(\lambda)` are closed.

## Main definitions

* {forward}`Subgroup.IsGCompletelyReducible`: complete reducibility of a subgroup of $`G(k)`.

## Main results

* {forward}`Subgroup.isGCompletelyReducible_map_conj_iff`: invariance under conjugation.
* {forward}`Subgroup.isGCompletelyReducible_iff_exists_limit_eq_conj`: the criterion by limits.
* {forward}`Subgroup.isGCompletelyReducible_closure_range_iff`: the criterion for a family of
  generators.

## References

* M. Bate, B. Martin, G. Röhrle, _A geometric approach to complete reducibility_, Invent. Math. 161
  (2005), §§2 and 6.
* [L. Fargues, P. Scholze, _Geometrization of the local Langlands correspondence_,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter

namespace Subgroup

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

/-- A subgroup {lean}`Γ` of $`G(k)` is *$`G`-completely reducible* if, for each cocharacter
$`\lambda` with $`\Gamma \le P(\lambda)`, some conjugate $`Z(p\lambda p^{-1})` of the Levi subgroup
$`Z(\lambda)` contains {lean}`Γ`, with $`p` in $`P(\lambda)`. -/
def IsGCompletelyReducible (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
    ∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p)

theorem isGCompletelyReducible_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      ∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p) :=
  Iff.rfl

/-- The trivial subgroup is completely reducible. -/
@[simp]
theorem isGCompletelyReducible_bot :
    IsGCompletelyReducible (⊥ : Subgroup (WithConv (H →ₐ[k] k))) :=
  fun _ _ ↦ ⟨1, one_mem _, bot_le⟩

/-- Each subgroup of a commutative affine group is completely reducible. -/
theorem isGCompletelyReducible_of_isCocomm [Coalgebra.IsCocomm k H]
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) : IsGCompletelyReducible Γ :=
  fun l _ ↦ ⟨1, one_mem _, by rw [levi_eq_top (A := k) (l := l.conjCocharacter 1)]; exact le_top⟩

/-- A conjugate of a completely reducible subgroup is completely reducible. -/
theorem IsGCompletelyReducible.map_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsGCompletelyReducible Γ) (g : WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Γ.map (MulAut.conj g).toMonoidHom) := by
  intro l hl
  obtain ⟨p, hp, hΓ⟩ := h (l.conjCocharacter g⁻¹) fun x hx ↦ by
    rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      hl (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
  rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv] at hp
  refine ⟨g * p * g⁻¹, hp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hΓ hx
  rw [conjCocharacter_conjCocharacter, mem_levi_conjCocharacter_iff_inv_mul_mul_mem] at hx'
  rw [mem_levi_conjCocharacter_iff_inv_mul_mul_mem]
  convert hx' using 1
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- *Complete reducibility is invariant under conjugation.* -/
@[simp]
theorem isGCompletelyReducible_map_conj_iff (Γ : Subgroup (WithConv (H →ₐ[k] k)))
    (g : WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) ↔
      IsGCompletelyReducible Γ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  have h' := h.map_conj g⁻¹
  rw [Subgroup.map_conj_map_conj, inv_mul_cancel, map_one] at h'
  -- The automorphism `1` is the identity map by definition.
  have h1 : Γ.map (1 : MulAut (WithConv (H →ₐ[k] k))).toMonoidHom = Γ := Subgroup.map_id Γ
  rwa [h1] at h'

/-- *The criterion by limits.* A subgroup {lean}`Γ` is completely reducible exactly when, for each
$`P(\lambda)` that contains {lean}`Γ`, the limit map agrees on {lean}`Γ` with conjugation by a point
of $`P(\lambda)`. -/
theorem isGCompletelyReducible_iff_exists_limit_eq_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k) (hΓ : Γ ≤ parabolic k l),
      ∃ q ∈ parabolic k l, ∀ x (hx : x ∈ Γ), limit k l ⟨x, hΓ hx⟩ = q * x * q⁻¹ :=
  forall₂_congr fun l hΓ ↦ by
    simpa only [SetLike.coe_subset_coe, SetLike.mem_coe] using
      exists_subset_levi_conjCocharacter_iff (l := l) (S := Γ) (SetLike.coe_subset_coe.mpr hΓ)

/-- The subgroup generated by a family {lean}`x` is completely reducible exactly when, for each
$`P(\lambda)` that contains the family, the family of the limits is a conjugate of {lean}`x` by a
point of $`P(\lambda)`. -/
theorem isGCompletelyReducible_closure_range_iff {ι : Type*} (x : ι → WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Subgroup.closure (Set.range x)) ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (hx : ∀ i, x i ∈ parabolic k l),
        ∃ q ∈ parabolic k l, ∀ i, limit k l ⟨x i, hx i⟩ = q * x i * q⁻¹ := by
  simp only [isGCompletelyReducible_iff, Subgroup.closure_le]
  refine forall_congr' fun l ↦ ⟨fun h hx ↦ ?_, fun h hS ↦ ?_⟩
  · have hS : Set.range x ⊆ parabolic k l := Set.range_subset_iff.mpr hx
    obtain ⟨q, hq, hlim⟩ := (exists_subset_levi_conjCocharacter_iff hS).mp (h hS)
    exact ⟨q, hq, fun i ↦ hlim _ ⟨i, rfl⟩⟩
  · obtain ⟨q, hq, hlim⟩ := h fun i ↦ hS ⟨i, rfl⟩
    exact (exists_subset_levi_conjCocharacter_iff hS).mpr
      ⟨q, hq, by rintro _ ⟨i, rfl⟩; exact hlim i⟩

end Subgroup
