/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
import scripts.DocRoles

set_option doc.verso true

/-!
# Decomposing a double coset into right cosets

A double coset $`HgK` is a union of right cosets $`Hx`. Mathlib's
{name (full := DoubleCoset.doubleCoset_union_rightCoset)}`doubleCoset_union_rightCoset` writes it as
the union of the cosets $`H(gk)` over all $`k \in K`, with repetitions. This file gives the
criterion used to certify an explicit family of representatives $`x(i)` for these cosets:

* the cosets $`H x(i)` make up $`HgK` when every $`x(i)` lies in $`HgK` and every $`gk`, $`k \in K`,
  factors as $`d x(i)` with $`d \in H` for some $`i`
  ({forward}`DoubleCoset.doubleCoset_eq_iUnion_rightCosets_of_forall_exists`);
* the cosets $`H x(i)` are pairwise disjoint when $`x i (x j)^{-1} \in H` forces $`i = j`
  ({forward}`Subgroup.pairwise_disjoint_rightCoset`).

Both conditions are checked on elements, so a concrete family of matrices can be verified entry by
entry. Right cosets are the ones that index Hecke operators acting on the right,
$`\varphi \mapsto \sum_i \varphi \mid x_i` for $`HgH = \bigsqcup_i H x_i`; the left-coset
decomposition is
{name (scope := "TauCeti.GroupTheory.DoubleCoset.Basic")}`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`.
-/

public section

open Function MulOpposite
open scoped Pointwise

variable {G ι : Type*} [Group G]

namespace DoubleCoset

/-- *A right-coset decomposition criterion.* Suppose every product $`a \cdot g` with
$`g \in \Gamma_2` factors as $`d \cdot \operatorname{rep}(i)` with $`d \in \Gamma_1`, and every
$`\operatorname{rep}(i)` lies in the double coset $`\Gamma_1 a \Gamma_2`. Then the double coset
$`\Gamma_1 a \Gamma_2` is the union of the right cosets $`\Gamma_1 \cdot \operatorname{rep}(i)`.

This criterion proves coverage only; that the cosets are distinct is a separate property,
{forward}`Subgroup.pairwise_disjoint_rightCoset`. -/
lemma doubleCoset_eq_iUnion_rightCosets_of_forall_exists (Γ₁ Γ₂ : Subgroup G)
    (a : G) (rep : ι → G)
    (hforward : ∀ g : G, g ∈ Γ₂ → ∃ (i : ι) (d : G), d ∈ Γ₁ ∧ a * g = d * rep i)
    (hreverse : ∀ i : ι, rep i ∈ doubleCoset a Γ₁ Γ₂) :
    doubleCoset a Γ₁ Γ₂ = ⋃ i : ι, op (rep i) • (Γ₁ : Set G) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun i x hx ↦ ?_)
  · obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨i, d, hd, heq⟩ := hforward g₂ hg₂
    refine Set.mem_iUnion.mpr ⟨i, (mem_rightCoset_iff _).mpr ?_⟩
    have hx' : g₁ * a * g₂ * (rep i)⁻¹ = g₁ * d := by
      rw [mul_assoc g₁, heq, mul_assoc, mul_inv_cancel_right]
    rw [hx']
    exact Γ₁.mul_mem hg₁ hd
  · obtain ⟨b, hb, c, hc, hbc⟩ := mem_doubleCoset.mp (hreverse i)
    refine mem_doubleCoset.mpr ⟨x * (rep i)⁻¹ * b, Γ₁.mul_mem ((mem_rightCoset_iff _).mp hx) hb,
      c, hc, ?_⟩
    simp [hbc, mul_assoc]

end DoubleCoset

namespace Subgroup

/-- *Distinct right cosets.* If $`x i (x j)^{-1} \in H` only for $`i = j`, the right cosets
$`H x(i)` are pairwise disjoint. -/
theorem pairwise_disjoint_rightCoset (H : Subgroup G) {x : ι → G}
    (hx : ∀ i j, x i * (x j)⁻¹ ∈ H → i = j) :
    Pairwise (Disjoint on fun i ↦ op (x i) • (H : Set G)) := by
  refine fun i j hij ↦ Set.disjoint_left.mpr fun y hi hj ↦ hij (hx i j ?_)
  rw [mem_rightCoset_iff] at hi hj
  simpa [mul_assoc] using H.mul_mem (H.inv_mem hi) hj

end Subgroup
