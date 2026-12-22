/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Order.KrullDimension
public import Mathlib.SetTheory.Cardinal.ENat
public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Chains of convex subgroups and the rank over $`\mathbb{Z}`

Let $`\Gamma` be a linearly ordered commutative group. Its rank over $`\mathbb{Z}`,
$`\operatorname{rank}_{\mathbb{Z}}(\operatorname{Additive}(\Gamma))`, is the rational rank
$`\dim_{\mathbb{Q}} (\mathbb{Q} \otimes \Gamma)`. This file shows that the Krull dimension of the
chain of convex subgroups of $`\Gamma` is at most this rank. For the value group of a valuation,
whose convex subgroups correspond to the coarsenings of the valuation, this is the inequality
_height ≤ rational rank_. The inequality can be strict: the subgroup
$`\mathbb{Z} + \mathbb{Z}\sqrt{2}` of $`\mathbb{R}` has rank two but only the two convex subgroups
$`\bot` and $`\top`.

The reason is that a convex subgroup $`H` is _saturated_: if a nonzero power $`g^n` lies in $`H`
then so does $`g`, because $`|g| \le |g^n|` ({name}`TauCeti.ConvexSubgroup.mem_of_zpow_mem`). Hence,
given a strictly increasing chain $`H_0 < H_1 < \cdots < H_n` of convex subgroups and elements
$`g_i \in H_{i+1} \setminus H_i`, the $`g_i` are independent over $`\mathbb{Z}`: in a relation
$`\prod_i g_i^{c_i} = 1` whose last nonzero exponent is $`c_j`, the power $`g_j^{c_j}` lies in
$`H_j`, so $`g_j \in H_j`, a contradiction.

## Main results

* {forward}`TauCeti.ConvexSubgroup.linearIndependent_of_mem_of_notMem`: elements chosen from the
  successive differences of a chain of convex subgroups are linearly independent over $`\mathbb{Z}`.
* {forward}`TauCeti.ConvexSubgroup.natCast_le_rank_of_strictMono`: a strictly increasing chain of
  $`n + 1` convex subgroups forces rank at least $`n`.
* {forward}`TauCeti.ConvexSubgroup.krullDim_le_rank`: the Krull dimension of the convex subgroups is
  at most the rank over $`\mathbb{Z}`.

## References

* C. Huneke and I. Swanson, _Integral Closure of Ideals, Rings, and Modules_, London Mathematical
  Society Lecture Note Series 336, Cambridge University Press, 2006, Proposition 6.6.4.
-/

public section

open Cardinal

namespace TauCeti.ConvexSubgroup

variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]

/-- *Independence along a chain of convex subgroups.* Let $`H_0 \le H_1 \le \cdots \le H_n` be
convex subgroups and $`g_0, \ldots, g_{n-1}` elements with $`g_i \in H_{i+1}` and $`g_i \notin H_i`.
Then the $`g_i` are linearly independent over $`\mathbb{Z}` in {lean}`Additive Γ`. -/
theorem linearIndependent_of_mem_of_notMem {n : ℕ} {H : Fin (n + 1) → ConvexSubgroup Γ}
    (hH : Monotone H) {g : Fin n → Additive Γ} (hmem : ∀ i, (g i).toMul ∈ H i.succ)
    (hnotMem : ∀ i, (g i).toMul ∉ H i.castSucc) : LinearIndependent ℤ g := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [← Fin.snoc_init_self g]
    refine .finSnoc' _ _ (ih (H := H ∘ Fin.castSucc) (hH.comp Fin.strictMono_castSucc.monotone)
      (fun i ↦ hmem i.castSucc) fun i ↦ hnotMem i.castSucc) fun c y hy hcy ↦ ?_
    -- The span of the first `n` elements lies in `Hₙ`.
    have hspan : ∀ z ∈ Submodule.span ℤ (Set.range (Fin.init g)),
        z.toMul ∈ H (Fin.last n).castSucc := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp [one_mem]) (fun a b _ _ ha hb ↦ ?_)
        (fun c a _ ha ↦ ?_) hz
      · rintro _ ⟨i, rfl⟩
        exact hH (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ)) (hmem i.castSucc)
      · simpa using mul_mem ha hb
      · simpa using zpow_mem ha c
    by_contra hc
    refine hnotMem (Fin.last n) (mem_of_zpow_mem (n := c) ?_ hc)
    have hneg : (c • g (Fin.last n)).toMul = (-y).toMul := by rw [eq_neg_of_add_eq_zero_left hcy]
    rw [toMul_zsmul] at hneg
    rw [hneg, toMul_neg]
    exact inv_mem (hspan y hy)

/-- *A chain of convex subgroups bounds the rank from below.* If {lean}`Γ` has a strictly increasing
chain $`H_0 < H_1 < \cdots < H_n` of convex subgroups, then {lean}`Γ` has rank at least {lean}`n`
over $`\mathbb{Z}`. -/
theorem natCast_le_rank_of_strictMono {n : ℕ} (H : Fin (n + 1) → ConvexSubgroup Γ)
    (hH : StrictMono H) : (n : Cardinal) ≤ Module.rank ℤ (Additive Γ) := by
  have h (i : Fin n) : ∃ g : Γ, g ∈ H i.succ ∧ g ∉ H i.castSucc :=
    exists_mem_notMem_of_lt (hH (Fin.castSucc_lt_succ (i := i)))
  choose g hmem hnotMem using h
  simpa using (linearIndependent_of_mem_of_notMem hH.monotone
    (g := fun i ↦ Additive.ofMul (g i)) hmem hnotMem).cardinal_lift_le_rank

/-- *The Krull dimension of the convex subgroups is at most the rank over $`\mathbb{Z}`.* For the
value group of a valuation this is the inequality _height ≤ rational rank_. -/
theorem krullDim_le_rank :
    Order.krullDim (ConvexSubgroup Γ) ≤ (Module.rank ℤ (Additive Γ)).toENat := by
  refine iSup_le fun p ↦ WithBot.coe_le_coe.mpr ?_
  simpa using Cardinal.toENat.monotone' (natCast_le_rank_of_strictMono p p.strictMono)

end TauCeti.ConvexSubgroup
