/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Algebra.Group.Submonoid.Torsion
import TauCeti.GroupTheory.GroupAction.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility of subgroup indices by orders of torsion elements

If a subgroup $`K \le G` meets every conjugate of a subgroup $`H \le G` trivially, then $`K` acts
freely on the coset space $`G / H` by left multiplication, so {forward_lean}`Nat.card K` divides
{name}`Subgroup.index` of $`H` without any finiteness hypothesis on {name}`Subgroup.index` of $`H`
($`0` is divisible by every natural number). In particular, if $`H` contains no nontrivial element
of finite order (for instance when $`H` is torsion-free), the order of every torsion element of $`G`
divides {name}`Subgroup.index` of $`H`.

## Main results

* {forward}`Subgroup.natCard_dvd_index_of_forall_conj_mem_eq_one`: if
  $`g^{-1} \cdot k \cdot g \in H \to k = 1` for all $`g : G` and $`k \in K`, then
  {name}`Nat.card` of $`K` divides {name}`Subgroup.index` of $`H`.
* {forward}`Subgroup.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one`: if $`H` has no nontrivial
  torsion elements, then $`\operatorname{orderOf}(x) \mid \operatorname{index}(H)` for every torsion
  element $`x : G`.
* {forward}`Subgroup.orderOf_dvd_index_of_isMulTorsionFree`: typeclass form for
  {name}`IsMulTorsionFree` of $`H`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- If a subgroup $`K \le G` meets every conjugate of $`H \le G` trivially, then {lean}`K` acts
freely on $`G / H`, so {lean}`Nat.card K` divides {lean}`H.index`. No finiteness assumption on
{lean}`H.index` is required. -/
theorem natCard_dvd_index_of_forall_conj_mem_eq_one (H K : Subgroup G)
    (h : ∀ g : G, ∀ k ∈ K, g⁻¹ * k * g ∈ H → k = 1) :
    Nat.card K ∣ H.index := by
  have hcanc : IsCancelSMul K (G ⧸ H) :=
    { right_cancel' := fun k₁ k₂ q hq => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul,
          QuotientGroup.eq] at hq
        have hk : ((k₁⁻¹ * k₂ : K) : G) = 1 :=
          h g _ (k₁⁻¹ * k₂).property (by simpa [mul_assoc] using hq)
        exact inv_mul_eq_one.mp (Subtype.ext hk) }
  rw [Subgroup.index_eq_card]
  exact MulAction.natCard_dvd_natCard_of_isCancelSMul (G := K) (X := G ⧸ H)

/-- If $`H \le G` contains no nontrivial element of finite order, then the order of every element of
finite order in {lean}`G` divides {lean}`H.index`. -/
theorem orderOf_dvd_index_of_forall_isOfFinOrder_eq_one (H : Subgroup G)
    (hH : ∀ y ∈ H, IsOfFinOrder y → y = 1) {x : G} (hx : IsOfFinOrder x) :
    orderOf x ∣ H.index := by
  have hdvd : Nat.card (zpowers x) ∣ H.index :=
    H.natCard_dvd_index_of_forall_conj_mem_eq_one (zpowers x) fun g k hk hmem => by
      have hk_fin : IsOfFinOrder k := hx.of_mem_zpowers hk
      have hconj : IsConj k (g⁻¹ * k * g) := isConj_iff.mpr ⟨g⁻¹, by simp⟩
      have hconj_one : g⁻¹ * k * g = 1 := hH _ hmem (hconj.isOfFinOrder hk_fin)
      exact isConj_one_left.mp (hconj_one ▸ hconj)
  simpa only [Nat.card_zpowers] using hdvd

/-- If $`H \le G` is torsion-free, then the order of every element of finite order in {lean}`G`
divides {lean}`H.index`. -/
theorem orderOf_dvd_index_of_isMulTorsionFree (H : Subgroup G) [IsMulTorsionFree H]
    {x : G} (hx : IsOfFinOrder x) :
    orderOf x ∣ H.index :=
  H.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one
    (fun _ hy hy_fin => H.toSubmonoid.eq_one_of_isOfFinOrder_mem hy hy_fin) hx

end Subgroup
