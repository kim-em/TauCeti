/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finsupp.SMulWithZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Decompositions into multiples of fixed exponents

For finitely many nonzero exponents $`e_k`, finitely supported functions from $`\sigma` to
$`\mathbb{N}`, the decompositions $`t = \sum_k m_k e_k` with natural numbers $`m_k` correspond, by
$`m \mapsto (m_k e_k)_k`, to the elements of the finitely supported antidiagonal of $`t` whose
$`k`-th entry is a multiple of $`e_k`. Such decompositions are counted by the coefficients of the
inverse of $`\prod_k (1 - X^{e_k})`.

## Main results

* {forward}`Finset.natCard_eq_card_filter_finsuppAntidiag`: the number of decompositions
  $`t = \sum_k m_k e_k` is the number of elements of
  $`\operatorname{finsuppAntidiag}(\operatorname{univ}, t)` whose entries are multiples of the
  $`e_k`.
-/

public section

namespace Finset

/-- *Decompositions into multiples*: for nonzero exponents $`e_k`, the decompositions
$`t = \sum_k m_k e_k` match the families of multiples of the $`e_k` summing to {lean}`t`, by
$`m \mapsto (m_k e_k)_k`. -/
theorem natCard_eq_card_filter_finsuppAntidiag {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] {e : ι → σ →₀ ℕ} (he : ∀ k, e k ≠ 0) (t : σ →₀ ℕ) :
    Nat.card {m : ι → ℕ // ∑ k, m k • e k = t} =
      #{l ∈ univ.finsuppAntidiag t | ∀ k, l k ∈ AddSubmonoid.multiples (e k)} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun m => ⟨Finsupp.equivFunOnFinite.symm fun k => m.val k • e k,
      by simp [mem_finsuppAntidiag, m.property, AddSubmonoid.mem_multiples_iff]⟩)
    ⟨fun m m' h => ?_, fun l => ?_⟩
  · ext k
    have := congrArg (fun l : ι →₀ σ →₀ ℕ => l k) (congrArg Subtype.val h)
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp (he k)
    have hks := DFunLike.congr_fun this s
    simp only [Finsupp.coe_equivFunOnFinite_symm, smul_apply, smul_eq_mul] at hks
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs) hks
  · obtain ⟨l, hl⟩ := l
    simp only [mem_filter, mem_finsuppAntidiag, AddSubmonoid.mem_multiples_iff] at hl
    choose m hm using hl.2
    refine ⟨⟨m, ?_⟩, ?_⟩
    · rw [← hl.1.1]
      simp [hm]
    · ext k : 2
      simp [hm]

end Finset
