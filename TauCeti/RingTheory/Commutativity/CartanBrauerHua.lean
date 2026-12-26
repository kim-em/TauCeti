/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan–Brauer–Hua theorem

Let $`K` be a division subring of a division ring $`D`, given as a {name}`Subfield` of $`D`,
such that $`u \cdot x \cdot u^{-1} \in K` for every unit $`u` of $`D` and every $`x \in K`. The
Cartan–Brauer–Hua theorem says that then $`K = D` or $`K` lies in the center of $`D`.

## Main statements

* {forward}`Subfield.cartan_brauer_hua`: the Cartan–Brauer–Hua theorem.

## References

* I. Kaplansky, _A theorem on division rings_, Canad. J. Math. 3 (1951), 290–292,
  doi:10.4153/CJM-1951-033-7, p. 291: the theorem of Cartan, Brauer and Hua as quoted there.
-/

public section

namespace Subfield

variable {D : Type*} [DivisionRing D] {K : Subfield D}

/-- If a division subring {lean}`K` of {lean}`D` is carried into itself by every inner automorphism
of {lean}`D`, then each element of {lean}`K` commutes with each element of {lean}`D` outside
{lean}`K`. -/
private theorem commute_of_mem_of_notMem
    (hK : ∀ u : Dˣ, ∀ x ∈ K, (u : D) * x * (u⁻¹ : Dˣ) ∈ K) {a b : D} (ha : a ∈ K)
    (hb : b ∉ K) : Commute a b := by
  have hb₀ : b ≠ 0 := fun h => hb (h ▸ K.zero_mem)
  have hb₁ : 1 + b ≠ 0 := fun h => hb (eq_neg_of_add_eq_zero_right h ▸ K.neg_mem K.one_mem)
  -- `a₁ = b a b⁻¹` and `a₂ = (1 + b) a (1 + b)⁻¹` lie in `K`.
  have h₁ : b * a * b⁻¹ ∈ K := by simpa using hK (Units.mk0 b hb₀) a ha
  have h₂ : (1 + b) * a * (1 + b)⁻¹ ∈ K := by simpa using hK (Units.mk0 _ hb₁) a ha
  set a₁ := b * a * b⁻¹ with ha₁
  set a₂ := (1 + b) * a * (1 + b)⁻¹ with ha₂
  have e₁ : a₁ * b = b * a := by rw [ha₁, inv_mul_cancel_right₀ hb₀]
  have e₂ : a₂ + a₂ * b = a + b * a := by
    have : a₂ * (1 + b) = (1 + b) * a := by rw [ha₂, inv_mul_cancel_right₀ hb₁]
    simpa [mul_add, add_mul] using this
  have key : (a₁ - a₂) * b = a₂ - a := by linear_combination (norm := noncomm_ring) e₁ - e₂
  have h₁₂ : a₁ = a₂ := by
    by_contra hne
    apply hb
    rw [← inv_mul_cancel_left₀ (sub_ne_zero.2 hne) b, key]
    exact K.mul_mem (K.inv_mem (K.sub_mem h₁ h₂)) (K.sub_mem h₂ ha)
  -- With `a₁ = a₂`, the identity `key` reads `0 = a₂ - a`, so `a₁ = a`.
  have ha₁a : a₁ = a := by simpa [h₁₂, sub_eq_zero] using key.symm
  rw [ha₁, mul_inv_eq_iff_eq_mul₀ hb₀] at ha₁a
  exact ha₁a.symm

/-- *The Cartan–Brauer–Hua theorem.* A division subring {lean}`K` of a division ring {lean}`D` that
is carried into itself by every inner automorphism $`x \mapsto u \cdot x \cdot u^{-1}` is either all
of {lean}`D` or contained in the center of {lean}`D`. -/
theorem cartan_brauer_hua (K : Subfield D)
    (hK : ∀ u : Dˣ, ∀ x ∈ K, (u : D) * x * (u⁻¹ : Dˣ) ∈ K) :
    K = ⊤ ∨ (K : Set D) ⊆ Subring.center D := by
  refine or_iff_not_imp_left.2 fun htop a ha => Subring.mem_center_iff.2 fun c => ?_
  obtain ⟨b, hb⟩ : ∃ b, b ∉ K := by
    by_contra! h
    exact htop (eq_top_iff.2 fun x _ => h x)
  by_cases hc : c ∈ K
  · -- `b` and `b + c` lie outside `K`, so `a` commutes with both, hence with `c`.
    have hbc : b + c ∉ K := fun h => hb (by simpa using K.sub_mem h hc)
    have := (commute_of_mem_of_notMem hK ha hbc).sub_right (commute_of_mem_of_notMem hK ha hb)
    rw [add_sub_cancel_left] at this
    exact this.eq.symm
  · exact (commute_of_mem_of_notMem hK ha hc).eq.symm

end Subfield
