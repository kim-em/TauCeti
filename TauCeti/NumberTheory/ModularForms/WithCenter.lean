/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.Modular
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoining the centre to a subgroup of $`\operatorname{SL}(2, \mathbb{Z})`

{name}`Subgroup.withCenter` adjoins the centre of the ambient group. For
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` that centre is $`\{\pm I\}`, by
{name}`Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one`, so the general
characterisation {name}`Subgroup.mem_withCenter_iff` — an element of $`\Gamma\cdot Z(G)` is one of
$`\Gamma` times a central one — sharpens to the concrete reading recorded here:
$`\Gamma\cdot\{\pm I\}` is exactly $`\Gamma` together with its negatives.

This is the form every $`\operatorname{SL}(2, \mathbb{Z})` consumer wants, and it depends on nothing
beyond the general {name (full := Subgroup.withCenter)}`withCenter` API and the description of the
centre of {name (scope := "Mathlib.LinearAlgebra.SpecialLinearGroup")}`SpecialLinearGroup`, so it
sits here rather than inside any one consumer.

The last section records the geometric counterpart: because $`\Gamma\cdot\{\pm I\}` contains both
$`1` and $`-1`, the translates of the open fundamental domain $`\mathcal{D}^o` indexed by the cosets
of $`\Gamma\cdot\{\pm I\}` are pairwise disjoint. This needs no more about $`\Gamma` than the
membership description above, so it sits here too.

## Main results

* {forward}`Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg`: membership in $`\Gamma\cdot\{\pm I\}`
  is being $`\pm` an element of $`\Gamma`.
* {forward}`Subgroup.withCenter_eq_adjoinNegOne`: $`\Gamma\cdot\{\pm I\}` is Mathlib's
  {name}`Subgroup.adjoinNegOne` applied to $`\Gamma`.
* {forward}`Subgroup.inf_withCenter_eq_of_le`: for $`\Gamma' \le \Gamma` with
  $`-I \in \Gamma \to -I \in \Gamma'`, the part of $`\Gamma'\cdot\{\pm I\}` inside $`\Gamma` is
  $`\Gamma'`.
* {forward}`ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter`: the translates of
  $`\mathcal{D}^o` indexed by the cosets of $`\Gamma\cdot\{\pm I\}` are pairwise disjoint.
-/

public section

namespace TauCeti.ModularForm

open Matrix

open scoped MatrixGroups

variable {Γ : Subgroup SL(2, ℤ)}

/-- Membership in $`\Gamma\cdot\{\pm I\}`: its elements are exactly $`\pm` the elements of
{lean}`Γ`. The adjoined centre of $`\operatorname{SL}_2(\mathbb{Z})` is $`\{\pm I\}`, so the
supremum only adds the negatives. -/
@[simp]
theorem _root_.Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg {γ : SL(2, ℤ)} :
    γ ∈ Γ.withCenter ↔ ∃ γ' ∈ Γ, γ = γ' ∨ γ = -γ' := by
  refine ⟨fun hγ ↦ ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_withCenter_iff.mp hγ
    exact ⟨a, ha, by
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hb with rfl | rfl <;>
        simp⟩
  · rintro ⟨γ', hγ', rfl | rfl⟩
    · exact Subgroup.mem_withCenter_iff.mpr ⟨_, hγ', 1, Subgroup.one_mem _, mul_one _⟩
    · exact Subgroup.mem_withCenter_iff.mpr ⟨_, hγ', -1,
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl),
        mul_neg_one _⟩

/-- For $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, adjoining the centre is Mathlib's
{name}`Subgroup.adjoinNegOne`: both add to {lean}`Γ` exactly the negatives of its elements. -/
theorem _root_.Subgroup.withCenter_eq_adjoinNegOne (Γ : Subgroup SL(2, ℤ)) :
    Γ.withCenter = Γ.adjoinNegOne := by
  ext γ
  rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg, Subgroup.mem_adjoinNegOne_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ', hγ', rfl | rfl⟩
    · exact Or.inl hγ'
    · exact Or.inr (by simpa using hγ')
  · rintro (h | h)
    · exact ⟨γ, h, Or.inl rfl⟩
    · exact ⟨-γ, h, Or.inr (neg_neg γ).symm⟩

/-- *Adjoining $`\pm I` to a subgroup adds nothing back inside a larger group that it does not
already contain.* For $`\Gamma' \le \Gamma` with $`-I \in \Gamma \to -I \in \Gamma'`, an element of
{lean}`Γ` lying in $`\Gamma'\cdot\{\pm I\}` lies in {lean}`Γ'` itself: it is $`\pm` an element of
{lean}`Γ'`, and the minus sign can only occur when $`-I` is in {lean}`Γ`, hence in {lean}`Γ'`.

This is what makes the cosets $`\Gamma / \Gamma'` and
$`\Gamma\cdot\{\pm I\} / \Gamma'\cdot\{\pm I\}` match up, so that a sum over the former can be
compared with the Petersson product, which is a sum over cosets of $`\Gamma'\cdot\{\pm I\}`.
-/
theorem _root_.Subgroup.inf_withCenter_eq_of_le {Γ' : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ)
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ') : Γ ⊓ Γ'.withCenter = Γ' := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf hle Γ'.le_withCenter)
  obtain ⟨hx, hx'⟩ := Subgroup.mem_inf.mp hx
  obtain ⟨y, hy, rfl | rfl⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hx'
  · exact hy
  · have h1 : (-1 : SL(2, ℤ)) ∈ Γ := by simpa using Γ.mul_mem hx (Γ.inv_mem (hle hy))
    simpa using Γ'.mul_mem (hneg h1) hy

end TauCeti.ModularForm

namespace ModularGroup

open scoped MatrixGroups Pointwise

/-- *The translates of $`\mathcal{D}^o` indexed by the cosets of $`\Gamma\cdot\{\pm I\}` are
pairwise disjoint.* By {name}`ModularGroup.disjoint_smul_fdo` it suffices that the chosen
representatives of two distinct cosets differ neither by $`1` nor by $`-1`; and both $`1` and $`-1`
lie in $`\Gamma\cdot\{\pm I\}`, so either coincidence would identify the two cosets. -/
theorem pairwise_disjoint_smul_fdo_out_withCenter (Γ : Subgroup SL(2, ℤ)) :
    Pairwise (Function.onFun Disjoint
      fun q : SL(2, ℤ) ⧸ Γ.withCenter ↦ ((q.out)⁻¹ • fdo)) := by
  intro q₁ q₂ hq
  refine disjoint_smul_fdo ?_ ?_ <;> rw [inv_inv] <;> intro h <;> apply hq
  · rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, mul_inv_eq_one.mp h]
  · have hneg : q₁.out = -q₂.out := by
      rw [mul_inv_eq_iff_eq_mul] at h
      simpa using h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, hneg]
    refine QuotientGroup.eq.mpr ?_
    have hcalc : (-q₂.out)⁻¹ * q₂.out = -1 := by rw [← neg_inv, neg_mul, inv_mul_cancel]
    rw [hcalc]
    exact Γ.center_le_withCenter
      (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))

end ModularGroup

end
