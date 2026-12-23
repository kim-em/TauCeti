/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThetaLine.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic sections of the level-$`k` theta line

Fix $`k : \mathbb{N}`, $`\tau : \mathbb{C}`, and real characteristics $`\alpha, \beta`. The
submodule {forward_lean}`TauCeti.thetaSections k τ α β` consists of all entire functions
$`s : \mathbb{C} \to \mathbb{C}` satisfying the two automorphy laws
$`s(z + 1) = e^{2\pi i\alpha} s(z)` and
$`s(z + \tau) = e^{2\pi i\beta - \pi i k\tau - 2\pi i k z} s(z)` for all $`z : \mathbb{C}`. When
$`\operatorname{Im}(\tau) > 0`, $`\mathbb{Z} + \tau\mathbb{Z}` is a lattice in $`\mathbb{C}` and
these functions are the holomorphic sections, pulled back to the universal cover $`\mathbb{C}`, of
the degree-$`k` theta line on the complex torus $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`.

## Main definitions

* {forward_lean}`TauCeti.thetaSections k τ α β`: the submodule of entire functions satisfying the
  two automorphy laws.

## Main results

* {forward}`TauCeti.mem_thetaSections_iff`: membership criterion in
  {forward (full := TauCeti.thetaSections)}`thetaSections`.
* {forward}`TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections` and
  {forward}`TauCeti.mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul`:
  bridging {forward (full := TauCeti.thetaSections)}`thetaSections` with full
  $`\mathbb{Z}^2`-automorphy via {forward_lean (ns := TauCeti)}`thetaFactor`.
* {forward}`TauCeti.thetaSections_add_intCast_left`,
  {forward}`TauCeti.thetaSections_add_intCast_right`, {forward}`TauCeti.thetaSections_add_intCast`,
  and {forward}`TauCeti.mul_mem_thetaSections`: integer characteristic invariance and level-additive
  multiplication of theta sections.
* {forward}`TauCeti.prod_comp_add_mem_thetaSections`: a finite product of translated theta sections
  is a theta section when the translations, weighted by the levels, add up to zero.

## References

* David Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983,
  Chapter I, §§1–4.
* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 2 and Chapter 3.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- For $`k : \mathbb{N}`, $`\tau : \mathbb{C}`, and real characteristics $`\alpha, \beta`, the
complex vector space of entire functions $`s : \mathbb{C} \to \mathbb{C}` satisfying
$`s(z + 1) = e^{2\pi i\alpha} s(z)` and
$`s(z + \tau) = e^{2\pi i\beta - \pi i k\tau - 2\pi i k z} s(z)` for all $`z : \mathbb{C}`. When
{lean}`τ.im > 0`, these are the holomorphic sections of the level-{lean}`k` theta line on the
complex torus $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`, pulled back to the universal cover
$`\mathbb{C}`. -/
def thetaSections (k : ℕ) (τ : ℂ) (α β : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {s | Differentiable ℂ s ∧ (∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) ∧
    ∀ z, s (z + τ) = cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) * s z}
  add_mem' := by
    rintro f g ⟨hf, hf1, hfτ⟩ ⟨hg, hg1, hgτ⟩
    exact ⟨hf.add hg, fun z ↦ by simp [hf1, hg1, mul_add], fun z ↦ by simp [hfτ, hgτ, mul_add]⟩
  zero_mem' := ⟨differentiable_const 0, fun z ↦ by simp, fun z ↦ by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf1, hfτ⟩
    exact ⟨hf.const_smul c, fun z ↦ by simp [hf1]; ring, fun z ↦ by simp [hfτ]; ring⟩

variable {k : ℕ} {τ : ℂ} {α β : ℝ} {s : ℂ → ℂ}

/-- Membership in {lean}`thetaSections k τ α β`: being entire with the two automorphy laws. -/
theorem mem_thetaSections_iff : s ∈ thetaSections k τ α β ↔ Differentiable ℂ s ∧
    (∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) ∧
    ∀ z, s (z + τ) = cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) * s z :=
  Iff.rfl

/-- Full $`\mathbb{Z}^2`-automorphy law for a holomorphic theta section under any translation
$`z \mapsto z + m + n \cdot \tau`. -/
theorem add_eq_thetaFactor_mul_of_mem_thetaSections
    (hs : s ∈ thetaSections k τ α β) (m n : ℤ) (z : ℂ) :
    s (z + m + n * τ) = thetaFactor k τ α β m n z * s z := by
  rcases mem_thetaSections_iff.mp hs with ⟨_, h1, hτ⟩
  exact forall_add_eq_thetaFactor_mul_iff.mpr ⟨h1, by simpa only [Int.cast_natCast] using hτ⟩ m n z

/-- Membership in {name}`thetaSections` is equivalent to being entire and satisfying the full
$`\mathbb{Z}^2`-automorphy law with factor {name}`thetaFactor`. -/
theorem mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul :
    s ∈ thetaSections k τ α β ↔
      Differentiable ℂ s ∧
        ∀ m n : ℤ, ∀ z : ℂ, s (z + m + n * τ) = thetaFactor k τ α β m n z * s z := by
  rw [mem_thetaSections_iff, forall_add_eq_thetaFactor_mul_iff]
  simp only [Int.cast_natCast]

/-- Shifting the first characteristic {lean}`α` by an integer does not change the space of theta
sections. -/
@[simp]
theorem thetaSections_add_intCast_left (k : ℕ) (τ : ℂ) (α β : ℝ) (a : ℤ) :
    thetaSections k τ (α + a) β = thetaSections k τ α β := by
  ext s
  have hα : cexp (2 * π * I * (α + a : ℝ)) = cexp (2 * π * I * α) := by
    simpa only [thetaFactor_one_zero] using thetaFactor_add_intCast_left k τ α β a 1 0 0
  simp only [mem_thetaSections_iff, hα]

/-- Shifting the second characteristic {lean}`β` by an integer does not change the space of theta
sections. -/
@[simp]
theorem thetaSections_add_intCast_right (k : ℕ) (τ : ℂ) (α β : ℝ) (b : ℤ) :
    thetaSections k τ α (β + b) = thetaSections k τ α β := by
  ext s
  have hβ : ∀ z : ℂ,
      cexp (2 * π * I * (β + b : ℝ) - π * I * k * τ - 2 * π * I * k * z) =
        cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) := fun z => by
    simpa only [thetaFactor_zero_one, Int.cast_natCast] using
      thetaFactor_add_intCast_right k τ α β b 0 1 z
  simp only [mem_thetaSections_iff, hβ]

/-- Shifting the characteristics $`(\alpha, \beta)` by integers does not change the space of theta
sections. -/
theorem thetaSections_add_intCast (k : ℕ) (τ : ℂ) (α β : ℝ) (a b : ℤ) :
    thetaSections k τ (α + a) (β + b) = thetaSections k τ α β := by
  rw [thetaSections_add_intCast_left, thetaSections_add_intCast_right]

/-- Pointwise multiplication of theta sections adds levels and characteristics. -/
theorem mul_mem_thetaSections {k₁ k₂ : ℕ} {τ : ℂ} {α₁ β₁ α₂ β₂ : ℝ} {s₁ s₂ : ℂ → ℂ}
    (hs₁ : s₁ ∈ thetaSections k₁ τ α₁ β₁) (hs₂ : s₂ ∈ thetaSections k₂ τ α₂ β₂) :
    (fun z => s₁ z * s₂ z) ∈ thetaSections (k₁ + k₂) τ (α₁ + α₂) (β₁ + β₂) := by
  rcases mem_thetaSections_iff.mp hs₁ with ⟨hd₁, h1₁, hτ₁⟩
  rcases mem_thetaSections_iff.mp hs₂ with ⟨hd₂, h1₂, hτ₂⟩
  refine mem_thetaSections_iff.mpr ⟨hd₁.mul hd₂, fun z => ?_, fun z => ?_⟩
  · rw [h1₁, h1₂]
    have hmul := thetaFactor_mul_thetaFactor (k := k₁) (τ := τ) (α := α₁) (β := β₁)
      k₂ α₂ β₂ 1 0 z
    simp only [thetaFactor_one_zero] at hmul
    rw [mul_mul_mul_comm, hmul]
  · rw [hτ₁, hτ₂]
    have hmul := thetaFactor_mul_thetaFactor (k := k₁) (τ := τ) (α := α₁) (β := β₁)
      k₂ α₂ β₂ 0 1 z
    simp only [thetaFactor_zero_one, Int.cast_add, Int.cast_natCast, Nat.cast_add] at hmul ⊢
    rw [mul_mul_mul_comm, hmul]

/-- *Product rule.* Let $`f_i`, $`i \in S`, be theta sections of levels $`k_i` and characteristics
$`(\alpha_i, \beta_i)`, and let the translations $`c_i` satisfy $`\sum_i k_i c_i = 0`. Then
$`z \mapsto \prod_i f_i(z + c_i)` is a theta section of level $`\sum_i k_i` and characteristics
$`(\sum_i \alpha_i, \sum_i \beta_i)`. -/
theorem prod_comp_add_mem_thetaSections {ι : Type*} {S : Finset ι} {k : ι → ℕ} {τ : ℂ}
    {α β : ι → ℝ} {c : ι → ℂ} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ S, f i ∈ thetaSections (k i) τ (α i) (β i)) (hc : ∑ i ∈ S, k i * c i = 0) :
    (fun z ↦ ∏ i ∈ S, f i (z + c i)) ∈
      thetaSections (∑ i ∈ S, k i) τ (∑ i ∈ S, α i) (∑ i ∈ S, β i) := by
  simp only [mem_thetaSections_iff] at hf
  refine mem_thetaSections_iff.2 ⟨?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact Differentiable.fun_finsetProd fun i hi ↦
      (hf i hi).1.comp (differentiable_id.add_const (c i))
  · rw [Finset.prod_congr rfl fun i hi ↦ by rw [add_right_comm, (hf i hi).2.1],
      Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ofReal_sum]
  · rw [Finset.prod_congr rfl fun i hi ↦ by rw [add_right_comm, (hf i hi).2.2],
      Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    have h : ∑ i ∈ S, 2 * π * I * k i * (z + c i) =
        2 * π * I * (∑ i ∈ S, (k i : ℂ)) * z + 2 * π * I * ∑ i ∈ S, k i * c i := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h, hc, ofReal_sum, Nat.cast_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_zero, add_zero]

end TauCeti
