/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Adjoin.Basic
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational Hodge endomorphisms of an elliptic curve

For $`\tau \in \mathbb{C}` with $`\operatorname{Im} \tau \ne 0`, the rational homology of the
elliptic curve $`E_{\tau} = \mathbb{C} / (\mathbb{Z} + \mathbb{Z}\tau)` is the $`\mathbb{Q}`-span
$`L_{\tau} = \mathbb{Q} + \mathbb{Q}\tau \subseteq \mathbb{C}`, and its rational Hodge endomorphisms
are the multiplications by complex numbers $`\alpha` preserving $`L_{\tau}`. They form a
$`\mathbb{Q}`-subalgebra of $`\mathbb{C}`, {forward_lean}`TauCeti.ellipticHodgeEndomorphisms τ`.

Multiplication by $`\alpha` preserves $`L_{\tau}` exactly when $`\alpha = a + c\tau` and
$`\alpha\tau = b + d\tau` for rational $`a, b, c, d`
({forward}`TauCeti.mem_ellipticHodgeEndomorphisms_iff`); then $`c\tau^2 + (a - d)\tau - b = 0`. So
the algebra is $`\mathbb{Q}` unless $`\tau` satisfies a rational quadratic equation
({forward}`TauCeti.ellipticHodgeEndomorphisms_eq_bot`), and when it does, that is when $`\tau` is
imaginary quadratic, the algebra contains $`\tau`
({forward}`TauCeti.mem_ellipticHodgeEndomorphisms_self_iff`) and is $`\mathbb{Q}(\tau)`
({forward}`TauCeti.ellipticHodgeEndomorphisms_eq_adjoin`).

The declarations take any $`\tau : \mathbb{C}` and describe the left order of
$`\mathbb{Q} + \mathbb{Q}\tau`; it is the algebra of rational Hodge endomorphisms of $`E_{\tau}`
when $`\operatorname{Im} \tau \ne 0`.

## Main declarations

* {forward_lean}`TauCeti.ellipticHodgeEndomorphisms τ`: the $`\mathbb{Q}`-algebra of
  $`\alpha \in \mathbb{C}` with $`\alpha L_{\tau} \subseteq L_{\tau}`, the left order of
  $`L_{\tau}`.
* {forward}`TauCeti.mem_ellipticHodgeEndomorphisms_iff`: $`\alpha = a + c\tau` and
  $`\alpha\tau = b + d\tau`.
* {forward}`TauCeti.quadratic_relation_of_eq_add_mul_of_mul_eq_add_mul`:
  $`c\tau^2 + (a - d)\tau - b = 0`.
* {forward}`TauCeti.ellipticHodgeEndomorphisms_eq_bot`: without a rational quadratic relation the
  algebra is $`\mathbb{Q}`.
* {forward}`TauCeti.mem_ellipticHodgeEndomorphisms_self_iff`: $`\tau` lies in the algebra exactly
  when $`\tau^2 \in L_{\tau}`.
* {forward}`TauCeti.ellipticHodgeEndomorphisms_eq_adjoin`: when $`\tau^2 \in L_{\tau}` the algebra
  is $`\mathbb{Q}(\tau)`.
* {forward}`TauCeti.mem_ellipticHodgeEndomorphisms_of_map_eq_toMatrix_mulLeft`: if multiplication by
  $`\alpha` has a rational matrix in the $`\mathbb{R}`-basis $`(1, \tau)` of $`\mathbb{C}`, then
  $`\alpha` lies in the algebra.
-/

public section

noncomputable section

namespace TauCeti

open Complex

/-- The rational span $`L_{\tau} = \mathbb{Q} + \mathbb{Q}\tau` of $`1` and {lean}`τ` in
$`\mathbb{C}`. -/
abbrev ellipticRationalSpan (τ : ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {1, τ}

theorem mem_ellipticRationalSpan_iff {τ x : ℂ} :
    x ∈ ellipticRationalSpan τ ↔ ∃ a b : ℚ, x = a + b * τ := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by simp [Rat.smul_def]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by simp [Rat.smul_def]⟩

/-- *The rational Hodge endomorphisms of $`E_{\tau}`*: the $`\mathbb{Q}`-subalgebra of the
$`\alpha \in \mathbb{C}` whose multiplication preserves $`L_{\tau} = \mathbb{Q} + \mathbb{Q}\tau`,
that is the left order {name}`Submodule.leftOrder` of $`L_{\tau}`. It is defined for every
$`\tau : \mathbb{C}`; when $`\operatorname{Im} \tau \ne 0` it is the algebra of rational Hodge
endomorphisms of the elliptic curve $`E_{\tau} = \mathbb{C} / (\mathbb{Z} + \mathbb{Z}\tau)`. -/
abbrev ellipticHodgeEndomorphisms (τ : ℂ) : Subalgebra ℚ ℂ :=
  (ellipticRationalSpan τ).leftOrder

/-- *Multiplication by {lean}`α` preserves $`\mathbb{Q} + \mathbb{Q}\tau` exactly when
$`\alpha = a + c\tau` and $`\alpha\tau = b + d\tau`* for rational $`a, b, c, d`. -/
theorem mem_ellipticHodgeEndomorphisms_iff {τ α : ℂ} :
    α ∈ ellipticHodgeEndomorphisms τ ↔
      ∃ a b c d : ℚ, α = a + c * τ ∧ α * τ = b + d * τ := by
  rw [Submodule.mem_leftOrder_iff]
  constructor
  · intro h
    obtain ⟨a, c, hac⟩ := mem_ellipticRationalSpan_iff.mp
      (by simpa using h 1 (Submodule.subset_span (by simp)))
    obtain ⟨b, d, hbd⟩ := mem_ellipticRationalSpan_iff.mp
      (h τ (Submodule.subset_span (by simp)))
    exact ⟨a, b, c, d, hac, hbd⟩
  · rintro ⟨a, b, c, d, hα, hατ⟩ x hx
    obtain ⟨p, q, rfl⟩ := mem_ellipticRationalSpan_iff.mp hx
    rw [mem_ellipticRationalSpan_iff]
    refine ⟨p * a + q * b, p * c + q * d, ?_⟩
    push_cast
    linear_combination (p : ℂ) * hα + (q : ℂ) * hατ

/-- If $`\alpha = a + c\tau` and $`\alpha\tau = b + d\tau` for rational $`a, b, c, d`, then
{lean}`τ` satisfies the rational quadratic relation $`c\tau^2 + (a - d)\tau - b = 0`. -/
theorem quadratic_relation_of_eq_add_mul_of_mul_eq_add_mul {τ α : ℂ} {a b c d : ℚ}
    (hα : α = a + c * τ) (hατ : α * τ = b + d * τ) :
    (c : ℂ) * τ ^ 2 + (a - d) * τ - b = 0 := by
  rw [hα] at hατ
  linear_combination hατ

/-- *Without a rational quadratic relation, the left order of $`\mathbb{Q} + \mathbb{Q}\tau` is
$`\mathbb{Q}`.* If {lean}`τ` satisfies no equation $`c\tau^2 + e\tau + f = 0` with rational
$`c \ne 0`, every $`\alpha` preserving $`\mathbb{Q} + \mathbb{Q}\tau` is rational. -/
theorem ellipticHodgeEndomorphisms_eq_bot {τ : ℂ}
    (hq : ∀ c e f : ℚ, (c : ℂ) * τ ^ 2 + e * τ + f = 0 → c = 0) :
    ellipticHodgeEndomorphisms τ = ⊥ := by
  refine eq_bot_iff.mpr fun α h ↦ ?_
  obtain ⟨a, b, c, d, hα, hατ⟩ := mem_ellipticHodgeEndomorphisms_iff.mp h
  have hc : c = 0 := hq c (a - d) (-b) (by
    push_cast
    linear_combination quadratic_relation_of_eq_add_mul_of_mul_eq_add_mul hα hατ)
  simpa [hα, hc] using Subalgebra.algebraMap_mem (⊥ : Subalgebra ℚ ℂ) a

/-- {lean}`τ` lies in the left order of $`\mathbb{Q} + \mathbb{Q}\tau` exactly when
$`\tau^2 \in \mathbb{Q} + \mathbb{Q}\tau`, that is when {lean}`τ` satisfies a monic rational
quadratic equation. -/
theorem mem_ellipticHodgeEndomorphisms_self_iff {τ : ℂ} :
    τ ∈ ellipticHodgeEndomorphisms τ ↔ ∃ b d : ℚ, τ ^ 2 = b + d * τ := by
  rw [mem_ellipticHodgeEndomorphisms_iff]
  constructor
  · rintro ⟨a, b, c, d, -, h⟩
    exact ⟨b, d, by rw [sq, h]⟩
  · rintro ⟨b, d, h⟩
    exact ⟨0, b, 1, d, by simp, by rw [← sq, h]⟩

/-- *In the quadratic case the left order of $`\mathbb{Q} + \mathbb{Q}\tau` is $`\mathbb{Q}(\tau)`.*
If $`\tau^2 = b + d\tau` for rational $`b, d`, the algebra is generated by {lean}`τ`. -/
theorem ellipticHodgeEndomorphisms_eq_adjoin {τ : ℂ} {b d : ℚ} (h : τ ^ 2 = b + d * τ) :
    ellipticHodgeEndomorphisms τ = Algebra.adjoin ℚ {τ} := by
  refine le_antisymm (fun α hα ↦ ?_) (Algebra.adjoin_le ?_)
  · obtain ⟨a, -, c, -, rfl, -⟩ := mem_ellipticHodgeEndomorphisms_iff.mp hα
    have hτ : τ ∈ Algebra.adjoin ℚ {τ} := Algebra.subset_adjoin rfl
    exact add_mem (algebraMap_mem _ a) (mul_mem (algebraMap_mem _ c) hτ)
  · exact Set.singleton_subset_iff.mpr (mem_ellipticHodgeEndomorphisms_self_iff.mpr ⟨b, d, h⟩)

/-- If multiplication by {lean}`α` has a rational matrix in the $`\mathbb{R}`-basis $`(1, \tau)` of
$`\mathbb{C}`, it preserves $`\mathbb{Q} + \mathbb{Q}\tau`: it is a rational Hodge endomorphism of
$`\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau)`. -/
theorem mem_ellipticHodgeEndomorphisms_of_map_eq_toMatrix_mulLeft
    (b : Module.Basis (Fin 2) ℝ ℂ) {τ α : ℂ} (hb0 : b 0 = 1) (hb1 : b 1 = τ)
    {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    α ∈ ellipticHodgeEndomorphisms τ := by
  have hcol (j : Fin 2) : α * b j = (A 0 j : ℂ) + (A 1 j : ℂ) * τ := by
    have hrepr (i : Fin 2) : b.repr (α * b j) i = (A i j : ℝ) := by
      simpa [LinearMap.toMatrix_apply] using (congrFun (congrFun hA i) j).symm
    conv_lhs => rw [← b.sum_repr (α * b j)]
    rw [Fin.sum_univ_two, hrepr, hrepr, hb0, hb1, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  exact mem_ellipticHodgeEndomorphisms_iff.mpr ⟨A 0 0, A 0 1, A 1 0, A 1 1,
    by simpa [hb0] using hcol 0, by simpa [hb1] using hcol 1⟩

end TauCeti
