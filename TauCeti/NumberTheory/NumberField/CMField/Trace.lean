/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of $`x \cdot \operatorname{conj}(x)` in a CM field

Let $`K` be a CM field with complex conjugation $`x \mapsto \operatorname{conj}(x)` and maximal real
subfield $`K^+`. Every complex embedding $`\varphi` of $`K` satisfies
$`\varphi(\operatorname{conj}(x)) = \operatorname{conj}(\varphi(x))`, so
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` is the sum of the squared
absolute values $`|\varphi(x)|^2` over the complex embeddings of $`K`, and is positive for
$`x \ne 0`: complex conjugation is a positive involution of $`K`, and
$`(x, y) \mapsto \operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(y))` is a positive
definite rational form. Since $`x \cdot \operatorname{conj}(x)` lies in $`K^+` and $`[K : K^+] = 2`,
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(x)) = 2 \operatorname{Tr}_{K^+/\mathbb{Q}}(x \cdot \operatorname{conj}(x))`.
For algebraic integers $`x` and $`y` the traces
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(y))` and
$`\operatorname{Tr}_{K^+/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` are rational integers. The
relative trace $`\operatorname{Tr}_{K/K^+}` is $`x \mapsto x + \operatorname{conj}(x)`.

## Main results

* {forward}`NumberField.IsCMField.trace_mul_star_pos`:
  $`0 < \operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` for $`x \ne 0`.
* {forward}`NumberField.IsCMField.trace_algebraMap_maximalRealSubfield`:
  $`\operatorname{Tr}_{K/\mathbb{Q}}(y) = 2 \operatorname{Tr}_{K^+/\mathbb{Q}}(y)` for $`y \in K^+`.
* {forward}`NumberField.IsCMField.coe_trace_maximalRealSubfield_eq_add_complexConj`: the relative
  trace $`\operatorname{Tr}_{K/K^+}` is $`x \mapsto x + \operatorname{conj}(x)`.
* {forward}`NumberField.IsCMField.exists_intCast_trace_mul_star` and
  {forward}`NumberField.IsCMField.exists_intCast_trace_maximalRealSubfield_mul_star`: integrality of
  the traces for algebraic integers.
-/

public section

namespace NumberField.IsCMField

variable {K : Type*} [Field K]

local notation3 "K⁺" => maximalRealSubfield K

variable [NumberField K] [IsCMField K]

/-- *Complex conjugation of a CM field is a positive involution*:
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` is positive for $`x \ne 0`,
being the sum of the $`|\varphi(x)|^2` over the complex embeddings $`\varphi`. -/
theorem trace_mul_star_pos {x : K} (hx : x ≠ 0) : 0 < Algebra.trace ℚ K (x * star x) := by
  have hσ (σ : K →ₐ[ℚ] ℂ) : σ (x * star x) = ((Complex.normSq (σ x) : ℝ) : ℂ) := by
    rw [map_mul, star_eq_complexConj, ← AlgHom.coe_toRingHom,
      complexEmbedding_complexConj, Complex.mul_conj]
  have h : ((Algebra.trace ℚ K (x * star x) : ℝ) : ℂ) =
      ((∑ σ : K →ₐ[ℚ] ℂ, Complex.normSq (σ x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hσ σ
  rw [← Rat.cast_pos (K := ℝ), Complex.ofReal_injective h]
  have : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  exact Finset.sum_pos (fun σ _ ↦ Complex.normSq_pos.mpr ((map_ne_zero σ).mpr hx))
    Finset.univ_nonempty

/-- $`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` is nonnegative. -/
theorem trace_mul_star_nonneg (x : K) : 0 ≤ Algebra.trace ℚ K (x * star x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (trace_mul_star_pos hx).le

/-- The trace from {lean}`K` of an element of the maximal real subfield $`K^+` is twice its trace
from $`K^+`, since $`[K : K^+] = 2`. -/
theorem trace_algebraMap_maximalRealSubfield (y : K⁺) :
    Algebra.trace ℚ K (algebraMap K⁺ K y) = 2 * Algebra.trace ℚ K⁺ y := by
  rw [TauCeti.Algebra.trace_algebraMap_tower, Algebra.IsQuadraticExtension.finrank_eq_two,
    two_nsmul, two_mul]

/-- The relative trace from {lean}`K` to $`K^+` is $`x \mapsto x + \operatorname{conj}(x)`. -/
theorem coe_trace_maximalRealSubfield_eq_add_complexConj (x : K) :
    ((Algebra.trace K⁺ K x : K⁺) : K) = x + complexConj K x := by
  rw [← Algebra.algebraMap_ofSubsemiring_apply,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K⁺ K (complexConj_ne_one K) x]

/-- $`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` equals
$`2 \operatorname{Tr}_{K^+/\mathbb{Q}}(x \cdot \operatorname{conj}(x))`. -/
theorem trace_mul_star_eq_two_mul_trace_maximalRealSubfield (x : K) :
    Algebra.trace ℚ K (x * star x) =
      2 * Algebra.trace ℚ K⁺ ⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ := by
  rw [← trace_algebraMap_maximalRealSubfield, Algebra.algebraMap_ofSubsemiring_apply]

/-- For algebraic integers {lean}`x` and {lean}`y` of a CM field,
$`\operatorname{Tr}_{K/\mathbb{Q}}(x \cdot \operatorname{conj}(y))` is a rational integer. -/
theorem exists_intCast_trace_mul_star {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    ∃ n : ℤ, Algebra.trace ℚ K (x * star y) = n :=
  ⟨_, (Algebra.coe_trace_int ⟨_, hx.mul hy.star⟩).symm⟩

/-- For an algebraic integer {lean}`x` of a CM field,
$`\operatorname{Tr}_{K^+/\mathbb{Q}}(x \cdot \operatorname{conj}(x))` is a rational integer. -/
theorem exists_intCast_trace_maximalRealSubfield_mul_star {x : K} (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, Algebra.trace ℚ K⁺ ⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ = n := by
  have hy : IsIntegral ℤ (⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ : K⁺) :=
    isIntegral_algebraMap_iff.mp <| by
      rw [Algebra.algebraMap_ofSubsemiring_apply]
      exact hx.mul hx.star
  exact ⟨_, (Algebra.coe_trace_int ⟨_, hy⟩).symm⟩

end NumberField.IsCMField
