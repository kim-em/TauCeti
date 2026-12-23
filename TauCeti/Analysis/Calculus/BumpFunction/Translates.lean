/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactly supported functions as finite combinations of translates

Let $`\eta` be a nonzero function on a real normed space $`E` and $`\chi` a compactly supported one,
both of class $`C^n`. Then $`\chi` is a finite combination of translates of $`\eta` with compactly
supported $`C^n` coefficients:

$`\chi z = \sum_{a \in s} g_a(z) \eta(z - a)`

({forward (full := TauCeti.exists_finset_forall_eq_sum_mul_comp_sub)}`exists_finset_forall_eq_sum_mul_comp_sub`).
The sets $`\{z \mid \eta(z - a) \ne 0\}` are open and cover $`E`, so finitely many of them cover the
support of $`\chi`; with $`\Phi = \sum_{a \in s} \eta(\cdot - a)^2`, which is positive on that
support, the coefficients are $`g_a = \chi \eta(\cdot - a) / \Phi`.

This is how a norm localized by one cutoff is bounded by norms localized by another: a quantity
built from $`\chi(\cdot - x) f` is the finite sum of the quantities built from
$`g_a(\cdot - x) \eta(\cdot - x - a) f`, and each multiplier $`g_a(\cdot - x)` is a translate of one
fixed compactly supported function, so its size does not depend on $`x`.

Such quantities read a function placed at scale $`h` about a centre $`x`,
$`y \mapsto g (h^{-1} \cdot (y - x))`. This keeps the class $`C^n`
({forward}`ContDiff.comp_inv_smul_sub`) and, for $`h \ne 0`, compact support
({forward}`HasCompactSupport.comp_inv_smul_sub`).
-/

public section

open Set Function

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

/-- A function of class $`C^n` placed at scale {lean}`h` about a centre {lean}`x`,
$`y \mapsto g (h^{-1} \cdot (y - x))`, is of class $`C^n`. -/
theorem _root_.ContDiff.comp_inv_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ n g) (h : ℝ) (x : E) :
    ContDiff ℝ n fun y ↦ g (h⁻¹ • (y - x)) :=
  hg.comp ((contDiff_id.sub contDiff_const).const_smul h⁻¹)

/-- A compactly supported function placed at a nonzero scale {lean}`h` about a centre {lean}`x`,
$`y \mapsto g (h^{-1} \cdot (y - x))`, is compactly supported. -/
theorem _root_.HasCompactSupport.comp_inv_smul_sub {F : Type*} [Zero F] {g : E → F}
    (hg : HasCompactSupport g) {h : ℝ} (hh : h ≠ 0) (x : E) :
    HasCompactSupport fun y ↦ g (h⁻¹ • (y - x)) :=
  (hg.comp_smul (inv_ne_zero hh)).comp_homeomorph (Homeomorph.subRight x)

/-- *A compactly supported function is a finite combination of translates of any nonzero function.*
If {lean}`η` and {lean}`χ` are of class $`C^n`, $`\eta \ne 0` and {lean}`χ` has compact support,
there are a finite set $`s` of translations and compactly supported $`C^n` coefficients $`g(a)`,
$`a \in s`, with $`\chi(z) = \sum_{a \in s} g(a)(z) \cdot \eta(z - a)` for every $`z`. -/
theorem exists_finset_forall_eq_sum_mul_comp_sub {η χ : E → ℝ} (hη : ContDiff ℝ n η)
    (hη0 : η ≠ 0) (hχ : ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ (s : Finset E) (g : E → E → ℝ), (∀ a ∈ s, ContDiff ℝ n (g a) ∧ HasCompactSupport (g a)) ∧
      ∀ z, χ z = ∑ a ∈ s, g a z * η (z - a) := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hη0
  have hηa (a : E) : ContDiff ℝ n fun z ↦ η (z - a) := hη.comp (contDiff_id.sub contDiff_const)
  -- Finitely many of the open sets `{z | η (z - a) ≠ 0}` cover the support of `χ`.
  obtain ⟨s, hs⟩ := hc.isCompact.elim_finite_subcover (fun a ↦ {z | η (z - a) ≠ 0})
    (fun a ↦ isOpen_compl_singleton.preimage (hηa a).continuous)
    fun z _ ↦ mem_iUnion.2 ⟨z - z₀, by simpa using hz₀⟩
  set Φ : E → ℝ := fun z ↦ ∑ a ∈ s, η (z - a) ^ 2
  have hΦ : ContDiff ℝ n Φ := ContDiff.sum fun a _ ↦ (hηa a).pow 2
  have hΦpos {z} (hz : z ∈ tsupport χ) : Φ z ≠ 0 := by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hs hz)
    exact (Finset.sum_pos' (fun b _ ↦ sq_nonneg (η (z - b))) ⟨a, ha, sq_pos_of_ne_zero hza⟩).ne'
  refine ⟨s, fun a z ↦ χ z * (η (z - a) / Φ z), fun a _ ↦ ⟨?_, hc.mul_right⟩, fun z ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.mul ((hηa a).contDiffAt.div hΦ.contDiffAt (hΦpos hz))
    -- Off the support of `χ` the coefficient vanishes near `z`.
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  · have hsum : ∑ a ∈ s, χ z * (η (z - a) / Φ z) * η (z - a) = χ z / Φ z * Φ z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum]
    by_cases hΦz : Φ z = 0
    · rw [image_eq_zero_of_notMem_tsupport fun hz ↦ hΦpos hz hΦz, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ hΦz]

end TauCeti
