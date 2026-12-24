/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Level sets of the complex cosine

The complex cosine is surjective, and it takes each value $`c` at a point $`\theta` with
$`0 \le \operatorname{Re} \theta \le \pi` ({forward}`Complex.exists_cos_eq_re_mem_Icc`). Since
$`\cos x = \cos y` exactly when $`y = 2k\pi \pm x` for some $`k \in \mathbb{Z}`, the solutions
$`\nu` of $`\cos \pi\nu = c` are then $`\pm\nu_0 + 2n`, $`n \in \mathbb{Z}`, with
$`\nu_0 = \theta / \pi` and $`0 \le \operatorname{Re} \nu_0 \le 1`
({forward}`Complex.exists_re_mem_Icc_forall_cos_pi_mul_eq_iff`). The derivative $`-\pi \sin \pi\nu`
of $`\nu \mapsto \cos \pi\nu - c` vanishes exactly at the integers, and its second derivative
$`-\pi^2 \cos \pi\nu` vanishes at none of them, so a solution $`\nu` of $`\cos \pi\nu = c` is a
simple zero of $`\nu \mapsto \cos \pi\nu - c` if $`\nu \notin \mathbb{Z}` and a double zero if
$`\nu \in \mathbb{Z}`.

## Main results

* {forward}`Complex.exists_cos_eq_re_mem_Icc`: every $`c \in \mathbb{C}` is $`\cos \theta` for some
  $`\theta` with $`0 \le \operatorname{Re} \theta \le \pi`.
* {forward}`Complex.exists_re_mem_Icc_forall_cos_pi_mul_eq_iff`: the solutions of $`\cos \pi\nu = c`
  are the numbers $`\pm\nu_0 + 2n`, $`n \in \mathbb{Z}`, for some $`\nu_0` with
  $`0 \le \operatorname{Re} \nu_0 \le 1`.
* {forward}`Complex.analyticOrderAt_cos_pi_mul_sub_of_forall_ne`,
  {forward}`Complex.analyticOrderAt_cos_pi_mul_sub_intCast`: a solution $`\nu` of $`\cos \pi\nu = c`
  is a zero of order $`1` of $`\nu \mapsto \cos \pi\nu - c` if $`\nu` is not an integer, and of
  order $`2` if it is.

## References

The description of the solutions of $`\cos \pi\nu = c` follows B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), the file
DLMF/Mathieu/Properties/FloquetExponents.lean (the source's characterization of the Mathieu
characteristic exponents, its bound on the real part of the principal arccosine of $`w_I` divided by
$`\pi`, its characterization of double characteristic exponents), where $`c = w_I(\pi; a, q)` for
Mathieu's equation and $`\nu_0` is given by a principal arccosine.
-/

public section

open Set
open scoped Real

namespace Complex

/-- Every complex number is the cosine of a number with real part in $`[0, \pi]`. -/
theorem exists_cos_eq_re_mem_Icc (c : ℂ) : ∃ θ : ℂ, cos θ = c ∧ θ.re ∈ Icc 0 π := by
  obtain ⟨z, rfl⟩ := cos_surjective c
  set k : ℤ := round (z.re / (2 * π))
  have hre : (z - k * (2 * π)).re = 2 * π * (z.re / (2 * π) - k) := by
    simp only [sub_re, mul_re, intCast_re, re_ofNat, ofReal_re, intCast_im, im_ofNat, ofReal_im,
      mul_zero, sub_zero, zero_mul]
    field_simp
  have habs : |(z - k * (2 * π)).re| ≤ π := by
    rw [hre, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [abs_sub_round (z.re / (2 * π)), Real.pi_pos]
  obtain ⟨hlo, hhi⟩ := abs_le.1 habs
  rcases le_total 0 (z - k * (2 * π)).re with h | h
  · exact ⟨z - k * (2 * π), cos_sub_int_mul_two_pi z k, h, hhi⟩
  · refine ⟨-(z - k * (2 * π)), by rw [cos_neg, cos_sub_int_mul_two_pi], ?_, ?_⟩ <;>
      simp only [neg_re] <;> linarith

/-- *The level sets of the complex cosine.* For every $`c \in \mathbb{C}` there is $`\nu_0` with
$`0 \le \operatorname{Re} \nu_0 \le 1` such that the solutions of $`\cos \pi\nu = c` are exactly the
numbers $`\nu_0 + 2n` and $`-\nu_0 + 2n` with $`n \in \mathbb{Z}`. -/
theorem exists_re_mem_Icc_forall_cos_pi_mul_eq_iff (c : ℂ) :
    ∃ ν₀ : ℂ, ν₀.re ∈ Icc 0 1 ∧ ∀ ν : ℂ,
      cos (π * ν) = c ↔ ∃ n : ℤ, ν = ν₀ + 2 * n ∨ ν = -ν₀ + 2 * n := by
  obtain ⟨θ, rfl, h0, h1⟩ := exists_cos_eq_re_mem_Icc c
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨θ / π, ⟨?_, ?_⟩, fun ν ↦ ?_⟩
  · rw [div_ofReal_re]
    exact div_nonneg h0 Real.pi_pos.le
  · rw [div_ofReal_re, div_le_one Real.pi_pos]
    exact h1
  · rw [eq_comm, cos_eq_cos_iff]
    refine exists_congr fun n ↦ or_congr ?_ ?_ <;>
      constructor <;> intro h
    · field_simp
      linear_combination h
    · rw [h]
      field_simp
      ring
    · field_simp
      linear_combination h
    · rw [h]
      field_simp
      ring

/-- The derivative of $`\nu \mapsto \cos \pi\nu - c` is $`\nu \mapsto -\pi \sin \pi\nu`. -/
theorem deriv_cos_pi_mul_sub (c : ℂ) :
    deriv (fun z : ℂ ↦ cos (π * z) - c) = fun z ↦ -(π * sin (π * z)) := by
  funext z
  have h := ((hasDerivAt_id' z).const_mul (π : ℂ)).ccos.sub_const c
  rw [h.deriv]
  ring

/-- A solution $`\nu \notin \mathbb{Z}` of $`\cos \pi\nu = c` is a simple zero of
$`\nu \mapsto \cos \pi\nu - c`. -/
theorem analyticOrderAt_cos_pi_mul_sub_of_forall_ne {c ν : ℂ} (hν : cos (π * ν) = c)
    (hne : ∀ n : ℤ, ν ≠ n) : analyticOrderAt (fun z : ℂ ↦ cos (π * z) - c) ν = 1 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop)
    (sub_eq_zero.2 hν) ?_
  rw [deriv_cos_pi_mul_sub, neg_ne_zero]
  refine mul_ne_zero hπ fun hs ↦ ?_
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  exact hne n (mul_left_cancel₀ hπ (hn.trans (mul_comm _ _)))

/-- An integer solution {lean}`n` of $`\cos \pi n = c` is a double zero of
$`\nu \mapsto \cos \pi\nu - c`. -/
theorem analyticOrderAt_cos_pi_mul_sub_intCast {c : ℂ} {n : ℤ} (hn : cos (π * n) = c) :
    analyticOrderAt (fun z : ℂ ↦ cos (π * z) - c) n = 2 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsin : sin (π * n) = 0 := sin_eq_zero_iff.2 ⟨n, mul_comm _ _⟩
  have hcos : cos (π * n) ≠ 0 := fun h ↦ by
    simpa [h, hsin] using sin_sq_add_cos_sq (π * (n : ℂ))
  have hd : deriv (fun z : ℂ ↦ -(π * sin (π * z))) n ≠ 0 := by
    have h : HasDerivAt (fun z : ℂ ↦ -(π * sin (π * z))) (-(π * (cos (π * n) * (π * 1)))) n :=
      (((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)).csin.const_mul (π : ℂ)).neg
    rw [h.deriv]
    simp [hπ, hcos]
  have h1 : analyticOrderAt (deriv fun z : ℂ ↦ cos (π * z) - c) n = 1 := by
    rw [deriv_cos_pi_mul_sub]
    exact AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop)
      (by simp [hsin]) hd
  have h2 := AnalyticAt.analyticOrderAt_deriv_add_one
    (f := fun z : ℂ ↦ cos (π * z) - c) (x := n) (by fun_prop)
  simp only [hn, sub_self, sub_zero, h1] at h2
  rw [← h2]
  norm_num

/-- A solution of $`\cos \pi\nu = c` is a double zero of $`\nu \mapsto \cos \pi\nu - c` exactly when
{lean}`ν` is an integer. -/
theorem analyticOrderAt_cos_pi_mul_sub_eq_two_iff {c ν : ℂ} (hν : cos (π * ν) = c) :
    analyticOrderAt (fun z : ℂ ↦ cos (π * z) - c) ν = 2 ↔ ∃ n : ℤ, ν = n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra hne
    rw [analyticOrderAt_cos_pi_mul_sub_of_forall_ne hν fun n hn ↦ hne ⟨n, hn⟩] at h
    exact absurd h (by decide)
  · subst hn
    exact analyticOrderAt_cos_pi_mul_sub_intCast hν

end Complex
