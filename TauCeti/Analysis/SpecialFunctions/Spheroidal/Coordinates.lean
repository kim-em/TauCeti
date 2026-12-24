/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Prolate and oblate spheroidal coordinates

The prolate spheroidal coordinates (DLMF 30.13.1) with parameter $`c` are the map
$`(\xi, \eta, \varphi) \mapsto (c \sqrt{(\xi^2 - 1)(1 - \eta^2)} \cos \varphi, c \sqrt{(\xi^2 - 1)(1 - \eta^2)} \sin \varphi, c \xi \eta)`,
and the oblate spheroidal coordinates (DLMF 30.14.1) are the same map with $`\xi^2 + 1` in place of
$`\xi^2 - 1`.

For $`c \ne 0`, the prolate map sends $`(1, \infty) \times (-1, 1) \times [0, 2\pi)` bijectively
onto space without the $`z`-axis (DLMF 30.13.2). The oblate map sends
$`(0, \infty) \times (-1, 1) \times [0, 2\pi)` bijectively onto space without the $`z`-axis and the
focal disk $`z = 0`, $`x^2 + y^2 \le c^2` (DLMF 30.14.2).

For $`c > 0` and $`\rho^2 = x^2 + y^2`, the value $`A = c^2 \xi^2` is the larger root of
$`A^2 - (\rho^2 + z^2 + c^2) A + c^2 z^2 = 0` in the prolate case and the positive root of
$`A^2 - (\rho^2 + z^2 - c^2) A - c^2 z^2 = 0` in the oblate case. Then $`\xi = \sqrt{A} / c`,
$`\eta = z / \sqrt{A}`, and $`\varphi` is the polar angle of $`(x, y)` in $`[0, 2\pi)`. The case
$`c < 0` follows by the reflection $`x \mapsto -x` ({forward}`TauCeti.prolateMap_neg`,
{forward}`TauCeti.oblateMap_neg`).

## Main definitions

* {forward}`TauCeti.prolateMap`: prolate spheroidal coordinates.
* {forward}`TauCeti.oblateMap`: oblate spheroidal coordinates.

## Main statements

* {forward}`TauCeti.prolateMap_neg`, {forward}`TauCeti.oblateMap_neg`: the parameter $`-c` gives the
  reflected map.
* {forward}`TauCeti.prolateMap_bijOn`: the prolate coordinates are a bijection onto space without
  the $`z`-axis.
* {forward}`TauCeti.oblateMap_bijOn`: the oblate coordinates are a bijection onto space without the
  $`z`-axis and the focal disk.

## References

* NIST _Digital Library of Mathematical Functions_, Release 1.2.8 (2026-09-15), Chapter 30
  (H. Volkmer), {url}`https://dlmf.nist.gov/30`: 30.13.1, 30.13.2, 30.14.1, 30.14.2.
* N. N. Lebedev, _Special Functions and Their Applications_, revised English edition, translated
  and edited by R. A. Silverman, Prentice-Hall, 1965, §8.6, pp. 213-215: (8.6.1), (8.6.2),
  (8.6.8), (8.6.9).
-/

public section

noncomputable section

open Set Real

namespace TauCeti

/-- Prolate spheroidal coordinates (DLMF 30.13.1): $`(\xi, \eta, \varphi) \mapsto (x, y, z)` with
$`x + iy = c ((\xi^2 - 1)(1 - \eta^2))^{1/2} e^{i\varphi}` and $`z = c\xi\eta`. -/
def prolateMap (c : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * √((p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) * Real.cos p.2.2,
    c * √((p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) * Real.sin p.2.2, c * p.1 * p.2.1]

/-- Oblate spheroidal coordinates (DLMF 30.14.1): $`(\xi, \eta, \varphi) \mapsto (x, y, z)` with
$`x + iy = c ((\xi^2 + 1)(1 - \eta^2))^{1/2} e^{i\varphi}` and $`z = c\xi\eta`. -/
def oblateMap (c : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * √((p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2)) * Real.cos p.2.2,
    c * √((p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2)) * Real.sin p.2.2, c * p.1 * p.2.1]

/-- The coordinate $`x` of {forward_lean}`prolateMap c (ξ, η, φ)` is
$`c \sqrt{(\xi^2 - 1)(1 - \eta^2)} \cos \varphi`.
-/
@[simp]
theorem prolateMap_apply_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    prolateMap c p 0 = c * √((p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) * Real.cos p.2.2 := (rfl)

/-- The coordinate $`y` of {forward_lean}`prolateMap c (ξ, η, φ)` is
$`c \sqrt{(\xi^2 - 1)(1 - \eta^2)} \sin \varphi`.
-/
@[simp]
theorem prolateMap_apply_one (c : ℝ) (p : ℝ × ℝ × ℝ) :
    prolateMap c p 1 = c * √((p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) * Real.sin p.2.2 := (rfl)

/-- The coordinate $`z` of {forward_lean}`prolateMap c (ξ, η, φ)` is $`c \xi \eta`. -/
@[simp]
theorem prolateMap_apply_two (c : ℝ) (p : ℝ × ℝ × ℝ) :
    prolateMap c p 2 = c * p.1 * p.2.1 := (rfl)

/-- The coordinate $`x` of {forward_lean}`oblateMap c (ξ, η, φ)` is
$`c \sqrt{(\xi^2 + 1)(1 - \eta^2)} \cos \varphi`.
-/
@[simp]
theorem oblateMap_apply_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    oblateMap c p 0 = c * √((p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2)) * Real.cos p.2.2 := (rfl)

/-- The coordinate $`y` of {forward_lean}`oblateMap c (ξ, η, φ)` is
$`c \sqrt{(\xi^2 + 1)(1 - \eta^2)} \sin \varphi`.
-/
@[simp]
theorem oblateMap_apply_one (c : ℝ) (p : ℝ × ℝ × ℝ) :
    oblateMap c p 1 = c * √((p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2)) * Real.sin p.2.2 := (rfl)

/-- The coordinate $`z` of {forward_lean}`oblateMap c (ξ, η, φ)` is $`c \xi \eta`. -/
@[simp]
theorem oblateMap_apply_two (c : ℝ) (p : ℝ × ℝ × ℝ) :
    oblateMap c p 2 = c * p.1 * p.2.1 := (rfl)

/-- {lean}`prolateMap (-c)` is the reflection $`x \mapsto -x` of {lean}`prolateMap c`. -/
theorem prolateMap_neg (c : ℝ) (p : ℝ × ℝ × ℝ) : prolateMap (-c) p = -prolateMap c p := by
  ext i; fin_cases i <;> simp [prolateMap]

/-- {lean}`oblateMap (-c)` is the reflection $`x \mapsto -x` of {lean}`oblateMap c`. -/
theorem oblateMap_neg (c : ℝ) (p : ℝ × ℝ × ℝ) : oblateMap (-c) p = -oblateMap c p := by
  ext i; fin_cases i <;> simp [oblateMap]

/-! ### Steps shared by the prolate and the oblate case -/

/-- Let $`c > 0`, $`\xi, \xi' > 0`, $`\varphi, \varphi' \in [0, 2\pi)`,
$`(\xi'^2 + a)(1 - \eta'^2) > 0` and $`\xi'^2 + a \eta^2 \ne 0`. If
$`c \sqrt{(\xi^2 + a)(1 - \eta^2)} (\cos \varphi, \sin \varphi)` and $`c \xi \eta` agree with the
same values at $`(\xi', \eta', \varphi')`, then $`(\xi, \eta, \varphi) = (\xi', \eta', \varphi')`.
The prolate case is $`a = -1` and the oblate case is $`a = 1`. -/
private theorem eq_of_mul_sqrt_mul_cos_eq {a c ξ η φ ξ' η' φ' : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (hξ' : 0 < ξ') (hφ : φ ∈ Ico 0 (2 * π)) (hφ' : φ' ∈ Ico 0 (2 * π))
    (hq₀' : 0 < (ξ' ^ 2 + a) * (1 - η' ^ 2)) (hne : ξ' ^ 2 + a * η ^ 2 ≠ 0)
    (h0 : c * √((ξ ^ 2 + a) * (1 - η ^ 2)) * cos φ =
      c * √((ξ' ^ 2 + a) * (1 - η' ^ 2)) * cos φ')
    (h1 : c * √((ξ ^ 2 + a) * (1 - η ^ 2)) * sin φ =
      c * √((ξ' ^ 2 + a) * (1 - η' ^ 2)) * sin φ')
    (h2 : c * ξ * η = c * ξ' * η') : (ξ, η, φ) = (ξ', η', φ') := by
  have hq₀ : 0 < (ξ ^ 2 + a) * (1 - η ^ 2) := by
    by_contra! hle
    rw [Real.sqrt_eq_zero'.2 hle, mul_zero, zero_mul] at h0 h1
    rcases Real.mul_cos_ne_zero_or_mul_sin_ne_zero
      (mul_pos hc (Real.sqrt_pos.2 hq₀')).ne' φ' with h | h
    exacts [h h0.symm, h h1.symm]
  obtain ⟨hrr, rfl⟩ := Prod.mk.inj (@Real.injOn_mul_cos_mul_sin 0 (2 * π) (by rw [sub_zero])
    (c * √((ξ ^ 2 + a) * (1 - η ^ 2)), φ) ⟨mul_pos hc (Real.sqrt_pos.2 hq₀), hφ⟩
    (c * √((ξ' ^ 2 + a) * (1 - η' ^ 2)), φ') ⟨mul_pos hc (Real.sqrt_pos.2 hq₀'), hφ'⟩
    (Prod.ext h0 h1))
  have hq : (ξ ^ 2 + a) * (1 - η ^ 2) = (ξ' ^ 2 + a) * (1 - η' ^ 2) := by
    rw [← sq_sqrt hq₀.le, ← sq_sqrt hq₀'.le, mul_left_cancel₀ hc.ne' hrr]
  have hz : ξ * η = ξ' * η' := mul_left_cancel₀ hc.ne' (by linear_combination h2)
  have hprod : (ξ' ^ 2 - ξ ^ 2) * (ξ' ^ 2 + a * η ^ 2) = 0 := by
    linear_combination (-ξ' ^ 2) * hq - (a + ξ' ^ 2) * (ξ * η + ξ' * η') * hz
  obtain rfl : ξ = ξ' := (pow_left_inj₀ hξ.le hξ'.le two_ne_zero).1
    (by linear_combination -(mul_eq_zero.1 hprod).resolve_right hne)
  obtain rfl : η = η' := mul_left_cancel₀ hξ.ne' hz
  rfl

/-- If $`c > 0`, $`A > 0` and $`(A + a c^2)(A - z^2) = q A`, then
$`c \sqrt{((\sqrt{A} / c)^2 + a)(1 - (z / \sqrt{A})^2)} = \sqrt{q}`. The prolate case is $`a = -1`
and the oblate case is $`a = 1`. -/
private theorem mul_sqrt_eq_sqrt_of_mul_eq {a c q z A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hkey : (A + a * c ^ 2) * (A - z ^ 2) = q * A) :
    c * √(((√A / c) ^ 2 + a) * (1 - (z / √A) ^ 2)) = √q := by
  have hsq : ((√A / c) ^ 2 + a) * (1 - (z / √A) ^ 2) = q / c ^ 2 := by
    rw [div_pow, div_pow, sq_sqrt hA.le]
    field_simp
    linear_combination hkey
  rw [hsq, sqrt_div' q (sq_nonneg c), sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne']

/-! ### Prolate coordinates -/

/-- The prolate coordinates map $`(1, \infty) \times (-1, 1) \times [0, 2\pi)` into space without
the $`z`-axis. -/
private theorem prolateMap_mapsTo {c : ℝ} (hc : 0 < c) :
    MapsTo (prolateMap c) (Ioi 1 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π)) {x | x 0 ≠ 0 ∨ x 1 ≠ 0} := by
  rintro ⟨ξ, η, φ⟩ ⟨hξ, ⟨hη₁, hη₂⟩, -⟩
  rw [mem_Ioi] at hξ
  have hr : 0 < c * √((ξ ^ 2 - 1) * (1 - η ^ 2)) :=
    mul_pos hc (Real.sqrt_pos.2 (mul_pos (by nlinarith) (by nlinarith)))
  simpa only [mem_ofPred_eq, prolateMap_apply_zero, prolateMap_apply_one] using
    Real.mul_cos_ne_zero_or_mul_sin_ne_zero hr.ne' φ

/-- The prolate coordinates are injective on $`(1, \infty) \times (-1, 1) \times [0, 2\pi)`. -/
private theorem prolateMap_injOn {c : ℝ} (hc : 0 < c) :
    InjOn (prolateMap c) (Ioi 1 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π)) := by
  rintro ⟨ξ, η, φ⟩ ⟨hξ, ⟨hη₁, hη₂⟩, hφ⟩ ⟨ξ', η', φ'⟩ ⟨hξ', ⟨hη₁', hη₂'⟩, hφ'⟩ h
  rw [mem_Ioi] at hξ hξ'
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [prolateMap_apply_zero, prolateMap_apply_one, prolateMap_apply_two,
    sub_eq_add_neg (_ ^ 2) (1 : ℝ)] at h0 h1 h2
  exact eq_of_mul_sqrt_mul_cos_eq hc (by linarith) (by linarith) hφ hφ'
    (mul_pos (by nlinarith) (by nlinarith))
    (by nlinarith : 0 < ξ' ^ 2 + -1 * η ^ 2).ne' h0 h1 h2

/-- The prolate coordinates map $`(1, \infty) \times (-1, 1) \times [0, 2\pi)` onto space without
the $`z`-axis. -/
private theorem prolateMap_surjOn {c : ℝ} (hc : 0 < c) :
    SurjOn (prolateMap c) (Ioi 1 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π)) {x | x 0 ≠ 0 ∨ x 1 ≠ 0} := by
  intro x hx
  obtain ⟨φ, hφ, hcos, hsin⟩ :=
    Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq 0 (x 0) (x 1)
  rw [zero_add] at hφ
  have hq : 0 < x 0 ^ 2 + x 1 ^ 2 := by rcases hx with h | h <;> positivity
  set q := x 0 ^ 2 + x 1 ^ 2
  set z := x 2 with hz_def
  have hD : (q + z ^ 2 - c ^ 2) ^ 2 < (q + z ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * z ^ 2 := by
    nlinarith [mul_pos (pow_pos hc 2) hq]
  obtain ⟨s, hs⟩ : ∃ s, s = √((q + z ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * z ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = (q + z ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * z ^ 2 := by
    rw [hs, sq_sqrt ((sq_nonneg _).trans hD.le)]
  have hs₁ : q + z ^ 2 - c ^ 2 < s := hs ▸ Real.lt_sqrt_of_sq_lt hD
  have hs₂ : c ^ 2 - q - z ^ 2 < s := hs ▸ Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = (q + z ^ 2 + c ^ 2 + s) / 2 := ⟨_, rfl⟩
  have hcA : c ^ 2 < A := by linarith
  have hA0 : 0 < A := (pow_pos hc 2).trans hcA
  have hAB : A * (q + z ^ 2 + c ^ 2 - A) = c ^ 2 * z ^ 2 := by
    rw [hA]; linear_combination (-1 / 4 : ℝ) * hs2
  have hzA : z ^ 2 < A := by
    nlinarith [mul_pos hA0 (by linarith : 0 < c ^ 2 - (q + z ^ 2 + c ^ 2 - A)), pow_pos hc 2]
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  have hrad : c * √(((√A / c) ^ 2 + -1) * (1 - (z / √A) ^ 2)) = √q :=
    mul_sqrt_eq_sqrt_of_mul_eq hc hA0 (by linear_combination (-1 : ℝ) * hAB)
  have hη : |z / √A| < 1 := by
    rw [abs_div, abs_of_pos hsA, div_lt_one hsA]
    exact Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])
  refine ⟨(√A / c, z / √A, φ), ⟨(one_lt_div hc).2 ((Real.lt_sqrt hc.le).2 hcA), abs_lt.1 hη,
    hφ⟩, ?_⟩
  have e0 : prolateMap c (√A / c, z / √A, φ) 0 = x 0 := by
    simp only [prolateMap_apply_zero, sub_eq_add_neg (_ ^ 2) (1 : ℝ)]; rw [hrad, hcos]
  have e1 : prolateMap c (√A / c, z / √A, φ) 1 = x 1 := by
    simp only [prolateMap_apply_one, sub_eq_add_neg (_ ^ 2) (1 : ℝ)]; rw [hrad, hsin]
  have e2 : prolateMap c (√A / c, z / √A, φ) 2 = x 2 := by
    simp only [prolateMap_apply_two]; field_simp; exact hz_def
  ext i; fin_cases i
  exacts [e0, e1, e2]

/-- *Prolate spheroidal coordinates* (DLMF 30.13.2): for $`c \ne 0`, {lean}`prolateMap c` maps
$`(1, \infty) \times (-1, 1) \times [0, 2\pi)` bijectively onto space without the $`z`-axis. -/
theorem prolateMap_bijOn {c : ℝ} (hc : c ≠ 0) :
    BijOn (prolateMap c) (Ioi 1 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π))
      {x | x 0 ≠ 0 ∨ x 1 ≠ 0} := by
  have hpos {c : ℝ} (hc : 0 < c) : BijOn (prolateMap c) (Ioi 1 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π))
      {x | x 0 ≠ 0 ∨ x 1 ≠ 0} :=
    ⟨prolateMap_mapsTo hc, prolateMap_injOn hc, prolateMap_surjOn hc⟩
  rcases hc.lt_or_gt with hc | hc
  · have hneg : BijOn (Neg.neg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        {x | x 0 ≠ 0 ∨ x 1 ≠ 0} {x | x 0 ≠ 0 ∨ x 1 ≠ 0} :=
      ⟨fun x hx ↦ by simpa using hx, neg_injective.injOn,
        fun x hx ↦ ⟨-x, by simpa using hx, neg_neg x⟩⟩
    simpa only [Function.comp_def, ← prolateMap_neg, neg_neg] using
      hneg.comp (hpos (neg_pos.2 hc))
  · exact hpos hc

/-- The point `(ξ, η, φ) = (3/2, 1/2, 0)` with `c = 2` lies off the `z`-axis. -/
example :
    prolateMap 2 (3 / 2, 1 / 2, 0) ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 ≠ 0 ∨ x 1 ≠ 0} :=
  (prolateMap_bijOn two_ne_zero).mapsTo
    ⟨by norm_num, ⟨by norm_num, by norm_num⟩, le_rfl, two_pi_pos⟩

/-! ### Oblate coordinates -/

/-- The oblate coordinates map $`(0, \infty) \times (-1, 1) \times [0, 2\pi)` into space without the
$`z`-axis and the focal disk $`z = 0`, $`x^2 + y^2 \le c^2`. -/
private theorem oblateMap_mapsTo {c : ℝ} (hc : 0 < c) :
    MapsTo (oblateMap c) (Ioi 0 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π))
      {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ c ^ 2 < x 0 ^ 2 + x 1 ^ 2)} := by
  rintro ⟨ξ, η, φ⟩ ⟨hξ, ⟨hη₁, hη₂⟩, -⟩
  rw [mem_Ioi] at hξ
  have hq₀ : 0 < (ξ ^ 2 + 1) * (1 - η ^ 2) := mul_pos (by positivity) (by nlinarith)
  have hr : 0 < c * √((ξ ^ 2 + 1) * (1 - η ^ 2)) := mul_pos hc (Real.sqrt_pos.2 hq₀)
  simp only [mem_ofPred_eq, oblateMap_apply_zero, oblateMap_apply_one, oblateMap_apply_two]
  refine ⟨Real.mul_cos_ne_zero_or_mul_sin_ne_zero hr.ne' φ, ?_⟩
  rcases eq_or_ne η 0 with rfl | hη
  · right
    have hr2 : (c * √((ξ ^ 2 + 1) * (1 - 0 ^ 2)) * cos φ) ^ 2 +
        (c * √((ξ ^ 2 + 1) * (1 - 0 ^ 2)) * sin φ) ^ 2 = c ^ 2 * ((ξ ^ 2 + 1) * (1 - 0 ^ 2)) := by
      linear_combination (c * √((ξ ^ 2 + 1) * (1 - 0 ^ 2))) ^ 2 * sin_sq_add_cos_sq φ +
        c ^ 2 * sq_sqrt hq₀.le
    nlinarith [mul_pos (pow_pos hc 2) (pow_pos hξ 2)]
  · exact Or.inl (mul_ne_zero (mul_ne_zero hc.ne' hξ.ne') hη)

/-- The oblate coordinates are injective on $`(0, \infty) \times (-1, 1) \times [0, 2\pi)`. -/
private theorem oblateMap_injOn {c : ℝ} (hc : 0 < c) :
    InjOn (oblateMap c) (Ioi 0 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π)) := by
  rintro ⟨ξ, η, φ⟩ ⟨hξ, ⟨hη₁, hη₂⟩, hφ⟩ ⟨ξ', η', φ'⟩ ⟨hξ', ⟨hη₁', hη₂'⟩, hφ'⟩ h
  rw [mem_Ioi] at hξ hξ'
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [oblateMap_apply_zero, oblateMap_apply_one, oblateMap_apply_two] at h0 h1 h2
  exact eq_of_mul_sqrt_mul_cos_eq hc hξ hξ' hφ hφ' (mul_pos (by positivity) (by nlinarith))
    (by positivity) h0 h1 h2

/-- The oblate coordinates map $`(0, \infty) \times (-1, 1) \times [0, 2\pi)` onto space without the
$`z`-axis and the focal disk $`z = 0`, $`x^2 + y^2 \le c^2`. -/
private theorem oblateMap_surjOn {c : ℝ} (hc : 0 < c) :
    SurjOn (oblateMap c) (Ioi 0 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π))
      {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ c ^ 2 < x 0 ^ 2 + x 1 ^ 2)} := by
  rintro x ⟨hx, hxz⟩
  obtain ⟨φ, hφ, hcos, hsin⟩ :=
    Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq 0 (x 0) (x 1)
  rw [zero_add] at hφ
  have hq : 0 < x 0 ^ 2 + x 1 ^ 2 := by rcases hx with h | h <;> positivity
  set q := x 0 ^ 2 + x 1 ^ 2
  set z := x 2 with hz_def
  obtain ⟨s, hs⟩ : ∃ s, s = √((q + z ^ 2 - c ^ 2) ^ 2 + 4 * c ^ 2 * z ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = (q + z ^ 2 - c ^ 2) ^ 2 + 4 * c ^ 2 * z ^ 2 := by
    rw [hs, sq_sqrt (by positivity)]
  have hs0 : 0 ≤ s := hs ▸ sqrt_nonneg _
  have hs₁ : s < q + z ^ 2 + c ^ 2 := by
    rw [hs, Real.sqrt_lt' (by positivity)]
    nlinarith [mul_pos (pow_pos hc 2) hq]
  have hs₂ : -(q + z ^ 2 - c ^ 2) < s := by
    rcases hxz with hz | hcq
    · have hz2 : 0 < z ^ 2 := by positivity
      exact hs ▸ Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos (pow_pos hc 2) hz2])
    · nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = (q + z ^ 2 - c ^ 2 + s) / 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by linarith
  have hAB : A * (A - (q + z ^ 2 - c ^ 2)) = c ^ 2 * z ^ 2 := by
    rw [hA]; linear_combination (1 / 4 : ℝ) * hs2
  have hzA : z ^ 2 < A := by
    nlinarith [mul_pos hA0 (by linarith : 0 < c ^ 2 - (A - (q + z ^ 2 - c ^ 2))), pow_pos hc 2]
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  have hrad : c * √(((√A / c) ^ 2 + 1) * (1 - (z / √A) ^ 2)) = √q :=
    mul_sqrt_eq_sqrt_of_mul_eq (a := 1) hc hA0 (by linear_combination hAB)
  have hη : |z / √A| < 1 := by
    rw [abs_div, abs_of_pos hsA, div_lt_one hsA]
    exact Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])
  refine ⟨(√A / c, z / √A, φ), ⟨div_pos hsA hc, abs_lt.1 hη, hφ⟩, ?_⟩
  have e0 : oblateMap c (√A / c, z / √A, φ) 0 = x 0 := by
    simp only [oblateMap_apply_zero]; rw [hrad, hcos]
  have e1 : oblateMap c (√A / c, z / √A, φ) 1 = x 1 := by
    simp only [oblateMap_apply_one]; rw [hrad, hsin]
  have e2 : oblateMap c (√A / c, z / √A, φ) 2 = x 2 := by
    simp only [oblateMap_apply_two]; field_simp; exact hz_def
  ext i; fin_cases i
  exacts [e0, e1, e2]

/-- *Oblate spheroidal coordinates* (DLMF 30.14.2): for $`c \ne 0`, {lean}`oblateMap c` maps
$`(0, \infty) \times (-1, 1) \times [0, 2\pi)` bijectively onto space without the $`z`-axis and the
focal disk $`z = 0`, $`x^2 + y^2 \le c^2`. -/
theorem oblateMap_bijOn {c : ℝ} (hc : c ≠ 0) :
    BijOn (oblateMap c) (Ioi 0 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π))
      {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ c ^ 2 < x 0 ^ 2 + x 1 ^ 2)} := by
  have hpos {c : ℝ} (hc : 0 < c) : BijOn (oblateMap c) (Ioi 0 ×ˢ Ioo (-1) 1 ×ˢ Ico 0 (2 * π))
      {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ c ^ 2 < x 0 ^ 2 + x 1 ^ 2)} :=
    ⟨oblateMap_mapsTo hc, oblateMap_injOn hc, oblateMap_surjOn hc⟩
  rcases hc.lt_or_gt with hc | hc
  · have hneg : BijOn (Neg.neg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ c ^ 2 < x 0 ^ 2 + x 1 ^ 2)}
        {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ c ^ 2 < x 0 ^ 2 + x 1 ^ 2)} :=
      ⟨fun x hx ↦ by simpa using hx, neg_injective.injOn,
        fun x hx ↦ ⟨-x, by simpa using hx, neg_neg x⟩⟩
    have h := hpos (neg_pos.2 hc)
    rw [neg_sq] at h
    simpa only [Function.comp_def, ← oblateMap_neg, neg_neg] using hneg.comp h
  · exact hpos hc

/-- The point `(ξ, η, φ) = (1, 3/5, 0)` with `c = 2` lies off the `z`-axis and off the focal
disk. -/
example : oblateMap 2 (1, 3 / 5, 0) ∈ {x : EuclideanSpace ℝ (Fin 3) |
    (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ 2 ^ 2 < x 0 ^ 2 + x 1 ^ 2)} :=
  (oblateMap_bijOn two_ne_zero).mapsTo ⟨one_pos, ⟨by norm_num, by norm_num⟩, le_rfl, two_pi_pos⟩

end TauCeti
