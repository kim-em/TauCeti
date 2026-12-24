/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.FourierCoeff
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.Analysis.Fourier.Torus.Multiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic Bessel-potential spaces

On the torus $`\mathbb{T}^d` ({name}`UnitAddTorus` $`d`) the Bessel potential $`J^s` of order
$`s : \mathbb{R}` multiplies the Fourier coefficients by
$`\langle n\rangle^s = (1 + \|n\|^2)^{s/2}`. For $`1 \le p \le \infty`, a formal Fourier series
$`c : \mathbb{Z}^d \to \mathbb{C}` lies in the *periodic Bessel-potential space*
$`H^{s,p}(\mathbb{T}^d)` ({forward}`TauCeti.UnitAddTorus.MemSobolev` $`s`, $`p`, $`c`) when $`J^s c`
is the Fourier series of a function in $`L^p(\mathbb{T}^d)`: some $`f \in L^p(\mathbb{T}^d)` has
$`\hat{f}(n) = \langle n\rangle^s c(n)` for every $`n`.

As in
{name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus")}`TauCeti.UnitAddTorus.MemBesov`,
$`L^p(\mathbb{T}^d)` is taken for the product of the Haar probability measures on the circle
factors.

## Main declarations

* {forward}`TauCeti.UnitAddTorus.MemSobolev`: the predicate $`c \in H^{s,p}(\mathbb{T}^d)`, closed
  under the linear operations.
* {forward}`TauCeti.UnitAddTorus.memSobolev_zero_iff`: $`H^{0,p}(\mathbb{T}^d)` consists of the
  coefficient sequences of the functions in $`L^p(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq` and
  {forward}`TauCeti.UnitAddTorus.memSobolev_two_iff`: by Parseval's identity and the Riesz–Fischer
  theorem, $`H^{s,2}(\mathbb{T}^d)` is the weighted $`\mathcal{l}^2` space of the $`c` with
  $`\sum_n ((1 + \|n\|^2)^{s/2})^2 \|c(n)\|^2 < \infty`, this sum being $`\|J^s c\|_2^2`.

The inclusions
$`B^s_{p,1}(\mathbb{T}^d) \subseteq H^{s,p}(\mathbb{T}^d) \subseteq B^s_{p,\infty}(\mathbb{T}^d)`
and their consequences are in {module -checked}`TauCeti.Analysis.Sobolev.Torus.Besov`.

## References

* H.-J. Schmeisser and H. Triebel, _Topics in Fourier Analysis and Function Spaces_, Wiley, 1987,
  Chapter 3 (the periodic Besov and Bessel-potential spaces).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- Mathlib's monomials `mFourierLp` and the periodic Littlewood–Paley blocks live on `Lᵖ` for the
-- product of the Haar probability measures on the circle factors, given by this instance; use it
-- here so that `H^{s,p}(𝕋ᵈ)` is built on that same space.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

/-- A formal Fourier series with coefficients $`c : \mathbb{Z}^d \to \mathbb{C}` lies in the
*periodic Bessel-potential space* $`H^{s,p}(\mathbb{T}^d)` if multiplying its coefficients by the
Bessel weight $`(1 + \|n\|^2)^{s/2}` gives the Fourier coefficients of a function in
$`L^p(\mathbb{T}^d)`. -/
def MemSobolev (s : ℝ) (p : ℝ≥0∞) (c : (d → ℤ) → ℂ) : Prop :=
  ∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
    ∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n

variable {s : ℝ} {p : ℝ≥0∞} {c c' : (d → ℤ) → ℂ}

theorem memSobolev_def :
    MemSobolev s p c ↔ ∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      ∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n :=
  Iff.rfl

/-- $`H^{0,p}(\mathbb{T}^d)` consists of the coefficient sequences of the functions in
$`L^p(\mathbb{T}^d)`. -/
theorem memSobolev_zero_iff :
    MemSobolev 0 p c ↔ ∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)), mFourierCoeff f = c := by
  simp [memSobolev_def, funext_iff]

theorem MemSobolev.zero : MemSobolev s p (0 : (d → ℤ) → ℂ) :=
  ⟨0, fun n ↦ by
    -- The zero class is the zero function almost everywhere, whose coefficients are integrals of
    -- zero.
    rw [Pi.zero_apply, mul_zero, mFourierCoeff_congr_ae (Lp.coeFn_zero ℂ p volume)]
    simp [mFourierCoeff]⟩

section Linear

variable [Fact (1 ≤ p)]

theorem MemSobolev.add (hc : MemSobolev s p c) (hc' : MemSobolev s p c') :
    MemSobolev s p (c + c') := by
  obtain ⟨f, hf⟩ := hc
  obtain ⟨f', hf'⟩ := hc'
  refine ⟨f + f', fun n ↦ ?_⟩
  rw [← mFourierCoeffCLM_apply, map_add, mFourierCoeffCLM_apply, mFourierCoeffCLM_apply, hf, hf',
    Pi.add_apply, mul_add]

theorem MemSobolev.smul (hc : MemSobolev s p c) (a : ℂ) : MemSobolev s p (a • c) := by
  obtain ⟨f, hf⟩ := hc
  refine ⟨a • f, fun n ↦ ?_⟩
  rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, hf, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem MemSobolev.neg (hc : MemSobolev s p c) : MemSobolev s p (-c) := by
  simpa using hc.smul (-1)

theorem MemSobolev.sub (hc : MemSobolev s p c) (hc' : MemSobolev s p c') :
    MemSobolev s p (c - c') := by
  simpa [sub_eq_add_neg] using hc.add hc'.neg

end Linear

section Hilbert

/-- *Parseval's identity in $`H^{s,2}(\mathbb{T}^d)`.* If $`f \in L^2(\mathbb{T}^d)` has the Fourier
coefficients $`\hat{f}(n) = (1 + \|n\|^2)^{s/2} c(n)`, then
$`\|f\|^2 = \sum_n ((1 + \|n\|^2)^{s/2})^2 \|c(n)\|^2`. -/
theorem hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : ∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) :
    HasSum (fun n ↦ ((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖c n‖ ^ 2) (‖f‖ ^ 2) :=
  (hasSum_norm_sq_mFourierCoeff f).congr_fun fun n ↦ by
    rw [hf n, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- *$`H^{s,2}(\mathbb{T}^d)` is a weighted $`\mathcal{l}^2` space.* A formal Fourier series
{lean}`c` lies in $`H^{s,2}(\mathbb{T}^d)` exactly when
$`\sum_n ((1 + \|n\|^2)^{s/2})^2 \|c(n)\|^2 < \infty`. -/
theorem memSobolev_two_iff :
    MemSobolev s 2 c ↔
      Summable fun n ↦ ((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖c n‖ ^ 2 := by
  refine ⟨fun ⟨f, hf⟩ ↦ (hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf).summable, fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_mFourierCoeff_eq_iff_summable_norm_sq
    (a := fun n ↦ (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) |>.2 <| h.congr fun n ↦ by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact ⟨f, congrFun hf⟩

end Hilbert

end TauCeti.UnitAddTorus
