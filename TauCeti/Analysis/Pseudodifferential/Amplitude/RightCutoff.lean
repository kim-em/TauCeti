/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Expansion
import scripts.DocRoles

set_option doc.verso true

/-!
# Right quantizations cut off near the diagonal

Let $`b` be a symbol of order $`m` on $`\mathbb{R}^n`, with no support condition in the position and
no estimates uniform in the position. Its right quantization

$`u \mapsto (2\pi)^{-n} \iint e^{i \langle x - y, \xi \rangle} b(y, \xi) u(y) \, dy \, d\xi`

has the amplitude $`b(y, \xi)` ({name}`TauCeti.Amplitude.ofRight`); formal adjoints of left
quantizations are of this form. Unless $`b` has compact spatial support, in which case
{name (scope := "TauCeti.Analysis.Pseudodifferential.RightQuantization")}`TauCeti.Symbol.ofRight` is
its exact left symbol, this amplitude does not have proper input support, so
{name}`TauCeti.Amplitude.leftSymbol` does not apply to it. Cutting its kernel off near the diagonal
by $`\chi(x - y)`, for a smooth compactly supported $`\chi`, gives the amplitude
$`\chi(x - y) b(y, \xi)` ({forward}`TauCeti.Amplitude.ofRightCutoff`), which has proper input
support. Its quantization

$`u \mapsto (2\pi)^{-n} \iint e^{i \langle x - y, \xi \rangle} \chi(x - y) b(y, \xi) u(y) \, dy \, d\xi`

is therefore the left quantization of a symbol $`c` of order $`m`, its left symbol. When $`\chi = 1`
near $`0`, the terms of the expansion of $`c` only see $`b` near the diagonal, where the cutoff is
$`1`, so

$`c \sim \sum_k \frac{(-i)^k}{k!} \sum_{|w| = k} \partial_x^w \partial_\xi^w b = \sum_\gamma \frac{1}{\gamma!} \partial_\xi^\gamma D_x^\gamma b`,
$`D_x = -i \partial_x`,

the expansion of the left symbol of a right quantization, with an actual remainder of order
$`m - N` after $`N` terms. Already when $`\chi 0 = 1`, $`c - b` has order $`m - 1`.

## Main declarations

* {forward}`TauCeti.Amplitude.ofRightCutoff` applied to χ, hχ and b: the amplitude
  $`\chi(x - y) b(y, \xi)`, with proper input support when $`\chi` has compact support
  ({forward}`TauCeti.Amplitude.hasProperInputSupport_ofRightCutoff`).
* {forward}`TauCeti.Amplitude.quantizeSchwartzValue_leftSymbol_ofRightCutoff`: the quantization of
  its left symbol is the right quantization of $`b` with kernel cut off by $`\chi(x - y)`.
* {forward}`TauCeti.Amplitude.leftTerm_ofRightCutoff`: for $`\chi = 1` near $`0`, the terms of the
  expansion are those of $`b(y, \xi)`, computed by
  {name}`TauCeti.Amplitude.coefficient_leftTerm_ofRight`.
* {forward}`TauCeti.Amplitude.leftSymbol_ofRightCutoff_eq_sum_leftTerm_add_leftRemainder` and
  {forward}`TauCeti.Amplitude.isAsymptoticSum_leftSymbol_ofRightCutoff`: the expansion of the left
  symbol.
* {forward}`TauCeti.Amplitude.leftSymbol_ofRightCutoff_eq_add_leftRemainder_one`: the left symbol is
  $`b` up to a symbol of order $`m - 1`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (1.21)–(1.28).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Real FourierTransform Finset
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Amplitude

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ} {χ : CoordinateSpace n → ℂ}

/-- The amplitude $`\chi(x - y) b(y, \xi)` of the right quantization of a symbol {lean}`b` with its
kernel cut off by $`\chi(x - y)`. For compactly supported {lean}`χ` it has proper input support
({forward}`TauCeti.Amplitude.hasProperInputSupport_ofRightCutoff`), so it reduces to a left symbol.
-/
def ofRightCutoff (χ : CoordinateSpace n → ℂ) (hχ : ContDiff ℝ ∞ χ) (b : Symbol n V W m) :
    Amplitude n V W m :=
  (ofRight b).smulPositions (fun p ↦ χ (p.1 - p.2)) (hχ.comp (contDiff_fst.sub contDiff_snd))

@[simp]
theorem coefficient_ofRightCutoff (hχ : ContDiff ℝ ∞ χ) (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    (ofRightCutoff χ hχ b).coefficient p = χ (p.1 - p.2.1) • b.coefficient p.2 := by
  simp [ofRightCutoff]

/-- For compactly supported {lean}`χ`, the amplitude $`\chi(x - y) b(y, \xi)` vanishes away from the
diagonal, so it has proper input support. -/
theorem hasProperInputSupport_ofRightCutoff (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (b : Symbol n V W m) : (ofRightCutoff χ hχ b).HasProperInputSupport := by
  obtain ⟨R, hR⟩ := hχs.isCompact.isBounded.subset_closedBall 0
  refine hasProperInputSupport_smulPositions_of_lt_dist _ (R := R) (fun x y hxy ↦ ?_) _
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have h := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at h
  exact (lt_irrefl _ (hxy.trans_le h))

/-- For $`\chi = 1` near $`0`, the terms of the expansion of the left symbol of
$`\chi(x - y) b(y, \xi)` are those of $`b(y, \xi)`: they only depend on the amplitude near the
diagonal. -/
theorem leftTerm_ofRightCutoff (hχ : ContDiff ℝ ∞ χ) (hχ₁ : χ =ᶠ[𝓝 0] 1) (b : Symbol n V W m)
    (k : ℕ) : (ofRightCutoff χ hχ b).leftTerm k = (ofRight b).leftTerm k := by
  refine leftTerm_smulPositions _ (fun x ↦ ?_) _ k
  exact ((continuous_fst.sub continuous_snd).tendsto' (x, x) 0 (by simp)).eventually hχ₁

/-- *The right quantization cut off near the diagonal is a left quantization.* Requires {lean}`V` to
be complete (when {lean}`W` is incomplete, both sides vanish by the Bochner integral convention);
for compactly supported {lean}`χ`, the quantization of the left symbol of $`\chi(x - y) b(y, \xi)`
at a Schwartz function {lean}`u` is
$`(2\pi)^{-n} \iint e^{i \langle x - y, \xi \rangle} \chi(x - y) b(y, \xi) u(y) \, dy \, d\xi`, in
the iterated form
$`\int e^{2\pi i \langle \zeta, x \rangle} \mathcal{F}(y \mapsto \chi(x - y) b(y, 2\pi\zeta) u(y))(\zeta) \, d\zeta`.
-/
theorem quantizeSchwartzValue_leftSymbol_ofRightCutoff [CompleteSpace V] (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (b : Symbol n V W m) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue ((ofRightCutoff χ hχ b).leftSymbol
        (hasProperInputSupport_ofRightCutoff hχ hχs b)).coefficient u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ χ (x - y) • b.coefficient (y, (2 * π) • ζ) (u y)) ζ := by
  rw [quantizeSchwartzValue_leftSymbol, quantizeAmplitudeValue_def]
  simp only [coefficient_ofRightCutoff, smul_apply]

variable [CompleteSpace W]

/-- *The expansion of the left symbol of a right quantization*, without compact spatial support. For
compactly supported {lean}`χ` with $`\chi = 1` near $`0` and every {lean}`N`, the left symbol $`c`
of $`\chi(x - y) b(y, \xi)` is the sum over $`k < N` of {lean}`fun k : ℕ => (ofRight b).leftTerm k`
plus a symbol of order $`m - N`, where
$`\operatorname{leftTerm}(\operatorname{ofRight}(b), k) = \frac{(-i)^k}{k!} \sum_{|w| = k} \partial_x^w \partial_\xi^w b`
({name}`TauCeti.Amplitude.coefficient_leftTerm_ofRight`). -/
theorem leftSymbol_ofRightCutoff_eq_sum_leftTerm_add_leftRemainder (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (hχ₁ : χ =ᶠ[𝓝 0] 1) (b : Symbol n V W m) (N : ℕ) :
    (ofRightCutoff χ hχ b).leftSymbol (hasProperInputSupport_ofRightCutoff hχ hχs b) =
      ∑ k ∈ range N,
          Symbol.inclusion (sub_le_self _ (Nat.cast_nonneg k)) ((ofRight b).leftTerm k) +
        Symbol.inclusion (sub_le_self _ (Nat.cast_nonneg N)) ((ofRightCutoff χ hχ b).leftRemainder
          (hasProperInputSupport_ofRightCutoff hχ hχs b) N) := by
  simp only [← leftTerm_ofRightCutoff hχ hχ₁ b]
  exact leftSymbol_eq_sum_leftTerm_add_leftRemainder _ N

/-- For compactly supported {lean}`χ` with $`\chi = 1` near $`0`, the left symbol of
$`\chi(x - y) b(y, \xi)` is an asymptotic sum of the terms
$`\operatorname{leftTerm}(\operatorname{ofRight}(b), k)` of order $`m - k`. -/
theorem isAsymptoticSum_leftSymbol_ofRightCutoff (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (hχ₁ : χ =ᶠ[𝓝 0] 1) (b : Symbol n V W m) :
    (Symbol.inclusion (by simp)
      ((ofRightCutoff χ hχ b).leftSymbol (hasProperInputSupport_ofRightCutoff hχ hχs b)) :
        Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum (ofRight b).leftTerm := by
  simpa only [funext (leftTerm_ofRightCutoff hχ hχ₁ b)] using
    isAsymptoticSum_leftSymbol (hasProperInputSupport_ofRightCutoff hχ hχs b)

/-- For compactly supported {lean}`χ` with {lean}`χ 0 = 1`, the left symbol of
$`\chi(x - y) b(y, \xi)` is {lean}`b` up to a symbol of order $`m - 1`. -/
theorem leftSymbol_ofRightCutoff_eq_add_leftRemainder_one (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (hχ0 : χ 0 = 1) (b : Symbol n V W m) :
    (ofRightCutoff χ hχ b).leftSymbol (hasProperInputSupport_ofRightCutoff hχ hχs b) =
      b + Symbol.inclusion (by simp) ((ofRightCutoff χ hχ b).leftRemainder
        (hasProperInputSupport_ofRightCutoff hχ hχs b) 1) := by
  rw [leftSymbol_eq_diagonal_add_leftRemainder_one]
  congr 1
  ext1
  funext ⟨x, ξ⟩
  simp [hχ0]

end Amplitude

end TauCeti
