/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Pseudodifferential.Recovery
import scripts.DocRoles

set_option doc.verso true

/-!
# Recovering the symbol of a properly supported operator from exponentials

The full symbol of a left quantization is recovered by testing on exponentials:
$`a(x, \xi) = \exp(-i \langle x, \xi \rangle) \operatorname{Op}(a)(e_{\xi})(x)` with
$`e_{\xi}(y) = \exp(i \langle y, \xi \rangle)`. For the full quantization $`e_{\xi}` is not an
admissible input, so {module}`TauCeti.Analysis.Pseudodifferential.Recovery` recovers $`a(x, \xi)` as
a limit over the cut-off exponentials
$`y \mapsto \exp(i \langle y, \xi \rangle) \varphi(\varepsilon y)`, $`\varepsilon \to 0`.

A properly supported operator only sees its input near the output point, so it acts on the
exponential itself, and the formula holds exactly:

* for the kernel cutoff $`c` of a symbol $`b` by a Schwartz $`\chi`, the operator with kernel
  $`\chi(x - y) K_b(x, y)`, the identity
  $`\exp(-i \langle x, \xi \rangle) \operatorname{Op}(c) u (x) = c(x, \xi) v` holds for every
  Schwartz $`u` equal to $`e_{\xi} v` where $`\chi(x - \cdot) \ne 0`
  ({forward}`TauCeti.Symbol.exp_smul_quantizeSchwartzValue_kernelCutoff`); for compactly supported
  $`\chi` such inputs $`u` exist, and no further condition on $`\chi` is needed;
* as a consequence, if the kernel of $`\operatorname{Op}(a)` is supported within distance $`R` of
  the diagonal, then $`\exp(-i \langle x, \xi \rangle) \operatorname{Op}(a) u (x) = a(x, \xi) v` for
  every Schwartz $`u` equal to $`e_{\xi} v` on the ball of radius $`R` about $`x`
  ({forward}`TauCeti.Symbol.HasNearDiagonalKernel.exp_smul_quantizeSchwartzValue`).

The kernel cutoff is the *proper-support truncation* of $`\operatorname{Op}(b)`: for compactly
supported $`\chi` equal to $`1` near $`0`, it is a properly supported operator differing from
$`\operatorname{Op}(b)` by a smoothing operator. Testing the truncated operator on exponentials
therefore does not return $`b` itself, but $`b` up to a smoothing symbol: there is a symbol $`s` of
order $`-\infty` (in the proof, $`s = c - b`) with
$`\exp(-i \langle x, \xi \rangle) \operatorname{Op}(c) u (x) = b(x, \xi) v + s(x, \xi) v`
({forward}`TauCeti.Symbol.exists_isSmoothing_forall_exp_smul_quantizeSchwartzValue_kernelCutoff_eq`).

## References

* R. Melrose, _Pseudodifferential operators on Euclidean space_, Chapter 2, MIT 18.199 (2008),
  §2.8, (2.75)–(2.77): the full symbol is recovered from the operator by testing on
  exponentials.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (1.21)–(1.28): truncating the kernel near the diagonal changes the symbol by a smoothing one.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Filter
open scoped SchwartzMap RealInnerProductSpace Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {m : ℝ}

section KernelCutoff

variable (χ : 𝓢(CoordinateSpace n, ℂ))

/-- *Exact recovery of the symbol of a kernel cutoff.* Let $`c` be the kernel cutoff of {lean}`b` by
{lean}`χ`, the symbol whose quantization has the kernel $`\chi(x - y) K_b(x, y)`. If the Schwartz
function {lean}`u` equals the exponential $`y \mapsto \exp(i \langle y, \xi \rangle) v` wherever
$`\chi(x - y) \ne 0`, then

$`\exp(-i \langle x, \xi \rangle) \operatorname{Op}(c) u (x) = c(x, \xi) v`.

Such inputs {lean}`u` exist when {lean}`χ` has compact support. -/
theorem exp_smul_quantizeSchwartzValue_kernelCutoff (b : Symbol n V W m)
    {x ξ : CoordinateSpace n} {v : V} {u : 𝓢(CoordinateSpace n, V)}
    (hu : ∀ y, χ (x - y) ≠ 0 → u y = Complex.exp (⟪y, ξ⟫ * Complex.I) • v) :
    Complex.exp (-(⟪x, ξ⟫ * Complex.I)) •
        quantizeSchwartzValue (kernelCutoff χ b).coefficient u x =
      (kernelCutoff χ b).coefficient (x, ξ) v := by
  -- The truncated input `χ(x - ·) u` is the cut-off exponential of the weight `χ(x - ·)` at
  -- scale `1`.
  have hcut : SchwartzMap.smulLeftCLM V (fun y ↦ χ (x - y)) u =
      (kernelCutoffWeight χ x).cutoffExponential 1 ξ v := by
    ext y
    have hχx : (fun y ↦ χ (x - y)).HasTemperateGrowth := χ.hasTemperateGrowth.comp (by fun_prop)
    rw [SchwartzMap.smulLeftCLM_apply_apply hχx,
      SchwartzMap.cutoffExponential_apply _ one_ne_zero, one_smul, kernelCutoffWeight_apply]
    by_cases hy : χ (x - y) = 0
    · simp [hy]
    · rw [hu y hy, smul_smul, mul_comm]
  rw [quantizeSchwartzValue_kernelCutoff, hcut,
    exp_smul_quantizeSchwartzValue_cutoffExponential _ _ one_ne_zero,
    coefficient_kernelCutoff_apply]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  have hphase : (𝐞 ⟪η, x⟫ : ℂ) * 𝐞 (-⟪x, η⟫) = 1 := by
    simp [← Circle.coe_mul, ← AddChar.map_add_eq_mul, real_inner_comm]
  simp only [one_smul, mul_one, fourier_kernelCutoffWeight_apply, map_smul, Circle.smul_def,
    smul_smul, ← mul_assoc, hphase, one_mul, smul_neg, sub_neg_eq_add]

/-- *Recovery modulo smoothing for a kernel cutoff.* If $`\chi = 1` near $`0`, testing the kernel
cutoff $`c` of {lean}`b` on exponentials recovers {lean}`b` up to a smoothing symbol: there is a
smoothing symbol $`s` such that, whenever the Schwartz function $`u` equals
$`y \mapsto \exp(i \langle y, \xi \rangle) v` at the points $`y` with $`\chi(x - y) \ne 0`,

$`\exp(-i \langle x, \xi \rangle) \operatorname{Op}(c) u (x) = b(x, \xi) v + s(x, \xi) v`.

The same $`s` serves for all $`x`, $`\xi`, $`v` and $`u`; the proof takes $`s = c - b`. The
statement has content when {lean}`χ` also has compact support, so that $`c` is the proper-support
truncation of $`\operatorname{Op}(b)` and such inputs $`u` exist: if $`\{y \mid \chi(x - y) \ne 0\}`
is unbounded, a Schwartz $`u` can only satisfy the hypothesis for $`v = 0`. -/
theorem exists_isSmoothing_forall_exp_smul_quantizeSchwartzValue_kernelCutoff_eq
    (hχ : ⇑χ =ᶠ[𝓝 0] 1) (b : Symbol n V W m) :
    ∃ s : Symbol n V W m, s.IsSmoothing ∧
      ∀ (x ξ : CoordinateSpace n) (v : V) (u : 𝓢(CoordinateSpace n, V)),
        (∀ y, χ (x - y) ≠ 0 → u y = Complex.exp (⟪y, ξ⟫ * Complex.I) • v) →
        Complex.exp (-(⟪x, ξ⟫ * Complex.I)) •
            quantizeSchwartzValue (kernelCutoff χ b).coefficient u x =
          b.coefficient (x, ξ) v + s.coefficient (x, ξ) v :=
  ⟨kernelCutoff χ b - b, isSmoothing_kernelCutoff_sub χ hχ b, fun x ξ v u hu ↦ by
    rw [exp_smul_quantizeSchwartzValue_kernelCutoff χ b hu, coefficient_sub, Pi.sub_apply,
      sub_apply, add_sub_cancel]⟩

end KernelCutoff

/-- *Exact recovery of the symbol of a properly supported operator.* If the kernel of
$`\operatorname{Op}(a)` is supported within distance {lean}`R` of the diagonal and the Schwartz
function {lean}`u` equals the exponential $`y \mapsto \exp(i \langle y, \xi \rangle) v` on the ball
of radius {lean}`R` about {lean}`x`, then

$`\exp(-i \langle x, \xi \rangle) \operatorname{Op}(a) u (x) = a(x, \xi) v`.

No limit over cut-off exponentials is needed: $`\operatorname{Op}(a) u (x)` only depends on
{lean}`u` on that ball.
-/
theorem HasNearDiagonalKernel.exp_smul_quantizeSchwartzValue {R : ℝ} {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {x ξ : CoordinateSpace n} {v : V}
    {u : 𝓢(CoordinateSpace n, V)}
    (hu : ∀ y ∈ Metric.ball x R, u y = Complex.exp (⟪y, ξ⟫ * Complex.I) • v) :
    Complex.exp (-(⟪x, ξ⟫ * Complex.I)) • quantizeSchwartzValue a.coefficient u x =
      a.coefficient (x, ξ) v := by
  -- A compactly supported `χ` equal to `1` on the ball of radius `R` about `0`, so that the kernel
  -- cutoff of `a` by `χ` is `a`.
  obtain ⟨χ, R', hχR', hχ₁⟩ := (isCompact_closedBall (0 : CoordinateSpace n) R)
    |>.exists_schwartzMap_support_subset_ball_and_eq_one (isCompact_singleton (x := 0))
  have hχ : Set.EqOn (χ : CoordinateSpace n → ℂ) 1 (Metric.ball 0 R) := fun z hz ↦ by
    simpa using hχ₁ z (Metric.ball_subset_closedBall hz) 0 rfl
  -- An input `w` equal to the exponential on the ball of radius `R'` about `x`, which contains the
  -- points `y` with `χ(x - y) ≠ 0`.
  obtain ⟨ρ, -, -, hρ₁⟩ := (isCompact_closedBall x R')
    |>.exists_schwartzMap_support_subset_ball_and_eq_one (isCompact_singleton (x := 0))
  set w := ρ.cutoffExponential 1 ξ v
  have hw (y : CoordinateSpace n) (hy : χ (x - y) ≠ 0) :
      w y = Complex.exp (⟪y, ξ⟫ * Complex.I) • v := by
    have hyR : y ∈ Metric.closedBall x R' :=
      mem_closedBall_iff_norm'.2 (mem_ball_zero_iff.1 (hχR' (Function.mem_support.2 hy))).le
    have hρy : ρ y = 1 := by simpa using hρ₁ y hyR 0 rfl
    rw [SchwartzMap.cutoffExponential_apply ρ one_ne_zero, one_smul, hρy, mul_one]
  rw [ha.quantizeSchwartzValue_congr (v := w) fun y hy ↦ ?_,
    ← ha.quantizeSchwartzValue_kernelCutoff_eq χ hχ,
    exp_smul_quantizeSchwartzValue_kernelCutoff χ a hw, ha.kernelCutoff_eq χ hχ]
  have hy' : x - y ∈ Metric.ball (0 : CoordinateSpace n) R :=
    mem_ball_zero_iff.2 (mem_ball_iff_norm'.1 hy)
  rw [hu y hy, hw y (by rw [hχ hy']; exact one_ne_zero)]

end Symbol

end TauCeti
