/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of trigonometric expressions

The derivative of $`t \mapsto \sin(c t)` is $`c \cos(c t)` ({forward}`TauCeti.deriv_sin_mul`), so
for $`c \ne 0` that of $`t \mapsto \sin(c t) / c` is $`\cos(c(t))`
({forward}`TauCeti.deriv_sin_mul_div`). The first and second derivatives of $`t \mapsto \cos(c t)`
are $`-c \sin(c t)` and $`-c^2 \cos(c t)` ({forward}`TauCeti.deriv_cos_mul`,
{forward}`TauCeti.deriv_deriv_cos_mul`). For a $`C^2` function $`\zeta`, the second derivative of
$`t \mapsto \zeta(t) \cos(k t + \theta)` is
$`\zeta'' \cos(k t + \theta) - 2 k \zeta' \sin(k t + \theta) - k^2 \zeta \cos(k t + \theta)`
({forward}`TauCeti.iteratedDeriv_two_mul_cos`). The shifted waves $`t \mapsto \sin (c (t - a))` and
$`t \mapsto \cos (c (t - a))` have derivatives $`c \cos(c (t - a))` and $`-c \sin(c (t - a))`
({forward}`TauCeti.hasDerivAt_sin_mul_sub`, {forward}`TauCeti.hasDerivAt_cos_mul_sub`). Where
$`\cos t \ne 0`, the first and second derivatives of {forward_lean (ns := HasDerivAt)}`log (cos t)`
are $`-\tan t` and $`-(1 / \cos t^2)` ({forward}`TauCeti.deriv_log_cos`,
{forward}`TauCeti.iteratedDeriv_two_log_cos`).

The derivative of $`z \mapsto \sin(\pi z)` at an integer $`n` is $`\pi (-1)^n`
({forward}`Complex.hasDerivAt_sin_pi_mul_intCast`, {forward}`Complex.deriv_sin_pi_mul_intCast`).

At $`0`, the derivative of $`\cos (t / 2)^a \cdot \sin (t / 2)^b` is $`1 / 2` when $`b = 1`,
and zero otherwise ({forward}`TauCeti.hasDerivAt_cos_half_pow_mul_sin_half_pow_zero`).

The derivative of cotangent is $`-1 / \sin z^2` away from its poles
({forward}`Complex.hasDerivAt_cot`, {forward}`Real.hasDerivAt_cot`), so that of
$`z \mapsto \cot(\pi z)` is $`-\pi / \sin (\pi z)^2` ({forward}`Complex.hasDerivAt_cot_pi_mul`).

For every real exponent $`p`, the map $`(k, \theta) \mapsto (1 - k^2 \sin^2 \theta)^p` is smooth on
the open set $`\{(k, \theta) \mid k^2 < 1\}`, where its base is positive, and its partial derivative
in $`k` there is $`-2 p k \sin^2 \theta (1 - k^2 \sin^2 \theta)^{p - 1}`. The exponents $`p = -1/2`
and $`p = 1/2` give the integrands of Legendre's elliptic integrals of the first and second kind.

Every iterated derivative of $`\sin` is $`\pm\sin` or $`\pm\cos`. Hence it is bounded by $`1`
({forward}`TauCeti.nnnorm_iteratedDeriv_sin_le_one`,
{forward}`TauCeti.norm_iteratedFDeriv_sin_le_one`), $`1`-Lipschitz
({forward}`TauCeti.lipschitzWith_iteratedDeriv_sin`), changes sign under the shift by $`\pi`
({forward}`TauCeti.iteratedDeriv_sin_add_pi`) and attains the absolute value $`1`
({forward}`TauCeti.exists_abs_iteratedDeriv_sin_eq_one`).

If $`(f^2 + g^2) \theta' = f' g - f g'` on $`\mathbb{R}`, with $`f^2 + g^2` nowhere zero, and the
polar form $`f = \sqrt{f^2 + g^2} \sin \theta`, $`g = \sqrt{f^2 + g^2} \cos \theta` holds at one
point, then it holds everywhere
({forward}`TauCeti.eq_sqrt_mul_sin_and_eq_sqrt_mul_cos_of_hasDerivAt`).

Away from $`f x = \pm1`, the chain rule for {name}`Real.arccos` gives the derivative
$`-(1 / \sqrt{1 - f x^2}) \cdot f'` of $`y \mapsto \arccos(f(y))` ({forward}`HasDerivAt.arccos`),
the counterpart of Mathlib's {name}`HasDerivAt.arctan`.
-/

public section

namespace Complex

open scoped Real

/-- $`z \mapsto \sin(\pi z)` has derivative $`\pi (-1)^n` at an integer {lean}`n`. -/
theorem hasDerivAt_sin_pi_mul_intCast (n : ℤ) :
    HasDerivAt (fun z : ℂ ↦ sin (π * z)) (π * (-1) ^ n) n :=
  ((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)).csin.congr_deriv <| by
    rw [mul_comm (π : ℂ) n, cos_int_mul_pi]
    ring

/-- The derivative of $`z \mapsto \sin(\pi z)` at an integer {lean}`n` is $`\pi (-1)^n`. -/
theorem deriv_sin_pi_mul_intCast (n : ℤ) :
    deriv (fun z : ℂ => sin (π * z)) n = π * (-1) ^ n :=
  (hasDerivAt_sin_pi_mul_intCast n).deriv

/-- The derivative of the complex cotangent at a point where the sine is nonzero. -/
theorem hasDerivAt_cot {z : ℂ} (hz : sin z ≠ 0) : HasDerivAt cot (-1 / sin z ^ 2) z := by
  have hcot : cot = (fun w ↦ cos w / sin w) := funext cot_eq_cos_div_sin
  rw [hcot]
  refine ((hasDerivAt_cos z).fun_div (hasDerivAt_sin z) hz).congr_deriv ?_
  congr 1
  linear_combination -(sin_sq_add_cos_sq z)

/-- Where $`\sin(\pi(z)) \ne 0`, the function $`w \mapsto \cot(\pi w)` has derivative
$`-\pi / \sin (\pi z)^2` at {lean}`z`. -/
theorem hasDerivAt_cot_pi_mul {z : ℂ} (hz : sin (π * z) ≠ 0) :
    HasDerivAt (fun w ↦ cot (π * w)) (-π / sin (π * z) ^ 2) z :=
  ((hasDerivAt_cot hz).comp z ((hasDerivAt_id' z).const_mul (π : ℂ))).congr_deriv (by ring)

end Complex

namespace Real

private theorem cot_eq_reflected_tan : cot = fun t ↦ tan (π / 2 - t) :=
  funext fun t ↦ by rw [tan_pi_div_two_sub, tan_inv_eq_cot]

/-- The derivative of real cotangent where the sine is nonzero. -/
theorem hasDerivAt_cot {x : ℝ} (hx : sin x ≠ 0) : HasDerivAt cot (-(sin x ^ 2)⁻¹) x := by
  have hcos : cos (π / 2 - x) ≠ 0 := by rwa [cos_pi_div_two_sub]
  rw [cot_eq_reflected_tan]
  simpa only [cos_pi_div_two_sub, one_div] using
    (hasDerivAt_tan hcos).comp_const_sub (π / 2) x

/-- The derivative function of real cotangent, with value $`0` at its poles. -/
@[simp]
theorem deriv_cot (x : ℝ) : deriv cot x = -(sin x ^ 2)⁻¹ := by
  rw [cot_eq_reflected_tan, deriv_comp_const_sub, deriv_tan, cos_pi_div_two_sub, one_div]

end Real

open Real
open scoped Topology

namespace TauCeti

/-- The derivative at $`0` of $`\cos (t / 2)^a \cdot \sin (t / 2)^b` is $`1 / 2` if $`b = 1` and
$`0` otherwise. -/
theorem hasDerivAt_cos_half_pow_mul_sin_half_pow_zero (a b : ℕ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ a * Real.sin (t / 2) ^ b)
      (if b = 1 then 1 / 2 else 0) 0 := by
  have hc := ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos
  have hs := ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin
  refine ((hc.pow a).mul (hs.pow b)).congr_deriv ?_
  rcases b with _ | _ | b <;> simp

/-- For every real exponent {lean}`p`, the map $`(k, \theta) \mapsto (1 - k^2 \sin^2 \theta)^p` is
smooth on $`\{(k, \theta) \mid k^2 < 1\}`. -/
theorem contDiffOn_one_sub_sq_mul_sin_sq_rpow {n : WithTop ℕ∞} (p : ℝ) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ (1 - z.1 ^ 2 * sin z.2 ^ 2) ^ p)
      {z : ℝ × ℝ | z.1 ^ 2 < 1} :=
  (by fun_prop : ContDiff ℝ n fun z : ℝ × ℝ ↦ 1 - z.1 ^ 2 * sin z.2 ^ 2).contDiffOn
    |>.rpow_const_of_ne fun z hz ↦ (one_sub_mul_sin_sq_pos hz z.2).ne'

/-- The derivative of $`t \mapsto \sin(c t)` is $`c \cos(c t)`. -/
theorem deriv_sin_mul (c t : ℝ) : deriv (fun s ↦ sin (c * s)) t = c * cos (c * t) := by
  rw [deriv_comp_mul_left (f := sin), Real.deriv_sin, smul_eq_mul]

/-- For $`c \ne 0`, the derivative of $`t \mapsto \sin(c t) / c` is $`\cos(c(t))`. -/
theorem deriv_sin_mul_div {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    deriv (fun s ↦ sin (c * s) / c) t = cos (c * t) := by
  rw [deriv_div_const, deriv_sin_mul, mul_div_cancel_left₀ _ hc]

/-- The derivative of $`t \mapsto \cos(c t)` is $`-c \sin(c t)`. -/
theorem deriv_cos_mul (c t : ℝ) : deriv (fun s ↦ cos (c * s)) t = -(c * sin (c * t)) := by
  rw [deriv_comp_mul_left (f := cos), Real.deriv_cos, smul_eq_mul, mul_neg]

/-- $`t \mapsto \sin (c (t - a))` has derivative $`c \cos(c (t - a))`. -/
theorem hasDerivAt_sin_mul_sub (c a t : ℝ) :
    HasDerivAt (fun s ↦ sin (c * (s - a))) (c * cos (c * (t - a))) t := by
  convert (((hasDerivAt_id' t).sub_const a).const_mul c).sin using 1
  ring

/-- $`t \mapsto \cos (c (t - a))` has derivative $`-c \sin(c (t - a))`. -/
theorem hasDerivAt_cos_mul_sub (c a t : ℝ) :
    HasDerivAt (fun s ↦ cos (c * (s - a))) (-c * sin (c * (t - a))) t := by
  convert (((hasDerivAt_id' t).sub_const a).const_mul c).cos using 1
  ring

/-- The second derivative of $`t \mapsto \cos(c t)` is $`-c^2 \cos(c t)`. -/
theorem deriv_deriv_cos_mul (c t : ℝ) :
    deriv (deriv fun s ↦ cos (c * s)) t = -(c ^ 2 * cos (c * t)) := by
  have hderiv : (deriv fun s ↦ cos (c * s)) = fun s ↦ -(c * sin (c * s)) :=
    funext (deriv_cos_mul c)
  rw [hderiv, deriv.fun_neg, deriv_const_mul _ (by fun_prop), deriv_comp_mul_left (f := sin),
    Real.deriv_sin, smul_eq_mul]
  ring

/-- The second derivative of a $`C^2` function modulated by a cosine,
$`t \mapsto \zeta(t) \cos(k t + \theta)`, is
$`\zeta'' \cos(k t + \theta) - 2 k \zeta' \sin(k t + \theta) - k^2 \zeta \cos(k t + \theta)`. -/
theorem iteratedDeriv_two_mul_cos {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 2 ζ) (k θ t : ℝ) :
    iteratedDeriv 2 (fun t => ζ t * cos (k * t + θ)) t =
      iteratedDeriv 2 ζ t * cos (k * t + θ) -
        2 * k * (deriv ζ t * sin (k * t + θ)) - k ^ 2 * (ζ t * cos (k * t + θ)) := by
  have hζ1 : Differentiable ℝ ζ := hζ.differentiable two_ne_zero
  have hζ2 : Differentiable ℝ (deriv ζ) :=
    (hζ.iterate_deriv' 1 1).differentiable one_ne_zero
  have hc (t : ℝ) : HasDerivAt (fun t => k * t + θ) k t := by
    simpa using ((hasDerivAt_id' t).const_mul k).add_const θ
  have hd : deriv (fun t => ζ t * cos (k * t + θ)) =
      fun t => deriv ζ t * cos (k * t + θ) - k * (ζ t * sin (k * t + θ)) := by
    ext t
    refine ((hζ1 t).hasDerivAt.mul (hc t).cos).deriv.trans ?_
    ring
  have hd2 := ((hζ2 t).hasDerivAt.mul (hc t).cos).sub
    (((hζ1 t).hasDerivAt.mul (hc t).sin).const_mul k)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, iteratedDeriv_succ, iteratedDeriv_one]
  refine hd2.deriv.trans ?_
  ring

/-- For $`k^2 < 1` and every real exponent {lean}`p`, the derivative in {lean}`k` of
$`(1 - k^2 \sin^2 \theta)^p` is $`-2 p k \sin^2 \theta (1 - k^2 \sin^2 \theta)^{p - 1}`. -/
theorem hasDerivAt_one_sub_sq_mul_sin_sq_rpow {k : ℝ} (hk : k ^ 2 < 1) (p θ : ℝ) :
    HasDerivAt (fun k ↦ (1 - k ^ 2 * sin θ ^ 2) ^ p)
      (-(2 * p * k * sin θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (p - 1))) k := by
  have h := (((hasDerivAt_pow 2 k).mul_const (sin θ ^ 2)).const_sub 1).rpow_const
    (p := p) (Or.inl (one_sub_mul_sin_sq_pos hk θ).ne')
  exact h.congr_deriv (by push_cast; ring)

/-- The derivative of {lean}`log (cos t)` is $`-\tan t` wherever the cosine is nonzero. -/
theorem deriv_log_cos {t : ℝ} (hc : cos t ≠ 0) :
    deriv (fun s : ℝ ↦ log (cos s)) t = -tan t := by
  simpa [Real.tan_eq_sin_div_cos, neg_div] using ((Real.hasDerivAt_cos t).log hc).deriv

/-- The second derivative of {lean}`log (cos t)` is {lean}`-(1 / cos t ^ 2)` wherever the cosine is
nonzero. -/
theorem iteratedDeriv_two_log_cos {t : ℝ} (hc : cos t ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ ↦ log (cos s)) t = -(1 / cos t ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hne : ∀ᶠ s in 𝓝 t, cos s ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hc
  have heq : deriv (fun s : ℝ ↦ log (cos s)) =ᶠ[𝓝 t] fun s ↦ -tan s :=
    hne.mono fun s hs ↦ deriv_log_cos hs
  rw [heq.deriv_eq]
  exact (Real.hasDerivAt_tan hc).neg.deriv

/-- Every iterated derivative of {name}`sin` has $`\|\cdot\|_+` at most $`1`. -/
theorem nnnorm_iteratedDeriv_sin_le_one (n : ℕ) (x : ℝ) : ‖iteratedDeriv n sin x‖₊ ≤ 1 := by
  simpa [← NNReal.coe_le_coe] using abs_iteratedDeriv_sin_le_one n x

/-- Every iterated Fréchet derivative of {name}`sin` has norm at most $`1`. -/
theorem norm_iteratedFDeriv_sin_le_one (n : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ n sin x‖ ≤ 1 := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using abs_iteratedDeriv_sin_le_one n x

/-- Every iterated derivative of {name}`sin` is $`1`-Lipschitz. -/
theorem lipschitzWith_iteratedDeriv_sin (n : ℕ) : LipschitzWith 1 (iteratedDeriv n sin) :=
  lipschitzWith_of_nnNorm_deriv_le (differentiable_iteratedDeriv_sin n) fun x ↦ by
    simpa [iteratedDeriv_succ] using nnnorm_iteratedDeriv_sin_le_one (n + 1) x

/-- Every iterated derivative of {name}`sin` changes sign under the shift by $`\pi`. -/
theorem iteratedDeriv_sin_add_pi (n : ℕ) (x : ℝ) :
    iteratedDeriv n sin (x + π) = -iteratedDeriv n sin x := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [sin_add_pi, cos_add_pi]

/-- Every iterated derivative of {name}`sin` attains the absolute value $`1`. -/
theorem exists_abs_iteratedDeriv_sin_eq_one (n : ℕ) : ∃ x, |iteratedDeriv n sin x| = 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨π / 2, by simp⟩
  · exact ⟨0, by simp⟩

/-- *Polar form along a curve.* Let {lean}`f`, {lean}`g`, {lean}`θ` be differentiable on
$`\mathbb{R}` with $`f^2 + g^2` nowhere zero and $`(f^2 + g^2) \theta' = f' g - f g'`, the
derivative of the angle of the point $`(g, f)`. If $`f = r \sin \theta` and $`g = r \cos \theta`
hold at one point {lean}`x₀`, with $`r = \sqrt{f^2 + g^2}`, then they hold everywhere. -/
theorem eq_sqrt_mul_sin_and_eq_sqrt_mul_cos_of_hasDerivAt {f g θ f' g' θ' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hθ : ∀ x, HasDerivAt θ (θ' x) x) (h : ∀ x, f x ^ 2 + g x ^ 2 ≠ 0)
    (hθ' : ∀ x, (f x ^ 2 + g x ^ 2) * θ' x = f' x * g x - f x * g' x) {x₀ : ℝ}
    (hf₀ : f x₀ = √(f x₀ ^ 2 + g x₀ ^ 2) * sin (θ x₀))
    (hg₀ : g x₀ = √(f x₀ ^ 2 + g x₀ ^ 2) * cos (θ x₀)) (x : ℝ) :
    f x = √(f x ^ 2 + g x ^ 2) * sin (θ x) ∧ g x = √(f x ^ 2 + g x ^ 2) * cos (θ x) := by
  have hr (y : ℝ) : √(f y ^ 2 + g y ^ 2) ≠ 0 :=
    sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) (h y).symm)
  have hr2 (y : ℝ) : √(f y ^ 2 + g y ^ 2) ^ 2 = f y ^ 2 + g y ^ 2 := sq_sqrt (by positivity)
  -- For every shift `α`, the function `(f cos (θ + α) - g sin (θ + α)) / r` is constant.
  have key (α y : ℝ) :
      (f y * cos (θ y + α) - g y * sin (θ y + α)) / √(f y ^ 2 + g y ^ 2) =
        (f x₀ * cos (θ x₀ + α) - g x₀ * sin (θ x₀ + α)) / √(f x₀ ^ 2 + g x₀ ^ 2) := by
    have hd (y : ℝ) := (((hf y).mul ((hθ y).add_const α).cos).sub
      ((hg y).mul ((hθ y).add_const α).sin)).div ((hf y).sqrt_sq_add_sq (hg y) (h y)) (hr y)
    refine is_const_of_deriv_eq_zero (f := fun y ↦
      (f y * cos (θ y + α) - g y * sin (θ y + α)) / √(f y ^ 2 + g y ^ 2))
      (fun y ↦ (hd y).differentiableAt) (fun y ↦ (hd y).deriv.trans ?_) y x₀
    have h1 := hθ' y
    have h2 := hr2 y
    have h3 := hr y
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination (cos (θ y + α) * f' y - sin (θ y + α) * g' y) * h2 -
      (f y * sin (θ y + α) + g y * cos (θ y + α)) * (h1 + θ' y * h2)
  have hc := key 0 x
  have hs := key (-(π / 2)) x
  simp only [add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two] at hc hs
  rw [div_eq_div_iff (hr x) (hr x₀)] at hc hs
  have h5 := sin_sq_add_cos_sq (θ x₀)
  have h6 := sin_sq_add_cos_sq (θ x)
  -- At `x₀` the two constants are `0` and `1`.
  have hc' : f x * cos (θ x) - g x * sin (θ x) = 0 :=
    mul_right_cancel₀ (hr x₀) <| by
      linear_combination hc + √(f x ^ 2 + g x ^ 2) * (cos (θ x₀) * hf₀ - sin (θ x₀) * hg₀)
  have hs' : f x * sin (θ x) + g x * cos (θ x) = √(f x ^ 2 + g x ^ 2) :=
    mul_right_cancel₀ (hr x₀) <| by
      linear_combination hs + √(f x ^ 2 + g x ^ 2) *
        (sin (θ x₀) * hf₀ + cos (θ x₀) * hg₀ + √(f x₀ ^ 2 + g x₀ ^ 2) * h5)
  exact ⟨by linear_combination sin (θ x) * hs' + cos (θ x) * hc' - f x * h6,
    by linear_combination cos (θ x) * hs' - sin (θ x) * hc' - g x * h6⟩

end TauCeti

/-- *The chain rule for {name}`Real.arccos`.* If {lean}`f` has derivative {lean}`f'` at {lean}`x`
and $`f x \ne \pm1`, then $`y \mapsto \arccos(f(y))` has derivative
{lean}`-(1 / √(1 - f x ^ 2)) * f'` at {lean}`x`. The {name}`Real.arccos` counterpart of Mathlib's
{name}`HasDerivAt.arctan`. -/
theorem HasDerivAt.arccos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h₁ : f x ≠ -1)
    (h₂ : f x ≠ 1) : HasDerivAt (fun y ↦ Real.arccos (f y)) (-(1 / √(1 - f x ^ 2)) * f') x :=
  (Real.hasDerivAt_arccos h₁ h₂).comp x hf
