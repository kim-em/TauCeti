/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The trigonometric and Jacobi forms of Heun's equation

Under the substitutions $`z = \sin^2 \theta` and $`z = sn^2(\zeta, k)`, Heun's equation (DLMF
31.2.1) becomes an equation in $`\theta` with trigonometric coefficients (DLMF 31.2.5–31.2.6) and an
equation in $`\zeta` with Jacobian elliptic coefficients (DLMF 31.2.7–31.2.8). Each is the
second-order chain rule, $`(w \circ \varphi)'' = \varphi'^2 w''(\varphi) + \varphi'' w'(\varphi)`,
followed by the identity $`\cos^2 = 1 - \sin^2` (respectively $`cn^2 = 1 - sn^2` and
$`dn^2 = 1 - k^2 sn^2`).

## Main results

* {forward}`TauCeti.IsHeunSolutionOn.deriv_deriv_comp`: for a solution $`w` of Heun's equation on a
  neighborhood of $`\varphi t` and a map $`\varphi` that is differentiable near $`t` with
  $`\varphi'` differentiable at $`t`, the second derivative of $`w \circ \varphi` at $`t` is
  $`\varphi'' w' - \varphi'^2 (P w' + Q w)`, with $`P` and $`Q` the coefficients of Heun's equation
  at $`\varphi t`.
* {forward}`TauCeti.heun_trigonometric_form`: if $`w` solves Heun's equation near $`\sin^2 \theta`
  and $`\sin \theta \ne 0`, $`\cos \theta \ne 0`, then $`W(\theta) = w(\sin^2 \theta)` satisfies
  $`W'' + ((2\gamma - 1) \cot \theta - (2\delta - 1) \tan \theta - \varepsilon \sin 2\theta/(a - \sin^2 \theta)) W'`
  $`+ 4(\alpha\beta \sin^2 \theta - q)/(a - \sin^2 \theta) W = 0` at $`\theta` (DLMF 31.2.6). At a
  point where $`\sin^2 \theta = a` the two terms with the denominator $`a - \sin^2 \theta` are $`0`
  by Lean's convention $`x / 0 = 0`, and the equation still holds there, because Heun's equation at
  $`z = a` is read with the same convention.
* {forward}`TauCeti.heun_jacobi_form`: for a real modulus $`k \ne 0` with $`k^2 < 1` and
  $`a = k^{-2}`, if $`w` solves Heun's equation near $`sn^2(\zeta, k)` and $`sn(\zeta, k) \ne 0`,
  $`cn(\zeta, k) \ne 0`, then $`W(\zeta) = w(sn^2(\zeta, k))` satisfies
  $`W'' + ((2\gamma - 1) cn dn/sn - (2\delta - 1) sn dn/cn - (2\varepsilon - 1) k^2 sn cn/dn) W'`
  $`+ 4k^2(\alpha\beta sn^2 - q) W = 0` at $`\zeta` (DLMF 31.2.8); this covers every
  $`\zeta \in (0, K(k))`.

## References

* A. Ronveaux (ed.), _Heun's Differential Equations_, Oxford University Press, 1995, Part A, §2.4,
  (2.4.19)–(2.4.20), pp. 21–24.
* _NIST Digital Library of Mathematical Functions_, equations 31.2.5–31.2.8.

The trigonometric form is adapted from the source's trigonometric-form lemma for Heun's equation in
B. Braams' lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Heun/Basic/Equation.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Heun/Basic/Equation.lean), restated pointwise.
-/

open Filter Complex
open scoped Topology

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn)

variable {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}

/-- *Change of the independent variable in Heun's equation.* Let {lean}`w` solve Heun's equation on
a neighborhood of {lean}`φ t`, where {lean}`φ` is differentiable near {lean}`t` (over a field
{lean}`𝕜` acting on $`\mathbb{C}`) and $`\varphi'` is differentiable at {lean}`t`. Then the second
derivative of $`w \circ \varphi` at {lean}`t` is
$`\varphi''(t) w'(z) - \varphi'(t)^2 (P(z) w'(z) + Q(z) w(z))` with $`z = \varphi t`, where
$`P(z) = \gamma/z + \delta/(z - 1) + \varepsilon/(z - a)` and
$`Q(z) = (\alpha\beta z - q)/(z(z - 1)(z - a))` are the coefficients of Heun's equation (read with
$`x / 0 = 0` at the singular points). -/
public theorem IsHeunSolutionOn.deriv_deriv_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {φ : 𝕜 → ℂ} {t : 𝕜} (hw : IsHeunSolutionOn a q α β γ δ w U)
    (hU : U ∈ 𝓝 (φ t)) (hφ : ∀ᶠ s in 𝓝 t, DifferentiableAt 𝕜 φ s)
    (hφ' : DifferentiableAt 𝕜 (deriv φ) t) :
    deriv (deriv fun s ↦ w (φ s)) t = deriv (deriv φ) t * deriv w (φ t) -
      deriv φ t ^ 2 * ((γ / φ t + δ / (φ t - 1) + heunEps α β γ δ / (φ t - a)) * deriv w (φ t)
        + (α * β * φ t - q) / (φ t * (φ t - 1) * (φ t - a)) * w (φ t)) := by
  have han := hw.differentiableOn.analyticAt hU
  have hchain := hasDerivAt_deriv_comp hφ
    ((hφ.self_of_nhds.continuousAt.eventually han.eventually_analyticAt).mono
      fun _ hs ↦ hs.differentiableAt) hφ' han.deriv.differentiableAt
  rw [hchain.deriv, smul_eq_mul, smul_eq_mul]
  linear_combination deriv φ t ^ 2 * hw.eq (mem_of_mem_nhds hU)

/-- *The trigonometric form of Heun's equation* (DLMF 31.2.5–31.2.6; Ronveaux Part A,
(2.4.19)–(2.4.20)). If {lean}`w` solves Heun's equation on a neighborhood of $`\sin^2 \theta`, with
{lean}`sin θ ≠ 0` and {lean}`cos θ ≠ 0`, then $`W(\theta) = w(\sin^2 \theta)` satisfies
$`W'' + ((2\gamma - 1) \cot \theta - (2\delta - 1) \tan \theta - \varepsilon \sin 2\theta/(a - \sin^2 \theta)) W'`
$`+ 4(\alpha\beta \sin^2 \theta - q)/(a - \sin^2 \theta) W = 0` at {lean}`θ`, where
$`\varepsilon = \alpha + \beta + 1 - \gamma - \delta`. When $`\sin^2 \theta = a`, both sides of the
computation use $`x / 0 = 0` (here and in Heun's equation at $`z = a`), and the identity still
holds. -/
public theorem heun_trigonometric_form {θ : ℂ} (hU : U ∈ 𝓝 (sin θ ^ 2))
    (hw : IsHeunSolutionOn a q α β γ δ w U) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    let W := fun θ : ℂ ↦ w (sin θ ^ 2)
    deriv (deriv W) θ
      + ((2 * γ - 1) * (cos θ / sin θ) - (2 * δ - 1) * (sin θ / cos θ)
        - heunEps α β γ δ * sin (2 * θ) / (a - sin θ ^ 2)) * deriv W θ
      + 4 * (α * β * sin θ ^ 2 - q) / (a - sin θ ^ 2) * W θ = 0 := by
  intro W
  have hφ (θ : ℂ) : HasDerivAt (fun θ ↦ sin θ ^ 2) (2 * sin θ * cos θ) θ := by
    simpa using (hasDerivAt_sin θ).fun_pow 2
  have hφd : deriv (fun θ : ℂ ↦ sin θ ^ 2) = fun θ ↦ 2 * sin θ * cos θ :=
    funext fun θ ↦ (hφ θ).deriv
  have hφ' : HasDerivAt (fun θ ↦ 2 * sin θ * cos θ) (2 * (cos θ ^ 2 - sin θ ^ 2)) θ := by
    convert ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).const_mul 2 using 1
    · exact funext fun θ ↦ mul_assoc _ _ _
    · ring
  have h2 := hw.deriv_deriv_comp (φ := fun θ ↦ sin θ ^ 2) hU
    (.of_forall fun θ ↦ (hφ θ).differentiableAt) (hφd ▸ hφ'.differentiableAt)
  rw [hφd, hφ'.deriv] at h2
  have h1 : deriv W θ = 2 * sin θ * cos θ * deriv w (sin θ ^ 2) := by
    have h := deriv.scomp θ ((hw.differentiableOn.analyticAt hU).differentiableAt)
      (hφ θ).differentiableAt
    rw [(hφ θ).deriv, smul_eq_mul] at h
    exact h
  -- Write the denominators `z - 1` and `z - a` through `cos² θ` and `a - z`; the terms with the
  -- denominator `a - z` are then multiples of the atom `(a - z)⁻¹`, so no case split on
  -- `z = a` is needed.
  have e1 : sin θ ^ 2 - 1 = -cos θ ^ 2 := by linear_combination sin_sq_add_cos_sq θ
  have e2 : sin θ ^ 2 - a = -(a - sin θ ^ 2) := by ring
  simp only [W, h1, h2, e1, e2, sin_two_mul, div_eq_mul_inv, mul_inv, inv_neg]
  field_simp
  ring

/-- *The Jacobi form of Heun's equation* (DLMF 31.2.7–31.2.8; Ronveaux Part A, §2.4). Let $`k \ne 0`
be a real modulus with $`k^2 < 1` and $`a = k^{-2}`. If {lean}`w` solves Heun's equation on a
neighborhood of $`sn^2(\zeta, k)`, with $`sn(\zeta, k) \ne 0` and $`cn(\zeta, k) \ne 0` (for
instance for $`\zeta \in (0, K(k))`), then $`W(\zeta) = w(sn^2(\zeta, k))` satisfies
$`W'' + ((2\gamma - 1) cn dn/sn - (2\delta - 1) sn dn/cn - (2\varepsilon - 1) k^2 sn cn/dn) W'`
$`+ 4k^2(\alpha\beta sn^2 - q) W = 0` at {lean}`ζ`, where
$`\varepsilon = \alpha + \beta + 1 - \gamma - \delta`.
-/
public theorem heun_jacobi_form {k : ℝ} (hk : k ^ 2 < 1) (hk₀ : k ≠ 0) {ζ : ℝ}
    (hU : U ∈ 𝓝 ((jacobiSn k ζ : ℂ) ^ 2))
    (hw : IsHeunSolutionOn ((k : ℂ) ^ 2)⁻¹ q α β γ δ w U)
    (hs : jacobiSn k ζ ≠ 0) (hc : jacobiCn k ζ ≠ 0) :
    let W := fun ζ : ℝ ↦ w ((jacobiSn k ζ : ℂ) ^ 2)
    deriv (deriv W) ζ
      + ((2 * γ - 1) * (jacobiCn k ζ * jacobiDn k ζ / jacobiSn k ζ)
        - (2 * δ - 1) * (jacobiSn k ζ * jacobiDn k ζ / jacobiCn k ζ)
        - (2 * heunEps α β γ δ - 1) * k ^ 2 * (jacobiSn k ζ * jacobiCn k ζ / jacobiDn k ζ))
          * deriv W ζ
      + 4 * k ^ 2 * (α * β * jacobiSn k ζ ^ 2 - q) * W ζ = 0 := by
  intro W
  set φ : ℝ → ℂ := fun v ↦ (jacobiSn k v : ℂ) ^ 2 with hφdef
  have hφ (v : ℝ) : HasDerivAt φ (2 * jacobiSn k v * (jacobiCn k v * jacobiDn k v) : ℝ) v := by
    simpa only [hφdef, Complex.ofReal_pow] using (Real.hasDerivAt_jacobiSn_sq hk v).ofReal_comp
  have hφ' : deriv φ = fun v ↦ ((2 * jacobiSn k v * (jacobiCn k v * jacobiDn k v) : ℝ) : ℂ) :=
    funext fun v ↦ (hφ v).deriv
  have hφ'' : HasDerivAt (deriv φ) (2 * (1 - 2 * (1 + k ^ 2) * jacobiSn k ζ ^ 2
      + 3 * k ^ 2 * (jacobiSn k ζ ^ 2) ^ 2) : ℝ) ζ := by
    have h := (Real.hasDerivAt_deriv_jacobiSn_sq hk ζ).ofReal_comp
    rwa [funext fun v ↦ (Real.hasDerivAt_jacobiSn_sq hk v).deriv, ← hφ'] at h
  have h2 := hw.deriv_deriv_comp (φ := φ) hU (.of_forall fun v ↦ (hφ v).differentiableAt)
    hφ''.differentiableAt
  rw [hφ''.deriv, (hφ ζ).deriv] at h2
  have h1 : deriv W ζ = (2 * jacobiSn k ζ * (jacobiCn k ζ * jacobiDn k ζ) : ℝ) *
      deriv w (φ ζ) := by
    have h := deriv.scomp ζ ((hw.differentiableOn.analyticAt hU).differentiableAt)
      (hφ ζ).differentiableAt
    rw [(hφ ζ).deriv, smul_eq_mul] at h
    exact h
  have hd : (jacobiDn k ζ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.jacobiDn_pos hk ζ).ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk₀
  have e1 : (jacobiSn k ζ : ℂ) ^ 2 - 1 = -(jacobiCn k ζ : ℂ) ^ 2 := by
    exact_mod_cast by linear_combination Real.jacobiSn_sq_add_jacobiCn_sq k ζ
  have hd2 : (jacobiDn k ζ : ℂ) ^ 2 = 1 - (k : ℂ) ^ 2 * (jacobiSn k ζ : ℂ) ^ 2 := by
    exact_mod_cast Real.jacobiDn_sq hk.le ζ
  have e2 : (jacobiSn k ζ : ℂ) ^ 2 - ((k : ℂ) ^ 2)⁻¹ = -(jacobiDn k ζ : ℂ) ^ 2 / (k : ℂ) ^ 2 := by
    rw [hd2]
    field_simp
    ring
  have hcs : (jacobiSn k ζ : ℂ) ^ 2 + (jacobiCn k ζ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.jacobiSn_sq_add_jacobiCn_sq k ζ
  simp only [W, h1, h2, φ, e1, e2]
  push_cast
  field_simp
  linear_combination 2 * deriv w ((jacobiSn k ζ : ℂ) ^ 2) *
    (((k : ℂ) ^ 2 * (jacobiSn k ζ : ℂ) ^ 2 - (jacobiDn k ζ : ℂ) ^ 2) * hcs
      + (2 * (jacobiSn k ζ : ℂ) ^ 2 - 1) * hd2)

end TauCeti
