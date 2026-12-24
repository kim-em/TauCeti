/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.Hill
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second
import scripts.DocRoles

set_option doc.verso true

/-!
# Lamé's equation: Hill normalization, trigonometric and Dassios forms

For a real modulus $`k` with $`k^2 < 1` and real $`\nu`, *Lamé's equation* in Jacobi form
(DLMF 29.2.1) is

$`w''(z) + (h - \nu(\nu + 1) k^2 sn^2(z, k)) w(z) = 0`,

that is, Hill's equation $`w'' + (h + Q) w = 0` with the coefficient
$`Q(z) = -\nu(\nu + 1) k^2 sn^2(z, k)`, here {forward_lean (ns := TauCeti)}`lamePotential ν k z`.
Changes of the independent variable turn it into other forms of the same equation.

## Main results

* {forward (full := TauCeti.lamePotential_zero_modulus)}`lamePotential_zero_modulus`,
  {forward (full := TauCeti.lamePotential_zero_right)}`lamePotential_zero_right`,
  {forward (full := TauCeti.lamePotential_zero_left)}`lamePotential_zero_left`,
  {forward (full := TauCeti.lamePotential_neg_one)}`lamePotential_neg_one`: the coefficient vanishes
  at $`k = 0`, at $`x = 0`, and for $`\nu = 0` and $`\nu = -1`.
* {forward (full := TauCeti.continuous_lamePotential)}`continuous_lamePotential` and
  {forward (full := TauCeti.lamePotential_periodic_two_mul_legendreK)}`lamePotential_periodic_two_mul_legendreK`:
  the Lamé potential is continuous and, for $`k^2 < 1`, has period
  $`2 \cdot \operatorname{legendreK}(k)`.
* {forward (full := TauCeti.lamePotential_neg)}`lamePotential_neg`,
  {forward (full := TauCeti.lamePotential_even)}`lamePotential_even`, and
  {forward (full := TauCeti.lamePotential_legendreK_sub)}`lamePotential_legendreK_sub`: the Lamé
  potential is even for every real modulus and symmetric about $`\operatorname{legendreK}(k)` when
  $`k^2 < 1`.
* {forward (full := TauCeti.continuous_lameHillPotential)}`continuous_lameHillPotential` and
  {forward (full := TauCeti.lameHillPotential_periodic)}`lameHillPotential_periodic`: the rescaled
  potential is continuous and, for $`k^2 < 1`, has period $`\pi`.
  {forward (full := TauCeti.isHillSolution_lameHillPotential_iff)}`isHillSolution_lameHillPotential_iff`
  gives the solution equivalence under rescaling, with eigenvalue multiplied by
  {forward_lean (ns := TauCeti)}`lameScale k`.
* {forward (full := TauCeti.lame_jacobi_form_eq_trigonometric_form)}`lame_jacobi_form_eq_trigonometric_form`:
  for $`k^2 < 1` and $`w(z) = W(\pi/2 - am(z, k))` (DLMF 29.2.5, so that $`\cos \varphi = sn z`),
  with $`W` differentiable near $`\varphi = \pi/2 - am(z, k)` and $`W'` differentiable at
  $`\varphi`, the left side of Lamé's equation at $`z` equals the left side
  $`(1 - k^2 \cos^2 \varphi) W'' + k^2 \cos \varphi \sin \varphi W' + (h - \nu(\nu + 1) k^2 \cos^2 \varphi) W`
  of the trigonometric form (DLMF 29.2.4) at $`\varphi`. So the two equations have the same
  solutions under this change of variables.
* {forward (full := TauCeti.sq_mul_lame_jacobi_form_eq_dassios_form)}`sq_mul_lame_jacobi_form_eq_dassios_form`:
  for $`k^2 < 1` and $`w(z) = E(x)` with $`x = h_3 sn(z, k)`, $`h_3 = k h_2`, $`E` differentiable
  near $`x` and $`E'` differentiable at $`x`, $`h_2^2` times the left side of Lamé's equation at
  $`z` equals the left side
  $`(x^2 - h_3^2)(x^2 - h_2^2) E'' + x(2x^2 - h_3^2 - h_2^2) E' + (-\nu(\nu + 1) x^2 + h_2^2 h) E`
  of Dassios's form at $`x`.
* {forward (full := TauCeti.lame_dassios_form)}`lame_dassios_form`: if $`E` is $`C^2` on
  $`(-h_3, h_3)`, $`0 < h_3 < h_2`, and solves Dassios's form
  $`(x^2 - h_3^2)(x^2 - h_2^2) E'' + x(2x^2 - h_3^2 - h_2^2) E' + (-\nu(\nu + 1) x^2 + B) E = 0`
  there, then $`w(z) = E(h_3 sn(z, k))` with $`k = h_3/h_2` solves Lamé's equation with
  $`h = B/h_2^2` on $`(-K, K)`.

The trigonometric form relates Lamé's equation to its form in the angle $`\varphi`, and Dassios's
form to the separated equation of ellipsoidal coordinates, where $`x` ranges over $`(-h_3, h_3)`,
the signed range of the smallest ellipsoidal coordinate used in this change of variable. Both rest
on $`sn^2 + cn^2 = 1` and $`dn^2 + k^2 sn^2 = 1`.

The trigonometric form follows lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`),
file DLMF/Lame/DifferentialEquations.lean, lemma on composing Lamé solutions with the amplitude
substitution (Real.isLameSolution_comp_lamePhi there), by Bastiaan J. Braams.

## References

* NIST _Digital Library of Mathematical Functions_, §29.2, {url}`https://dlmf.nist.gov/29.2`.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, §23.4.
* G. Dassios, _Ellipsoidal Harmonics_, Cambridge University Press, 2012, §2.4, (2.63), and
  Appendix E.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn jacobiAm legendreK)

/-- The coefficient $`Q(x) = -\nu(\nu + 1) k^2 sn^2(x, k)` of Lamé's equation, so that Lamé's
equation $`w'' + (h - \nu(\nu + 1) k^2 sn^2(x, k)) w = 0` (DLMF 29.2.1) is Hill's equation
$`w'' + (h + Q(x)) w = 0`. -/
def lamePotential (ν k x : ℝ) : ℝ :=
  -(ν * (ν + 1) * k ^ 2 * jacobiSn k x ^ 2)

/-- The defining formula of {name}`lamePotential`. -/
theorem lamePotential_def (ν k x : ℝ) :
    lamePotential ν k x = -(ν * (ν + 1) * k ^ 2 * jacobiSn k x ^ 2) := (rfl)

/-- The Lamé potential is continuous for every real modulus {lean}`k`. -/
theorem continuous_lamePotential (ν k : ℝ) : Continuous (lamePotential ν k) := by
  rw [funext (lamePotential_def ν k)]
  exact (continuous_const.mul ((Real.continuous_jacobiSn k).pow 2)).neg

/-- For $`k^2 < 1`, the Lamé potential has period {lean}`2 * legendreK k`, since
{lean}`jacobiSn k` changes sign under that shift. -/
theorem lamePotential_periodic_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (ν : ℝ) :
    Function.Periodic (lamePotential ν k) (2 * legendreK k) := by
  intro x
  simp only [lamePotential_def, Real.jacobiSn_antiperiodic hk _, neg_sq]

/-- Negating the argument leaves the Lamé potential unchanged for every real modulus {lean}`k`. -/
@[simp]
theorem lamePotential_neg (ν k x : ℝ) : lamePotential ν k (-x) = lamePotential ν k x := by
  simp only [lamePotential_def, Real.jacobiSn_neg, neg_sq]

/-- The Lamé potential is even for every real modulus {lean}`k`. -/
theorem lamePotential_even (ν k : ℝ) : Function.Even (lamePotential ν k) :=
  fun x ↦ lamePotential_neg ν k x

/-- For $`k^2 < 1`, the Lamé potential is symmetric about {lean}`legendreK k`. -/
theorem lamePotential_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (ν x : ℝ) :
    lamePotential ν k (legendreK k - x) = lamePotential ν k (legendreK k + x) := by
  have hreflect : 2 * legendreK k - (legendreK k + x) = legendreK k - x := by ring
  calc
    lamePotential ν k (legendreK k - x) =
        lamePotential ν k (-(legendreK k + x)) := by
      rw [← hreflect, (lamePotential_periodic_two_mul_legendreK hk ν).sub_eq']
    _ = lamePotential ν k (legendreK k + x) := lamePotential_even ν k _

/-- At modulus $`0` the coefficient of Lamé's equation vanishes. -/
@[simp]
theorem lamePotential_zero_modulus (ν x : ℝ) : lamePotential ν 0 x = 0 := by
  simp [lamePotential_def]

/-- At $`x = 0` the coefficient of Lamé's equation vanishes, since $`\operatorname{sn}(0) = 0`. -/
@[simp]
theorem lamePotential_zero_right (ν k : ℝ) : lamePotential ν k 0 = 0 := by
  simp [lamePotential_def]

/-- For degree $`\nu = 0` the coefficient of Lamé's equation vanishes. -/
@[simp]
theorem lamePotential_zero_left (k x : ℝ) : lamePotential 0 k x = 0 := by
  simp [lamePotential_def]

/-- For degree $`\nu = -1` the coefficient of Lamé's equation vanishes. -/
@[simp]
theorem lamePotential_neg_one (k x : ℝ) : lamePotential (-1) k x = 0 := by
  simp [lamePotential_def]

/-- The period- and eigenvalue-normalization factor for the Lamé equation in Hill form. -/
def lameScale (k : ℝ) : ℝ :=
  (2 * legendreK k / π) ^ 2

/-- The factor {lean}`lameScale k` is the square of the argument rescaling $`2K/\pi`. -/
@[simp]
theorem lameScale_def (k : ℝ) : lameScale k = (2 * legendreK k / π) ^ 2 := (rfl)

/-- The Hill potential obtained from {name}`lamePotential` by scaling the argument by $`2K/\pi`
and the coefficient by {lean}`lameScale k`, with {forward_lean}`K = legendreK k`. -/
def lameHillPotential (ν k x : ℝ) : ℝ :=
  lameScale k * lamePotential ν k (2 * legendreK k / π * x)

/-- Evaluate the normalized Hill potential at {lean}`x` using {name}`lamePotential` at the rescaled
point. -/
@[simp]
theorem lameHillPotential_apply (ν k x : ℝ) :
    lameHillPotential ν k x = lameScale k * lamePotential ν k (2 * legendreK k / π * x) := (rfl)

/-- Express the normalized Hill potential as a rescaling of the argument and coefficient
of {name}`lamePotential`. -/
theorem lameHillPotential_eq (ν k : ℝ) :
    lameHillPotential ν k = fun x ↦ lameScale k * lamePotential ν k (2 * legendreK k / π * x) :=
  funext (lameHillPotential_apply ν k)

/-- The Hill-normalized Lamé potential is continuous for every real {lean}`k`. -/
theorem continuous_lameHillPotential (ν k : ℝ) : Continuous (lameHillPotential ν k) := by
  rw [lameHillPotential_eq]
  exact continuous_const.mul ((continuous_lamePotential ν k).comp
    (continuous_const.mul continuous_id))

/-- For $`k^2 < 1`, the Hill-normalized Lamé potential is $`\pi`-periodic. -/
theorem lameHillPotential_periodic {k : ℝ} (hk : k ^ 2 < 1) (ν : ℝ) :
    Function.Periodic (lameHillPotential ν k) π := by
  intro x
  have hshift : 2 * legendreK k / π * (x + π) =
      2 * legendreK k / π * x + 2 * legendreK k := by
    rw [mul_add, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [lameHillPotential_apply, lameHillPotential_apply, hshift,
    lamePotential_periodic_two_mul_legendreK hk ν (2 * legendreK k / π * x)]

/-- For $`k^2 < 1`, rescaling the argument by $`2K/\pi` in Lamé’s equation (DLMF 29.2.1)
is equivalent to solving Hill’s equation for {name}`lameHillPotential` with eigenvalue scaled by
{lean}`lameScale k`, where {forward_lean}`K = legendreK k`. -/
-- Match the normalized equation before simp expands the scale factor.
@[simp↓]
theorem isHillSolution_lameHillPotential_iff {k ν : ℝ} {h : ℂ} {w : ℝ → ℂ} (hk : k ^ 2 < 1) :
    IsHillSolution (lameHillPotential ν k) ((lameScale k : ℂ) * h)
        (fun x ↦ w (2 * legendreK k / π * x)) ↔ IsHillSolution (lamePotential ν k) h w := by
  rw [lameHillPotential_eq, lameScale_def, Complex.ofReal_pow]
  exact isHillSolution_comp_const_mul_iff
    (div_pos (mul_pos two_pos (Real.legendreK_pos hk)) Real.pi_pos).ne'

/-- *The trigonometric form of Lamé's equation* (DLMF 29.2.4–29.2.5), pointwise: for a modulus with
$`k^2 < 1` and {lean}`W` differentiable near $`\varphi = \pi/2 - am(z, k)` with $`W'` differentiable
at $`\varphi`, the left side $`w'' + (h + Q) w` of Lamé's equation for $`w(z) = W(\pi/2 - am(z, k))`
at {lean}`z` equals the left side
$`(1 - k^2 \cos^2 \varphi) W'' + k^2 \cos \varphi \sin \varphi W' + (h - \nu(\nu + 1) k^2 \cos^2 \varphi) W`
of the trigonometric form at $`\varphi`. In particular $`w` solves Lamé's equation at {lean}`z`
exactly when {lean}`W` solves the trigonometric form at $`\varphi`. The proof follows lean-DLMF's
lemma on composing Lamé solutions with the amplitude substitution (Real.isLameSolution_comp_lamePhi
there) (by Bastiaan J. Braams). -/
theorem lame_jacobi_form_eq_trigonometric_form {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ) {W : ℝ → ℝ}
    {z : ℝ} (hW : ∀ᶠ y in 𝓝 (π / 2 - jacobiAm k z), DifferentiableAt ℝ W y)
    (hW' : DifferentiableAt ℝ (deriv W) (π / 2 - jacobiAm k z)) :
    deriv (deriv fun z ↦ W (π / 2 - jacobiAm k z)) z +
        (h + lamePotential ν k z) * W (π / 2 - jacobiAm k z) =
      (1 - k ^ 2 * Real.cos (π / 2 - jacobiAm k z) ^ 2) * deriv (deriv W) (π / 2 - jacobiAm k z) +
        k ^ 2 * Real.cos (π / 2 - jacobiAm k z) * Real.sin (π / 2 - jacobiAm k z) *
          deriv W (π / 2 - jacobiAm k z) +
        (h - ν * (ν + 1) * k ^ 2 * Real.cos (π / 2 - jacobiAm k z) ^ 2) *
          W (π / 2 - jacobiAm k z) := by
  set φ : ℝ → ℝ := fun y ↦ π / 2 - jacobiAm k y with hφ_def
  have hφ (y : ℝ) : HasDerivAt φ (-jacobiDn k y) y := (Real.hasDerivAt_jacobiAm hk y).const_sub _
  have hdφ : deriv φ = fun y ↦ -jacobiDn k y := funext fun y ↦ (hφ y).deriv
  have hdφ' : HasDerivAt (deriv φ) (k ^ 2 * jacobiSn k z * jacobiCn k z) z := by
    rw [hdφ]
    convert (Real.hasDerivAt_jacobiDn hk z).neg using 1
    ring
  rw [(hasDerivAt_deriv_comp (.of_forall fun y ↦ (hφ y).differentiableAt)
    ((hφ z).continuousAt.tendsto.eventually hW) hdφ'.differentiableAt hW').deriv, hdφ'.deriv, hdφ,
    smul_eq_mul, smul_eq_mul]
  have hcos : Real.cos (φ z) = jacobiSn k z := by
    rw [hφ_def, Real.cos_pi_div_two_sub, Real.jacobiSn_def]
  have hsin : Real.sin (φ z) = jacobiCn k z := by
    rw [hφ_def, Real.sin_pi_div_two_sub, Real.jacobiCn_def]
  rw [hcos, hsin, lamePotential_def, neg_sq, Real.jacobiDn_sq hk.le]
  ring

/-- *Dassios's form of Lamé's equation* (Dassios (2.63)), pointwise: for a modulus with $`k^2 < 1`,
real {lean}`h₂`, and {lean}`E` differentiable near $`x = k h_2 sn(z, k)` with $`E'` differentiable
at $`x`, $`h_2^2` times the left side $`w'' + (h + Q) w` of Lamé's equation for
$`w(z) = E(k h_2 sn(z, k))` at {lean}`z` equals the left side
$`(x^2 - h_3^2)(x^2 - h_2^2) E'' + x(2x^2 - h_3^2 - h_2^2) E' + (-\nu(\nu + 1) x^2 + h_2^2 h) E` of
Dassios's form at $`x`, with $`h_3 = k h_2`. -/
theorem sq_mul_lame_jacobi_form_eq_dassios_form {k : ℝ} (hk : k ^ 2 < 1) (h₂ ν h : ℝ) {E : ℝ → ℝ}
    {z : ℝ} (hE : ∀ᶠ y in 𝓝 (k * h₂ * jacobiSn k z), DifferentiableAt ℝ E y)
    (hE' : DifferentiableAt ℝ (deriv E) (k * h₂ * jacobiSn k z)) :
    h₂ ^ 2 * (deriv (deriv fun y ↦ E (k * h₂ * jacobiSn k y)) z +
        (h + lamePotential ν k z) * E (k * h₂ * jacobiSn k z)) =
      ((k * h₂ * jacobiSn k z) ^ 2 - (k * h₂) ^ 2) * ((k * h₂ * jacobiSn k z) ^ 2 - h₂ ^ 2) *
          deriv (deriv E) (k * h₂ * jacobiSn k z) +
        k * h₂ * jacobiSn k z * (2 * (k * h₂ * jacobiSn k z) ^ 2 - (k * h₂) ^ 2 - h₂ ^ 2) *
          deriv E (k * h₂ * jacobiSn k z) +
        (-(ν * (ν + 1)) * (k * h₂ * jacobiSn k z) ^ 2 + h₂ ^ 2 * h) *
          E (k * h₂ * jacobiSn k z) := by
  set φ : ℝ → ℝ := fun y ↦ k * h₂ * jacobiSn k y with hφ_def
  have hφ (y : ℝ) : HasDerivAt φ (k * h₂ * (jacobiCn k y * jacobiDn k y)) y :=
    (Real.hasDerivAt_jacobiSn hk y).const_mul (k * h₂)
  have hdφ : deriv φ = fun y ↦ k * h₂ * (jacobiCn k y * jacobiDn k y) :=
    funext fun y ↦ (hφ y).deriv
  have hdφ' : HasDerivAt (deriv φ)
      (k * h₂ * (-jacobiSn k z * (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k z ^ 2))) z := by
    rw [hdφ]
    exact (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk z).const_mul (k * h₂)
  rw [(hasDerivAt_deriv_comp (.of_forall fun y ↦ (hφ y).differentiableAt)
    ((hφ z).continuousAt.tendsto.eventually hE) hdφ'.differentiableAt hE').deriv, hdφ'.deriv,
    (hφ z).deriv, smul_eq_mul, smul_eq_mul, lamePotential_def, hφ_def]
  beta_reduce
  -- `(sn′)² = (1 − sn²)(1 − k² sn²)` gives the coefficient of `E''`; the others are algebra
  have hsq := Real.deriv_jacobiSn_sq hk z
  rw [(Real.hasDerivAt_jacobiSn hk z).deriv] at hsq
  linear_combination deriv (deriv E) (k * h₂ * jacobiSn k z) * (k ^ 2 * h₂ ^ 4) * hsq

/-- *Dassios's form of Lamé's equation* (Dassios (2.63)): if {lean}`E` is twice continuously
differentiable on $`(-h_3, h_3)`, $`0 < h_3 < h_2`, and solves
$`(x^2 - h_3^2)(x^2 - h_2^2) E'' + x(2x^2 - h_3^2 - h_2^2) E' + (-\nu(\nu + 1) x^2 + B) E = 0`
there, then $`w(z) = E(h_3 sn(z, k))` with $`k = h_3/h_2` solves Lamé's equation with $`h = B/h_2^2`
on $`(-K, K)`. -/
theorem lame_dassios_form {h₂ h₃ : ℝ} (h₃pos : 0 < h₃) (h₃₂ : h₃ < h₂) (ν B : ℝ) {E : ℝ → ℝ}
    (hE : ContDiffOn ℝ 2 E (Ioo (-h₃) h₃))
    (hEq : ∀ x ∈ Ioo (-h₃) h₃, (x ^ 2 - h₃ ^ 2) * (x ^ 2 - h₂ ^ 2) * deriv (deriv E) x +
      x * (2 * x ^ 2 - h₃ ^ 2 - h₂ ^ 2) * deriv E x + (-(ν * (ν + 1)) * x ^ 2 + B) * E x = 0) :
    let k := h₃ / h₂
    let w : ℝ → ℝ := fun z => E (h₃ * jacobiSn k z)
    ∀ z ∈ Ioo (-legendreK k) (legendreK k),
      deriv (deriv w) z + (B / h₂ ^ 2 + lamePotential ν k z) * w z = 0 := by
  intro k _ z hz
  have hh₂ : 0 < h₂ := h₃pos.trans h₃₂
  have hk0 : 0 < k := div_pos h₃pos hh₂
  have hk1 : k < 1 := (div_lt_one hh₂).2 h₃₂
  have hk : k ^ 2 < 1 := by nlinarith
  have hkh : k * h₂ = h₃ := div_mul_cancel₀ h₃ hh₂.ne'
  -- the point `x = h₃ sn z` lies in `(−h₃, h₃)`
  have hx : h₃ * jacobiSn k z ∈ Ioo (-h₃) h₃ := by
    have h := (OrderIso.mulLeft₀ h₃ h₃pos).strictMono.mapsTo_Ioo (Real.mapsTo_jacobiSn_Ioo hk hz)
    simpa using h
  have hEx : ContDiffAt ℝ 2 E (h₃ * jacobiSn k z) := hE.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hid := sq_mul_lame_jacobi_form_eq_dassios_form hk h₂ ν (B / h₂ ^ 2) (E := E) (z := z)
    (by rw [hkh]; exact hEx.eventually_differentiableAt (by norm_num))
    (by rw [hkh]; exact hEx.differentiableAt_deriv_two)
  rw [hkh, mul_div_cancel₀ B (pow_ne_zero 2 hh₂.ne')] at hid
  exact (mul_eq_zero.1 (hid.trans (hEq _ hx))).resolve_left (pow_ne_zero 2 hh₂.ne')

end TauCeti
