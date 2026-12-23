/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.Second
import scripts.DocRoles

set_option doc.verso true

/-!
# Fabry's transformation

For the equation $`w'' + f(z) w' + g(z) w = 0` in the complex domain, the substitution
$`z = t^2` together with the rescaling $`W(t) = \exp(c t^2 / 2) w(t^2)` gives the equation
$`W'' + F(t) W' + G(t) W = 0`, where

* $`F(t) = 2t (f(t^2) - c) - 1/t` ({forward (full := TauCeti.fabryFirstCoeff)}`fabryFirstCoeff`),
  and
* $`G(t) = 4t^2 (g(t^2) - (c/2) f(t^2) + c^2/4)`
  ({forward (full := TauCeti.fabrySecondCoeff)}`fabrySecondCoeff`).

This identity holds for every constant $`c` and every $`t \ne 0` at which $`w` is a holomorphic
solution near $`t^2`
({forward (full := TauCeti.deriv_deriv_fabryTransform_add_eq_zero)}`deriv_deriv_fabryTransform_add_eq_zero`).

Its use is at an irregular singularity of rank one at infinity. Suppose $`f(z) = \sum f_s z^{-s}`
and $`g(z) = \sum g_s z^{-s}` converge for $`|z| > a`, and $`c = f_0`. Then $`F` is a convergent
series in odd powers of $`t^{-1}` for $`|t| > \sqrt{a}`, starting at $`t^{-1}`
({forward (full := TauCeti.hasSum_fabryFirstCoeff)}`hasSum_fabryFirstCoeff`), so $`F_0 = 0`;
likewise $`t F(t)` is a series in even powers of $`t^{-1}`
({forward (full := TauCeti.hasSum_mul_fabryFirstCoeff)}`hasSum_mul_fabryFirstCoeff`). In general
$`G(t)` has the leading term $`(4g_0 - f_0^2) t^2` and is not a series in $`t^{-1}`. In the
degenerate case $`f_0^2 = 4g_0`, in which the characteristic equation
$`\lambda^2 + f_0\lambda + g_0 = 0` of the original equation has a double root, this term cancels
and $`G` is a convergent series in even powers of $`t^{-1}`, with constant term
$`G_0 = 4g_1 - 2f_0f_1`
({forward (full := TauCeti.hasSum_fabrySecondCoeff)}`hasSum_fabrySecondCoeff`), so $`G_1 = 0`. Hence
either $`G_0 \ne 0`, and the characteristic equation $`\lambda^2 + G_0 = 0` of the new equation has
two distinct roots; or $`G_0 = 0`, and then $`t^2 G(t)` is again a convergent series in $`t^{-1}`
({forward (full := TauCeti.hasSum_sq_mul_fabrySecondCoeff)}`hasSum_sq_mul_fabrySecondCoeff`), so
that, together with $`t F(t)`, infinity is a regular singularity of the new equation.

The transformed operator is $`4t^2 \exp(c t^2/2)` times the original operator evaluated at $`t^2`
({forward (full := TauCeti.deriv_deriv_fabryTransform_add_eq)}`deriv_deriv_fabryTransform_add_eq`),
so for $`t \ne 0` solutions correspond in both directions
({forward (full := TauCeti.deriv_deriv_fabryTransform_add_eq_zero_iff)}`deriv_deriv_fabryTransform_add_eq_zero_iff`);
$`w` is recovered from $`W` by cancelling the exponential factor
({forward (full := TauCeti.cexp_neg_mul_fabryTransform)}`cexp_neg_mul_fabryTransform`).

## References

* NIST Digital Library of Mathematical Functions, §2.7(ii), equation (2.7.19),
  {url}`https://dlmf.nist.gov/2.7.ii`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Chapter 7, §1.
-/

public section

open Filter Topology

namespace TauCeti

/-- Fabry's rescaling $`W(t) = \exp(c t^2 / 2) w(t^2)` of a function {lean}`w` of $`z = t^2`. -/
noncomputable def fabryTransform (c : ℂ) (w : ℂ → ℂ) (t : ℂ) : ℂ :=
  Complex.exp (c * t ^ 2 / 2) * w (t ^ 2)

theorem fabryTransform_apply (c : ℂ) (w : ℂ → ℂ) (t : ℂ) :
    fabryTransform c w t = Complex.exp (c * t ^ 2 / 2) * w (t ^ 2) := (rfl)

/-- The coefficient $`F(t) = 2t (f(t^2) - c) - 1/t` of $`W'` in the equation satisfied by
{forward_lean}`fabryTransform c w`. -/
noncomputable def fabryFirstCoeff (c : ℂ) (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  2 * t * (f (t ^ 2) - c) - t⁻¹

theorem fabryFirstCoeff_apply (c : ℂ) (f : ℂ → ℂ) (t : ℂ) :
    fabryFirstCoeff c f t = 2 * t * (f (t ^ 2) - c) - t⁻¹ := (rfl)

/-- The coefficient $`G(t) = 4t^2 (g(t^2) - (c/2) f(t^2) + c^2/4)` of $`W` in the equation satisfied
by {forward_lean}`fabryTransform c w`. -/
noncomputable def fabrySecondCoeff (c : ℂ) (f g : ℂ → ℂ) (t : ℂ) : ℂ :=
  4 * t ^ 2 * (g (t ^ 2) - c / 2 * f (t ^ 2) + c ^ 2 / 4)

theorem fabrySecondCoeff_apply (c : ℂ) (f g : ℂ → ℂ) (t : ℂ) :
    fabrySecondCoeff c f g t = 4 * t ^ 2 * (g (t ^ 2) - c / 2 * f (t ^ 2) + c ^ 2 / 4) := (rfl)

@[simp]
theorem fabryTransform_apply_zero (c : ℂ) (w : ℂ → ℂ) : fabryTransform c w 0 = w 0 := by
  simp [fabryTransform_apply]

/-- Fabry's rescaling is even in {lean}`t`. -/
@[simp]
theorem fabryTransform_apply_neg (c : ℂ) (w : ℂ → ℂ) (t : ℂ) :
    fabryTransform c w (-t) = fabryTransform c w t := by
  simp [fabryTransform_apply]

@[simp]
theorem fabryTransform_zero (c : ℂ) : fabryTransform c 0 = 0 := by
  funext t
  simp [fabryTransform_apply]

@[simp]
theorem fabryTransform_add (c : ℂ) (v w : ℂ → ℂ) :
    fabryTransform c (v + w) = fabryTransform c v + fabryTransform c w := by
  funext t
  simp only [fabryTransform_apply, Pi.add_apply]
  ring

@[simp]
theorem fabryTransform_smul (c a : ℂ) (w : ℂ → ℂ) :
    fabryTransform c (a • w) = a • fabryTransform c w := by
  funext t
  simp only [fabryTransform_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cancelling the exponential factor recovers $`w(t^2)` from Fabry's rescaling. -/
theorem cexp_neg_mul_fabryTransform (c : ℂ) (w : ℂ → ℂ) (t : ℂ) :
    Complex.exp (-(c * t ^ 2 / 2)) * fabryTransform c w t = w (t ^ 2) := by
  rw [fabryTransform_apply, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul]

/-- Fabry's rescaling of $`\exp(-c z / 2) v(z)` is $`v(t^2)`. -/
theorem fabryTransform_cexp_neg_mul (c : ℂ) (v : ℂ → ℂ) (t : ℂ) :
    fabryTransform c (fun z => Complex.exp (-(c * z / 2)) * v z) t = v (t ^ 2) := by
  rw [fabryTransform_apply, ← mul_assoc, ← Complex.exp_add, mul_div_assoc, add_neg_cancel,
    Complex.exp_zero, one_mul]

@[simp]
theorem fabryFirstCoeff_apply_zero (c : ℂ) (f : ℂ → ℂ) : fabryFirstCoeff c f 0 = 0 := by
  simp [fabryFirstCoeff_apply]

/-- The coefficient $`F` is odd in {lean}`t`. -/
@[simp]
theorem fabryFirstCoeff_apply_neg (c : ℂ) (f : ℂ → ℂ) (t : ℂ) :
    fabryFirstCoeff c f (-t) = -fabryFirstCoeff c f t := by
  simp only [fabryFirstCoeff_apply, even_two, Even.neg_pow, inv_neg]
  ring

@[simp]
theorem fabrySecondCoeff_apply_zero (c : ℂ) (f g : ℂ → ℂ) : fabrySecondCoeff c f g 0 = 0 := by
  simp [fabrySecondCoeff_apply]

/-- The coefficient $`G` is even in {lean}`t`. -/
@[simp]
theorem fabrySecondCoeff_apply_neg (c : ℂ) (f g : ℂ → ℂ) (t : ℂ) :
    fabrySecondCoeff c f g (-t) = fabrySecondCoeff c f g t := by
  simp [fabrySecondCoeff_apply]

/-- The first derivative of Fabry's rescaling. -/
theorem hasDerivAt_fabryTransform (c : ℂ) {w : ℂ → ℂ} {t : ℂ}
    (hw : DifferentiableAt ℂ w (t ^ 2)) :
    HasDerivAt (fabryTransform c w)
      (Complex.exp (c * t ^ 2 / 2) * (c * t * w (t ^ 2) + 2 * t * deriv w (t ^ 2))) t := by
  have hsq := hasDerivAt_pow 2 t
  have h := ((hsq.const_mul c).div_const 2).cexp.mul
    (hw.hasDerivAt.comp (h := fun s : ℂ => s ^ 2) t hsq)
  exact h.congr_deriv (by simp only [Function.comp_apply]; norm_num; ring)

/-- The first derivative of Fabry's rescaling, as a value of {name}`deriv`. -/
theorem deriv_fabryTransform (c : ℂ) {w : ℂ → ℂ} {t : ℂ} (hw : DifferentiableAt ℂ w (t ^ 2)) :
    deriv (fabryTransform c w) t =
      Complex.exp (c * t ^ 2 / 2) * (c * t * w (t ^ 2) + 2 * t * deriv w (t ^ 2)) :=
  (hasDerivAt_fabryTransform c hw).deriv

/-- Fabry's rescaling of a function analytic at $`t^2` is analytic at {lean}`t`. -/
theorem analyticAt_fabryTransform (c : ℂ) {w : ℂ → ℂ} {t : ℂ} (hw : AnalyticAt ℂ w (t ^ 2)) :
    AnalyticAt ℂ (fabryTransform c w) t := by
  have hsq : AnalyticAt ℂ (fun s : ℂ => s ^ 2) t := analyticAt_id.pow 2
  have hexp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (c * s ^ 2 / 2)) t :=
    ((analyticAt_const.mul hsq).div_const).cexp
  exact hexp.mul (hw.comp (f := fun s : ℂ => s ^ 2) hsq)

/-- Fabry's rescaling of a function holomorphic on {lean}`s` is holomorphic on the preimage of
{lean}`s` under $`t \mapsto t^2`. -/
theorem differentiableOn_fabryTransform (c : ℂ) {w : ℂ → ℂ} {s : Set ℂ}
    (hw : DifferentiableOn ℂ w s) :
    DifferentiableOn ℂ (fabryTransform c w) ((fun t : ℂ => t ^ 2) ⁻¹' s) := by
  have hsq : Differentiable ℂ (fun t : ℂ => t ^ 2) := differentiable_id.pow 2
  have hexp : Differentiable ℂ (fun t : ℂ => Complex.exp (c * t ^ 2 / 2)) :=
    ((differentiable_const c).mul hsq).div_const 2 |>.cexp
  exact hexp.differentiableOn.mul (hw.comp hsq.differentiableOn fun _ ht => ht)

/-- The second derivative of Fabry's rescaling of a function holomorphic near $`t^2`. -/
theorem deriv_deriv_fabryTransform (c : ℂ) {w : ℂ → ℂ} {t : ℂ}
    (hw : AnalyticAt ℂ w (t ^ 2)) :
    deriv (deriv (fabryTransform c w)) t =
      Complex.exp (c * t ^ 2 / 2) * ((c + c ^ 2 * t ^ 2) * w (t ^ 2) +
        (2 + 4 * c * t ^ 2) * deriv w (t ^ 2) + 4 * t ^ 2 * deriv (deriv w) (t ^ 2)) := by
  -- `fabryTransform c w` is `p · (w ∘ φ)` with `p s = exp (c s² / 2)` and `φ s = s²`.
  have hW : fabryTransform c w = fun s => Complex.exp (c * s ^ 2 / 2) * w (s ^ 2) :=
    funext (fabryTransform_apply c w)
  have hsq : AnalyticAt ℂ (fun s : ℂ => s ^ 2) t := analyticAt_id.pow 2
  have hexp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (c * s ^ 2 / 2)) t :=
    ((analyticAt_const.mul hsq).div_const).cexp
  -- `p` has logarithmic derivative `s ↦ c * s`, which gives `p′` and `p′′`.
  have hp1 : ∀ s : ℂ, HasDerivAt (fun s : ℂ => Complex.exp (c * s ^ 2 / 2))
      (Complex.exp (c * s ^ 2 / 2) * (c * s)) s := fun s =>
    (((hasDerivAt_pow 2 s).const_mul c).div_const 2).cexp.congr_deriv (by ring)
  have hp' : deriv (fun s : ℂ => Complex.exp (c * s ^ 2 / 2)) =
      fun s => Complex.exp (c * s ^ 2 / 2) * (c * s) :=
    funext fun s => (hp1 s).deriv
  have hp'' := hasDerivAt_deriv_of_eventually_hasDerivAt_mul (ℓ := fun s => c * s)
    (Filter.Eventually.of_forall hp1) ((hasDerivAt_id' t).const_mul c)
  -- The first and second derivatives of `φ`.
  have hφ' : deriv (fun s : ℂ => s ^ 2) = fun s => 2 * s :=
    funext fun s => by simp
  have hφ'' : deriv (fun s : ℂ => 2 * s) t = 2 := deriv_const_mul_id (x := t) 2
  rw [hW, (hexp.hasDerivAt_deriv_mul_comp hsq hw).deriv, hp''.deriv, hp', hφ', hφ'']
  ring

/-- The operator identity behind Fabry's transformation: for $`t \ne 0` and {lean}`w` holomorphic
near $`t^2`, the transformed operator applied to {forward_lean}`W = fabryTransform c w` at {lean}`t`
is $`4t^2 \exp(c t^2/2)` times the original operator applied to {lean}`w` at $`t^2`. -/
theorem deriv_deriv_fabryTransform_add_eq (c : ℂ) (f g : ℂ → ℂ) {w : ℂ → ℂ} {t : ℂ}
    (ht : t ≠ 0) (hw : AnalyticAt ℂ w (t ^ 2)) :
    deriv (deriv (fabryTransform c w)) t +
        fabryFirstCoeff c f t * deriv (fabryTransform c w) t +
        fabrySecondCoeff c f g t * fabryTransform c w t =
      4 * t ^ 2 * Complex.exp (c * t ^ 2 / 2) *
        (deriv (deriv w) (t ^ 2) + f (t ^ 2) * deriv w (t ^ 2) + g (t ^ 2) * w (t ^ 2)) := by
  rw [deriv_deriv_fabryTransform c hw, deriv_fabryTransform c hw.differentiableAt,
    fabryFirstCoeff_apply, fabrySecondCoeff_apply, fabryTransform_apply]
  have ht' : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  linear_combination -(Complex.exp (c * t ^ 2 / 2) * (c * w (t ^ 2) + 2 * deriv w (t ^ 2))) * ht'

/-- For $`t \ne 0` and {lean}`w` holomorphic near $`t^2`, {lean}`w` solves $`w'' + f w' + g w = 0`
at $`t^2` if and only if {forward_lean}`W = fabryTransform c w` solves $`W'' + F W' + G W = 0` at
{lean}`t`. -/
theorem deriv_deriv_fabryTransform_add_eq_zero_iff (c : ℂ) (f g : ℂ → ℂ) {w : ℂ → ℂ} {t : ℂ}
    (ht : t ≠ 0) (hw : AnalyticAt ℂ w (t ^ 2)) :
    deriv (deriv (fabryTransform c w)) t +
        fabryFirstCoeff c f t * deriv (fabryTransform c w) t +
        fabrySecondCoeff c f g t * fabryTransform c w t = 0 ↔
      deriv (deriv w) (t ^ 2) + f (t ^ 2) * deriv w (t ^ 2) + g (t ^ 2) * w (t ^ 2) = 0 := by
  rw [deriv_deriv_fabryTransform_add_eq c f g ht hw]
  simp [ht, Complex.exp_ne_zero]

/-- *Fabry's transformation* (DLMF 2.7.19). If {lean}`w` is holomorphic near $`t^2 \ne 0` and solves
$`w'' + f w' + g w = 0` at $`t^2`, then {forward_lean}`W = fabryTransform c w` solves
$`W'' + F W' + G W = 0` at {lean}`t`, with {forward_lean}`F = fabryFirstCoeff c f` and
{forward_lean}`G = fabrySecondCoeff c f g`. This holds for every constant {lean}`c`; DLMF takes
$`c = f_0`. -/
theorem deriv_deriv_fabryTransform_add_eq_zero (c : ℂ) {f g w : ℂ → ℂ} {t : ℂ} (ht : t ≠ 0)
    (hw : AnalyticAt ℂ w (t ^ 2))
    (heq : deriv (deriv w) (t ^ 2) + f (t ^ 2) * deriv w (t ^ 2) + g (t ^ 2) * w (t ^ 2) = 0) :
    deriv (deriv (fabryTransform c w)) t +
        fabryFirstCoeff c f t * deriv (fabryTransform c w) t +
        fabrySecondCoeff c f g t * fabryTransform c w t = 0 :=
  (deriv_deriv_fabryTransform_add_eq_zero_iff c f g ht hw).2 heq

/-- Fabry's transformation for a solution holomorphic on a neighbourhood {lean}`s` of $`t^2`, such
as the region $`|z| > a` around a singularity at infinity, or a sector or slit domain on which a
multi-valued solution has a holomorphic branch. -/
theorem deriv_deriv_fabryTransform_add_eq_zero_of_differentiableOn (c : ℂ) {f g w : ℂ → ℂ}
    {s : Set ℂ} {t : ℂ} (ht : t ≠ 0) (hw : DifferentiableOn ℂ w s) (hs : s ∈ 𝓝 (t ^ 2))
    (heq : deriv (deriv w) (t ^ 2) + f (t ^ 2) * deriv w (t ^ 2) + g (t ^ 2) * w (t ^ 2) = 0) :
    deriv (deriv (fabryTransform c w)) t +
        fabryFirstCoeff c f t * deriv (fabryTransform c w) t +
        fabrySecondCoeff c f g t * fabryTransform c w t = 0 :=
  deriv_deriv_fabryTransform_add_eq_zero c ht (hw.analyticAt hs) heq

/-- If $`f(t^2) = \sum f_s t^{-2s}`, then $`F(t) = 2t (f(t^2) - f_0) - 1/t` is the series
$`\sum (2 f_{s+1} - \delta_{s0}) t^{-(2s+1)}` in odd powers of $`t^{-1}`. In particular its constant
term vanishes. -/
theorem hasSum_fabryFirstCoeff {f : ℂ → ℂ} {fc : ℕ → ℂ} {t : ℂ}
    (hf : HasSum (fun s => fc s / (t ^ 2) ^ s) (f (t ^ 2))) :
    HasSum (fun s => (2 * fc (s + 1) - if s = 0 then 1 else 0) / t ^ (2 * s + 1))
      (fabryFirstCoeff (fc 0) f t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h₁ := ((hasSum_nat_add_iff' 1).2 hf).mul_left (2 * t)
  have h₂ := hasSum_ite_eq (0 : ℕ) t⁻¹
  convert h₁.sub h₂ using 1
  · funext s
    rcases eq_or_ne s 0 with rfl | hs
    · simp only [ite_true, pow_one, mul_zero, zero_add]
      field_simp
    · simp only [hs, ite_false, sub_zero]
      field_simp
      ring
  · simp [fabryFirstCoeff_apply]

/-- If $`f(t^2) = \sum f_s t^{-2s}` and $`t \ne 0`, then $`t F(t)` is the series
$`\sum (2 f_{s+1} - \delta_{s0}) t^{-2s}` in even powers of $`t^{-1}`, with constant term
$`2f_1 - 1`. When the expansion of {lean}`f` holds throughout $`|z| > a`, this at every
$`|t| > \sqrt{a}` is the condition on the first coefficient at a regular singularity at infinity. -/
theorem hasSum_mul_fabryFirstCoeff {f : ℂ → ℂ} {fc : ℕ → ℂ} {t : ℂ} (ht : t ≠ 0)
    (hf : HasSum (fun s => fc s / (t ^ 2) ^ s) (f (t ^ 2))) :
    HasSum (fun s => (2 * fc (s + 1) - if s = 0 then 1 else 0) / t ^ (2 * s))
      (t * fabryFirstCoeff (fc 0) f t) := by
  convert (hasSum_fabryFirstCoeff hf).mul_left t using 1
  funext s
  rw [pow_succ]
  field_simp

/-- If $`f(t^2) = \sum f_s t^{-2s}`, $`g(t^2) = \sum g_s t^{-2s}` and $`f_0^2 = 4g_0`, then
$`G(t) = 4t^2 (g(t^2) - (f_0/2) f(t^2) + f_0^2/4)` is the series
$`\sum (4 g_{s+1} - 2 f_0 f_{s+1}) t^{-2s}` in even powers of $`t^{-1}`. Its constant term is
$`4g_1 - 2f_0f_1`. -/
theorem hasSum_fabrySecondCoeff {f g : ℂ → ℂ} {fc gc : ℕ → ℂ} {t : ℂ} (ht : t ≠ 0)
    (hf : HasSum (fun s => fc s / (t ^ 2) ^ s) (f (t ^ 2)))
    (hg : HasSum (fun s => gc s / (t ^ 2) ^ s) (g (t ^ 2)))
    (hfg : fc 0 ^ 2 = 4 * gc 0) :
    HasSum (fun s => (4 * gc (s + 1) - 2 * fc 0 * fc (s + 1)) / t ^ (2 * s))
      (fabrySecondCoeff (fc 0) f g t) := by
  have h := (((hasSum_nat_add_iff' 1).2 hg).sub
    (((hasSum_nat_add_iff' 1).2 hf).mul_left (fc 0 / 2))).mul_left (4 * t ^ 2)
  convert h using 1
  · funext s
    field_simp
    ring
  · simp only [fabrySecondCoeff_apply, Finset.range_one, Finset.sum_singleton, pow_zero, div_one]
    linear_combination (-t ^ 2) * hfg

/-- In the case $`G_0 = 4g_1 - 2f_0f_1 = 0` of {name}`hasSum_fabrySecondCoeff`, $`t^2 G(t)` is the
series $`\sum (4 g_{s+2} - 2 f_0 f_{s+2}) t^{-2s}`. This is a statement at a single {lean}`t`. When
the expansions of {lean}`f` and {lean}`g` hold throughout an exterior region $`|z| > a`, applying it
together with {name}`hasSum_mul_fabryFirstCoeff` at every {lean}`t` with $`|t| > \sqrt{a}` shows
that infinity is a regular singularity of the transformed equation. -/
theorem hasSum_sq_mul_fabrySecondCoeff {f g : ℂ → ℂ} {fc gc : ℕ → ℂ} {t : ℂ} (ht : t ≠ 0)
    (hf : HasSum (fun s => fc s / (t ^ 2) ^ s) (f (t ^ 2)))
    (hg : HasSum (fun s => gc s / (t ^ 2) ^ s) (g (t ^ 2)))
    (hfg : fc 0 ^ 2 = 4 * gc 0) (hfg₁ : 4 * gc 1 = 2 * fc 0 * fc 1) :
    HasSum (fun s => (4 * gc (s + 2) - 2 * fc 0 * fc (s + 2)) / t ^ (2 * s))
      (t ^ 2 * fabrySecondCoeff (fc 0) f g t) := by
  have h := ((hasSum_nat_add_iff' 1).2 (hasSum_fabrySecondCoeff ht hf hg hfg)).mul_left (t ^ 2)
  convert h using 1
  · funext s
    field_simp
    ring
  · simp [hfg₁]

end TauCeti
