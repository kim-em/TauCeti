/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.MeasureTheory.Function.Lp.Dilation` is imported publicly:
-- `MeasureTheory.Measure.eLpNorm_comp_inv_smul` is the companion of the statement below, and
-- supplies the `eLpNorm` and Haar measure API appearing in its signature.
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
-- `Mathlib.Analysis.Calculus.FDeriv.Equiv` is imported privately: its `fderiv_comp_smul` is used
-- only inside the proof, so downstream importers do not pay for the equivalence machinery.
import Mathlib.Analysis.Calculus.FDeriv.Equiv
-- `Mathlib.Analysis.Calculus.ContDiff.Operations` is imported privately for the same reason: it
-- supplies `iteratedFDeriv_comp_const_smul`, used only inside a proof.
import Mathlib.Analysis.Calculus.ContDiff.Operations
-- `Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm` is imported privately: its `toReal_eLpNorm`
-- is used only inside a proof.
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilation scaling of the Sobolev seminorms

Fix a finite-dimensional real normed space $`E` of dimension $`n` carrying an additive Haar measure
$`\mu`, and dilate the variable of a function by $`r \ne 0`, i.e. replace $`u` by
$`x \mapsto u (r^{-1} \cdot x)`. This file records how that operation rescales the $`L^p` seminorm
of the derivative, the second of the two quantities a first-order Sobolev estimate compares; the
first, the $`L^p` seminorm of the function itself, is
{name}`MeasureTheory.Measure.eLpNorm_comp_inv_smul`. It also records the scaling of the $`L^p`
seminorm of the derivative of every order $`k`.

For every exponent $`p` the two scaling laws are

$`\|u(r^{-1} \cdot \cdot)\|_p = |r|^{n / p} \cdot \|u\|_p` and
$`\|D(u(r^{-1} \cdot \cdot))\|_p = |r|^{n / p - 1} \cdot \|Du\|_p`,

the extra $`|r|^{-1}` in the second coming from the chain rule, in the shape of Mathlib's
{name}`fderiv_comp_smul`. Here $`n / p` stands for $`n / \operatorname{toReal}(p)`, which is $`0` at
$`p = 0` and $`p = \infty` by Lean's conventions {lean}`ENNReal.toReal (⊤ : ENNReal) = 0` and
$`x / 0 = 0`; at those two exponents the factors are therefore $`1` and $`|r|^{-1}`. The mismatch of
the two exponents is the scaling obstruction behind
{name (scope := "TauCeti.Analysis.Sobolev.Poincare.WholeSpace")}`TauCeti.not_exists_eLpNorm_le_const_mul_eLpNorm_fderiv`:
a Poincaré-type inequality cannot hold with one constant for all compactly supported functions on
the whole space.

## Main declarations

* {forward}`MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`:
  $`\|D(u(r^{-1} \cdot \cdot))\|_p = |r|^{n / p - 1} \cdot \|Du\|_p`.
* {forward}`MeasureTheory.Measure.eLpNorm_fderiv_smul_comp_inv_smul_sub`: for a translated and
  rescaled profile,
  $`\|D((\kappa r^a) \cdot u(r^{-1} \cdot (\cdot - x_0)))\|_p = \kappa r^{a + n / p - 1} \cdot \|Du\|_p`.
* {forward}`MeasureTheory.Measure.eLpNorm_fderiv_apply_comp_inv_smul`: the same law for a
  directional derivative $`\partial_v u(x) = Du(x)(v)`.
* {forward}`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_comp_inv_smul`:
  $`\|D^k(u(r^{-1} \cdot \cdot))\|_p = |r|^{n / p - k} \cdot \|D^k u\|_p` for $`u` of class $`C^k`.
* {forward}`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_comp_smul`: with the dilation written as
  $`u (r \cdot \cdot)`, $`\|D^k(u(r \cdot \cdot))\|_p = |r|^{k - n / p} \cdot \|D^k u\|_p`.
* {forward}`MeasureTheory.Measure.lpNorm_iteratedFDeriv_comp_smul`: the same law in the real-valued
  seminorm.
* {forward}`MeasureTheory.MemLp.iteratedFDeriv_comp_smul`: dilation preserves $`L^p` integrability
  of the $`k`-th derivative.
-/

public section

namespace MeasureTheory.Measure

open Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The scalar identity $`\|r^{-1}\|_e \cdot |r|^a = |r|^{a - 1}` for $`r \ne 0`, the chain-rule
factor shared by the first-order dilation laws below. -/
private theorem enorm_inv_mul_ofReal_rpow {r : ℝ} (hr : r ≠ 0) (a : ℝ) :
    ‖r⁻¹‖ₑ * ENNReal.ofReal (|r| ^ a) = ENNReal.ofReal (|r| ^ (a - 1)) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_inv, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub (abs_pos.2 hr), Real.rpow_one, ← div_eq_inv_mul]

/-- *Dilation scaling of the $`L^p` seminorm of the derivative:*
$`\|D(u(r^{-1} \cdot \cdot))\|_p = |r|^{n / p - 1} \cdot \|Du\|_p` for $`r \ne 0`. The exponent
drops by one relative to {name}`MeasureTheory.Measure.eLpNorm_comp_inv_smul` because the chain rule
contributes a factor $`r^{-1}`. The exponent $`n / p` is $`n / \operatorname{toReal}(p)`, which is
$`0` at $`p = 0` and $`p = \infty`, where the factor is thus {lean}`|r|⁻¹`. -/
theorem eLpNorm_fderiv_comp_inv_smul (u : E → F) {r : ℝ} (hr : r ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ fun y => u (r⁻¹ • y)) p μ =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) * eLpNorm (fderiv ℝ u) p μ := by
  have hfderiv : (fderiv ℝ fun y => u (r⁻¹ • y)) = r⁻¹ • fun x => fderiv ℝ u (r⁻¹ • x) :=
    funext fun x => fderiv_comp_smul (f := u) (x := x) r⁻¹
  rw [hfderiv, eLpNorm_const_smul r⁻¹ (fun x => fderiv ℝ u (r⁻¹ • x)) p μ,
    eLpNorm_comp_inv_smul μ (fderiv ℝ u) hr p, ← mul_assoc]
  congr 1
  exact enorm_inv_mul_ofReal_rpow hr _

/-- *Scaling of the $`L^p` seminorm of the derivative of a translated, rescaled profile:*
$`\|D((\kappa r^a) \cdot u(r^{-1} \cdot (\cdot - x_0)))\|_q = \kappa r^{a + n / q - 1} \cdot \|Du\|_q`
for $`\kappa \ge 0` and $`r > 0`. This is the derivative counterpart of
{name}`MeasureTheory.Measure.eLpNorm_smul_comp_inv_smul_sub`: the chain rule lowers the exponent by
one, as in {name}`MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`. No differentiability of
{lean}`u` is needed. -/
theorem eLpNorm_fderiv_smul_comp_inv_smul_sub (u : E → F) {κ : ℝ} (hκ : 0 ≤ κ) {r : ℝ}
    (hr : 0 < r) (a : ℝ) (x₀ : E) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ fun x => (κ * r ^ a) • u (r⁻¹ • (x - x₀))) p μ =
      ENNReal.ofReal (κ * r ^ (a + (finrank ℝ E : ℝ) / p.toReal - 1)) *
        eLpNorm (fderiv ℝ u) p μ := by
  -- The chain rule turns the amplitude `κ r ^ a` into `κ r ^ (a - 1)`.
  have hfun : (fderiv ℝ fun x => (κ * r ^ a) • u (r⁻¹ • (x - x₀))) =
      fun x => (κ * r ^ (a - 1)) • fderiv ℝ u (r⁻¹ • (x - x₀)) := by
    ext1 x
    rw [show (fun x => (κ * r ^ a) • u (r⁻¹ • (x - x₀))) =
        (κ * r ^ a) • fun x => u (r⁻¹ • (x - x₀)) from
          funext fun _ => (Pi.smul_apply _ _ _).symm,
      fderiv_const_smul_field,
      Pi.smul_apply, fderiv_comp_sub (f := fun z => u (r⁻¹ • z)), fderiv_comp_smul, smul_smul,
      Real.rpow_sub_one hr.ne']
    ring_nf
  rw [hfun, eLpNorm_smul_comp_inv_smul_sub μ (fderiv ℝ u) hκ hr, sub_add_eq_add_sub]

/-- *Dilation scaling of the $`L^p` seminorm of a directional derivative:*
$`\|\partial_v(u(r^{-1} \cdot \cdot))\|_p = |r|^{n / p - 1} \cdot \|\partial_v u\|_p` for $`r \ne 0`
and every direction {lean}`v`, where $`\partial_v u(x) = Du(x)(v)`. This is the directional form of
{name}`MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`. -/
theorem eLpNorm_fderiv_apply_comp_inv_smul (u : E → F) {r : ℝ} (hr : r ≠ 0) (v : E)
    (p : ℝ≥0∞) :
    eLpNorm (fun x => fderiv ℝ (fun y => u (r⁻¹ • y)) x v) p μ =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) *
        eLpNorm (fun x => fderiv ℝ u x v) p μ := by
  have hfderiv : (fun x => fderiv ℝ (fun y => u (r⁻¹ • y)) x v) =
      r⁻¹ • fun x => fderiv ℝ u (r⁻¹ • x) v :=
    funext fun x => by simp [fderiv_comp_smul (f := u) (x := x) r⁻¹]
  rw [hfderiv, eLpNorm_const_smul r⁻¹ (fun x => fderiv ℝ u (r⁻¹ • x) v) p μ,
    eLpNorm_comp_inv_smul μ (fun y => fderiv ℝ u y v) hr p, ← mul_assoc]
  congr 1
  exact enorm_inv_mul_ofReal_rpow hr _

/-- *Dilation scaling of the $`L^p` seminorm of the {lean}`k`-th derivative:*
$`\|D^k(u(r^{-1} \cdot \cdot))\|_p = |r|^{n / p - k} \cdot \|D^k u\|_p` for $`r \ne 0` and {lean}`u`
of class $`C^k`. Each of the {lean}`k` differentiations contributes a factor $`r^{-1}` by the chain
rule, in the shape of Mathlib's {name}`iteratedFDeriv_comp_const_smul`. The exponent $`n / p` is
$`n / \operatorname{toReal}(p)`, which is $`0` at $`p = 0` and $`p = \infty`. -/
theorem eLpNorm_iteratedFDeriv_comp_inv_smul {u : E → F} {k : ℕ} (hu : ContDiff ℝ k u) {r : ℝ}
    (hr : r ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ k fun y => u (r⁻¹ • y)) p μ =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal - k)) *
        eLpNorm (iteratedFDeriv ℝ k u) p μ := by
  have hiter : (iteratedFDeriv ℝ k fun y => u (r⁻¹ • y)) =
      r⁻¹ ^ k • fun x => iteratedFDeriv ℝ k u (r⁻¹ • x) := by
    rw [iteratedFDeriv_comp_const_smul r⁻¹ hu, Pi.smul_def]
  rw [hiter, eLpNorm_const_smul (r⁻¹ ^ k) (fun x => iteratedFDeriv ℝ k u (r⁻¹ • x)) p μ,
    eLpNorm_comp_inv_smul μ (iteratedFDeriv ℝ k u) hr p, ← mul_assoc]
  congr 1
  rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_inv, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub (abs_pos.2 hr), Real.rpow_natCast, inv_pow, ← div_eq_inv_mul]

/-- *Dilation scaling of the $`L^p` seminorm of the {lean}`k`-th derivative, for
$`u (r \cdot \cdot)`:* $`\|D^k(u(r \cdot \cdot))\|_p = |r|^{k - n / p} \cdot \|D^k u\|_p` for
$`r \ne 0` and {lean}`u` of class $`C^k`. This is
{name}`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_comp_inv_smul` for the dilation by $`r^{-1}`. -/
theorem eLpNorm_iteratedFDeriv_comp_smul {u : E → F} {k : ℕ} (hu : ContDiff ℝ k u) {r : ℝ}
    (hr : r ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ k fun y => u (r • y)) p μ =
      ENNReal.ofReal (|r| ^ ((k : ℝ) - finrank ℝ E / p.toReal)) *
        eLpNorm (iteratedFDeriv ℝ k u) p μ := by
  simpa [abs_inv, Real.inv_rpow, ← Real.rpow_neg] using
    eLpNorm_iteratedFDeriv_comp_inv_smul μ hu (inv_ne_zero hr) p

/-- *Dilation scaling of the real $`L^p` seminorm of the {lean}`k`-th derivative:*
$`\|D^k(u(r \cdot \cdot))\|_p = |r|^{k - n / p} \cdot \|D^k u\|_p` for $`r \ne 0` and {lean}`u` of
class $`C^k`. This is {name}`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_comp_smul` read in
{name}`lpNorm`. -/
theorem lpNorm_iteratedFDeriv_comp_smul {u : E → F} {k : ℕ} (hu : ContDiff ℝ k u) {r : ℝ}
    (hr : r ≠ 0) (p : ℝ≥0∞) :
    lpNorm (iteratedFDeriv ℝ k fun y => u (r • y)) p μ =
      |r| ^ ((k : ℝ) - finrank ℝ E / p.toReal) * lpNorm (iteratedFDeriv ℝ k u) p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_iteratedFDeriv_comp_smul μ hu hr p,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end MeasureTheory.Measure

namespace MeasureTheory.MemLp

open Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Dilation preserves $`L^p` integrability of the {lean}`k`-th derivative.* If {lean}`u` is of
class $`C^k` and $`D^k u \in L^p`, then $`D^k(u (r \cdot \cdot)) \in L^p` for every $`r \ne 0`. -/
theorem iteratedFDeriv_comp_smul {u : E → F} {k : ℕ} (hu : ContDiff ℝ k u) {r : ℝ} (hr : r ≠ 0)
    {p : ℝ≥0∞} (hm : MemLp (iteratedFDeriv ℝ k u) p μ) :
    MemLp (iteratedFDeriv ℝ k fun y => u (r • y)) p μ := by
  rw [iteratedFDeriv_comp_const_smul r hu]
  exact (hm.comp_continuousLinearEquiv
    (LinearEquiv.smulOfNeZero ℝ E r hr).toContinuousLinearEquiv).const_smul (r ^ k)

end MeasureTheory.MemLp
