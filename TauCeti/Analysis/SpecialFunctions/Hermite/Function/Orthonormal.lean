/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormality of the Hermite functions

This file proves that the Hermite functions
$`\psi_n(x) = H_n(x\sqrt{2}) \exp(-x^2/2) / \sqrt{n!\sqrt{\pi}}` ({name}`TauCeti.hermiteFunction`)
form an orthonormal system in $`L^2(\mathbb{R})`, both pointwise and as {name}`MeasureTheory.Lp`
vectors (the form the Hermite Hilbert basis construction consumes).

* {forward}`TauCeti.integral_hermiteFunction_mul_hermiteFunction`:
  $`\int \psi_m(x) \cdot \psi_n(x)\,dx = \text{if } m = n \text{ then } 1 \text{ else } 0`, the
  pointwise orthonormality relation. It is the polynomial orthogonality relation
  {name}`TauCeti.integral_hermite_mul_hermite_mul_gaussian`
  ($`\int H_m H_n e^{-x^2/2} = \text{if } m = n \text{ then } n!\sqrt{2\pi} \text{ else } 0`)
  transported across the dilation $`u = x\sqrt{2}`
  ({name}`MeasureTheory.Measure.integral_comp_mul_right`): the Gaussian envelope $`\exp(-x^2/2)^2`
  collapses to $`\exp(-(x\sqrt{2})^2/2)`, and the normalizations $`\sqrt{n!\sqrt{\pi}}` cancel the
  $`n!\sqrt{2\pi}` self-pairing up to the Jacobian $`(\sqrt{2})^{-1}`.
* {forward}`TauCeti.inner_hermiteFunctionLp`:
  $`\langle \psi_m, \psi_n \rangle = \text{if } m = n \text{ then } 1 \text{ else } 0` for the
  $`L^2(\mathbb{R}; \mathbb{k})` vectors, over any {name}`RCLike` scalar field $`\mathbb{k}`,
  obtained by rewriting the $`L^2` inner product as the pointwise integral above.
* {forward}`TauCeti.orthonormal_hermiteFunctionLp`:
  {forward_lean (ns := TauCeti)}`∀ (𝕜 : Type) [RCLike 𝕜], Orthonormal 𝕜 (hermiteFunctionLp 𝕜)`,
  immediate from the inner-product formula via {name}`orthonormal_iff_ite`.
* {forward}`TauCeti.norm_hermiteFunctionLp`: every Hermite mode has $`L^2` norm one.

The lower-level zeroth-mode normalizations {name}`TauCeti.integral_hermiteFunction_zero_mul_self`
and {name}`TauCeti.norm_hermiteFunctionLp_zero` remain available to importers that do not need the
full orthonormality development; {forward}`TauCeti.norm_hermiteFunctionLp` at $`n = 0` is the
general theorem specialized to that mode.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial Real

/-! ## Pointwise orthonormality -/

/-- *Orthonormality.* The Hermite functions are pointwise orthonormal in $`L^2(\mathbb{R})`:
$`\int \psi_m(x) \cdot \psi_n(x)\,dx = \text{if } m = n \text{ then } 1 \text{ else } 0`. This is
the polynomial orthogonality relation {name}`integral_hermite_mul_hermite_mul_gaussian` pushed
through the dilation $`u = x\sqrt{2}`. -/
theorem integral_hermiteFunction_mul_hermiteFunction (m n : ℕ) :
    ∫ x : ℝ, hermiteFunction m x * hermiteFunction n x = if m = n then 1 else 0 := by
  -- The two Gaussian envelopes combine into the envelope at the dilated argument `x√2`.
  have henv : ∀ x : ℝ, Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2))
      = Real.exp (-((x * Real.sqrt 2) ^ 2 / 2)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  -- Rewrite the integrand as `g (x√2)` divided by the product of the two normalizations.
  have hpt : ∀ x : ℝ, hermiteFunction m x * hermiteFunction n x
      = (aeval (x * Real.sqrt 2) (hermite m) * aeval (x * Real.sqrt 2) (hermite n)
            * Real.exp (-((x * Real.sqrt 2) ^ 2 / 2)))
          / (Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)
            * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) := by
    intro x
    rw [hermiteFunction_def, hermiteFunction_def, ← henv x]
    ring
  simp only [hpt]
  rw [integral_div]
  -- Change of variables `u = x√2`.
  have hcov :
      (∫ x : ℝ, aeval (x * Real.sqrt 2) (hermite m) * aeval (x * Real.sqrt 2) (hermite n)
          * Real.exp (-((x * Real.sqrt 2) ^ 2 / 2)))
        = |(Real.sqrt 2)⁻¹| •
            ∫ u : ℝ, aeval u (hermite m) * aeval u (hermite n) * Real.exp (-(u ^ 2 / 2)) :=
    Measure.integral_comp_mul_right
      (fun u : ℝ => aeval u (hermite m) * aeval u (hermite n) * Real.exp (-(u ^ 2 / 2)))
      (Real.sqrt 2)
  rw [hcov, integral_hermite_mul_hermite_mul_gaussian, smul_eq_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  split_ifs with h
  · rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ) * Real.sqrt Real.pi)]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp
  · simp

/-! ## Orthonormality of the {name}`Lp` Hermite vectors -/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Orthonormality, inner-product form.* The {name}`Lp` Hermite vectors satisfy
$`\langle \psi_m, \psi_n \rangle = \text{if } m = n \text{ then } 1 \text{ else } 0`, over any
{name}`RCLike` scalar field, by evaluating the $`L^2` inner product as the pointwise integral
{name}`integral_hermiteFunction_mul_hermiteFunction`. -/
theorem inner_hermiteFunctionLp (m n : ℕ) :
    inner 𝕜 (hermiteFunctionLp 𝕜 m) (hermiteFunctionLp 𝕜 n) = if m = n then (1 : 𝕜) else 0 := by
  calc
    inner 𝕜 (hermiteFunctionLp 𝕜 m) (hermiteFunctionLp 𝕜 n)
      = ∫ x : ℝ, (algebraMap ℝ 𝕜) (hermiteFunction m x * hermiteFunction n x) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_hermiteFunctionLp (𝕜 := 𝕜) m, coeFn_hermiteFunctionLp (𝕜 := 𝕜) n]
          with x hm hn
        rw [hm, hn]
        exact inner_algebraMap_algebraMap (𝕜 := 𝕜) (hermiteFunction m x) (hermiteFunction n x)
    _ = if m = n then (1 : 𝕜) else 0 := by
        rw [integral_ofReal, integral_hermiteFunction_mul_hermiteFunction]
        split_ifs <;> simp

/-- *Orthonormality in {name}`Lp`.* The {name}`Lp` Hermite functions form an orthonormal system in
$`L^2(\mathbb{R}; \mathbb{k})`, for any {name}`RCLike` scalar field {lean}`𝕜`. This is the
orthonormality input the Hermite Hilbert basis construction feeds to
{name (scope := "Mathlib.Analysis.InnerProductSpace.l2Space")}`HilbertBasis.mkOfOrthogonalEqBot`. -/
theorem orthonormal_hermiteFunctionLp : Orthonormal 𝕜 (hermiteFunctionLp 𝕜) :=
  orthonormal_iff_ite.mpr inner_hermiteFunctionLp

/-- *Unit norm.* Every Hermite function has $`L^2` norm one, over any {name}`RCLike` scalar field.
-/
@[simp]
theorem norm_hermiteFunctionLp (n : ℕ) : ‖hermiteFunctionLp 𝕜 n‖ = 1 :=
  orthonormal_hermiteFunctionLp.norm_eq_one n

end TauCeti
