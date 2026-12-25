/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of pointwise expressions in $`L^p` classes

The representative of $`-g` for an $`L^p` class $`g` agrees with $`-g(x)` only almost everywhere
({name}`MeasureTheory.Lp.coeFn_neg`), so integrals of expressions in $`(-g)(x)` do not simplify
pointwise. This file records the resulting integral identity
$`\int (-g)(x) \, h(x) \, d\mu = -\int g(x) \, h(x) \, d\mu`
({forward}`MeasureTheory.Lp.integral_neg_mul`), which applies to set integrals by taking $`\mu` to
be a restricted measure. Likewise the representative of the zero class vanishes only almost
everywhere, so its integral ({forward}`MeasureTheory.Lp.integral_coeFn_zero`) and its integral
against any function ({forward}`MeasureTheory.Lp.integral_zero_mul`) are recorded as well.

For an essentially bounded function $`F : \alpha \to E` ($`F \in L^\infty(\mu)`), pairing with $`F`
via $`k \mapsto \int k(u) \bullet F(u) \, d\mu(u)` is Lipschitz on $`L^1(\mu; \Bbbk)` with constant
$`\operatorname{lpNorm}(F, \infty, \mu)`
({forward}`MeasureTheory.MemLp.lipschitzWith_integral_L1_smul`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NonUnitalNormedRing E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- Negating an $`L^p` class negates its integral against any function {lean}`h`. -/
theorem integral_neg_mul (g : Lp E p μ) (h : α → E) :
    ∫ x, (-g) x * h x ∂μ = -∫ x, g x * h x ∂μ := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg g] with x hx
  rw [hx, Pi.neg_apply, neg_mul]

/-- The zero $`L^p` class has integral zero against any function {lean}`h`. -/
theorem integral_zero_mul (h : α → E) : ∫ x, (0 : Lp E p μ) x * h x ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E p μ] with x hx
  rw [hx, Pi.zero_apply, zero_mul]

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- The zero $`L^p` class has integral zero. -/
theorem integral_coeFn_zero : ∫ x, (0 : Lp E p μ) x ∂μ = 0 :=
  integral_eq_zero_of_ae (Lp.coeFn_zero E p μ)

end MeasureTheory.Lp

namespace MeasureTheory

/-- Pairing $`L^1(\mu; \Bbbk)` with an essentially bounded function $`F : \alpha \to E`
({lean}`MemLp F ∞ μ`) via $`k \mapsto \int k(u) \bullet F(u) \, d\mu(u)` is Lipschitz with constant
{lean}`lpNorm F ∞ μ`.
-/
theorem MemLp.lipschitzWith_integral_L1_smul {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {F : α → E} (hF : MemLp F ∞ μ) :
    LipschitzWith (Real.toNNReal (lpNorm F ∞ μ)) (fun k : Lp 𝕜 1 μ => ∫ u, k u • F u ∂μ) := by
  have hk_int (k : Lp 𝕜 1 μ) : Integrable (fun u => k u • F u) μ :=
    (L1.integrable_coeFn k).smul_of_top_left hF
  refine LipschitzWith.of_dist_le' fun k₁ k₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hk_int k₁) (hk_int k₂)]
  have hsub : ∀ᵐ u ∂μ, k₁ u • F u - k₂ u • F u = (k₁ - k₂) u • F u :=
    (Lp.coeFn_sub k₁ k₂).mono fun u hu => by rw [hu, Pi.sub_apply, sub_smul]
  rw [integral_congr_ae hsub]
  exact (norm_integral_smul_le (L1.integrable_coeFn (k₁ - k₂))
    (ae_le_lpNorm_exponent_top hF)).trans_eq (by rw [← L1.norm_eq_integral_norm, mul_comm])

end MeasureTheory
