/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.DiffusionTriple
import scripts.DocRoles

set_option doc.verso true

/-!
# The iterated carré du champ and the curvature-dimension condition

On a diffusion triple, the _iterated carré du champ_ is
$`\Gamma_2(f, g) = \frac{1}{2} (L \Gamma(f, g) - \Gamma(f, Lg) - \Gamma(Lf, g))`, and the _Hessian_
of $`f` is the bilinear expression
$`H(f)(g, h) = \frac{1}{2} (\Gamma(g, \Gamma(f, h)) + \Gamma(h, \Gamma(f, g)) - \Gamma(f, \Gamma(g, h)))`.
The _curvature-dimension condition_ $`\operatorname{CD}(\rho, n)`, for $`\rho \in \mathbb{R}` and a
dimension $`1 \le n \le \infty`, is the inequality
$`\Gamma_2(f, f) \ge \rho \Gamma(f, f) + (Lf)^2 / n`, with the second term absent when
$`n = \infty`. It is the Bakry–Émery lower bound on the Ricci curvature and upper bound on the
dimension of the triple, from which gradient bounds for the Markov semigroup and the Poincaré and
logarithmic Sobolev inequalities follow.

This file develops the algebra of {forward (full := TauCeti.DiffusionTriple.Γ₂)}`Γ₂` and $`H` on the
test algebra $`A_0`, which is stable under $`\Gamma` and $`L`:

* {forward (full := TauCeti.DiffusionTriple.Γ₂)}`Γ₂` is symmetric and bilinear;
* $`H(f)` is symmetric, and a first-order operator in each argument: it satisfies the Leibniz rule
  $`H(f)(gk, h) = g H(f)(k, h) + k H(f)(g, h)`;
* the product rule $`\Gamma_2(fg, h) = f \Gamma_2(g, h) + g \Gamma_2(f, h) + 2 H(h)(f, g)`;
* the integrated identity $`\int \Gamma_2(f, g) \, d\mu = \int Lf \, Lg \, d\mu`, from the
  invariance of $`\mu` and integration by parts;
* $`\operatorname{CD}(\rho, n)` is monotone in $`\rho` and $`n`, and its integrated form is
  $`\rho \int \Gamma(f, f) \, d\mu + (1 / n) \int (Lf)^2 \, d\mu \le \int (Lf)^2 \, d\mu`.

As $`\Gamma` and $`L` are total functions on $`E \to \mathbb{R}`, an identity such as
$`\Gamma(fg, h) = f \Gamma(g, h) + g \Gamma(f, h)`, which holds almost everywhere, can be fed back
into $`\Gamma` or $`L` only because both depend just on the almost everywhere class of their
arguments in $`A_0` ({name}`TauCeti.DiffusionTriple.L_congr_ae`,
{name}`TauCeti.DiffusionTriple.Γ_congr_ae_right`).

## Main definitions

* {forward}`TauCeti.DiffusionTriple.Γ₂`: the iterated carré du champ.
* {forward}`TauCeti.DiffusionTriple.hessian`: the Hessian $`H(f)(g, h)`.
* {forward}`TauCeti.DiffusionTriple.CD`: the curvature-dimension condition
  $`\operatorname{CD}(\rho, n)` on $`A_0`.

## Main statements

* {forward}`TauCeti.DiffusionTriple.Γ₂_mul_left`, {forward}`TauCeti.DiffusionTriple.Γ₂_mul_right`:
  the product rule for {forward (full := TauCeti.DiffusionTriple.Γ₂)}`Γ₂`.
* {forward}`TauCeti.DiffusionTriple.hessian_mul_left`,
  {forward}`TauCeti.DiffusionTriple.hessian_mul_right`: the Leibniz rule for the Hessian.
* {forward}`TauCeti.DiffusionTriple.integral_Γ₂`:
  $`\int \Gamma_2(f, g) \, d\mu = \int Lf \, Lg \, d\mu`.
* {forward}`TauCeti.DiffusionTriple.CD.mono`: monotonicity of $`\operatorname{CD}(\rho, n)`.
* {forward}`TauCeti.DiffusionTriple.CD.integral_le`: the integrated curvature-dimension inequality.

## References

* D. Bakry, I. Gentil and M. Ledoux, _Analysis and Geometry of Markov Diffusion Operators_,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definitions 3.3.12 and
  3.3.14, formulas (3.3.3), (3.3.4) and (3.3.8).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

namespace DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {f g h k : E → ℝ}

/-! ### The iterated carré du champ -/

/-- The iterated carré du champ
$`\Gamma_2(f, g) = \frac{1}{2} (L \Gamma(f, g) - \Gamma(f, Lg) - \Gamma(Lf, g))`
(Bakry–Gentil–Ledoux, Definition 3.3.12). Like {name}`Γ` and {name}`L`, it is meaningful for
$`f, g \in A_0`. -/
def Γ₂ (T : DiffusionTriple E) (f g : E → ℝ) : E → ℝ :=
  fun x ↦ (T.L (T.Γ f g) x - T.Γ f (T.L g) x - T.Γ (T.L f) g x) / 2

/-- The defining formula of {name}`Γ₂`. -/
theorem Γ₂_apply (f g : E → ℝ) (x : E) :
    T.Γ₂ f g x = (T.L (T.Γ f g) x - T.Γ f (T.L g) x - T.Γ (T.L f) g x) / 2 := (rfl)

/-- {name}`Γ₂` maps $`A_0 \times A_0` into {name}`A₀`. -/
theorem Γ₂_mem (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.Γ₂ f g ∈ T.A₀ := by
  have e : T.Γ₂ f g = (2⁻¹ : ℝ) • (T.L (T.Γ f g) - T.Γ f (T.L g) - T.Γ (T.L f) g) := by
    ext x
    simp only [Γ₂_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e]
  exact SMulMemClass.smul_mem _ (sub_mem (sub_mem (T.L_mem _ (T.Γ_mem f hf g hg))
    (T.Γ_mem f hf _ (T.L_mem g hg))) (T.Γ_mem _ (T.L_mem f hf) g hg))

/-- {name}`Γ₂` is symmetric on {name}`A₀`. -/
theorem Γ₂_comm (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.Γ₂ f g =ᵐ[T.μ] T.Γ₂ g f := by
  filter_upwards [L_congr_ae (T.Γ_mem f hf g hg) (T.Γ_mem g hg f hf) (T.Γ_comm f hf g hg),
    T.Γ_comm f hf _ (T.L_mem g hg), T.Γ_comm _ (T.L_mem f hf) g hg] with x h₁ h₂ h₃
  simp only [Γ₂_apply, h₁, h₂, h₃]
  ring

/-- {name}`Γ₂` is additive in its first argument. -/
theorem Γ₂_add_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ₂ (f + h) g =ᵐ[T.μ] T.Γ₂ f g + T.Γ₂ h g := by
  have hΓf := T.Γ_mem f hf g hg
  have hΓh := T.Γ_mem h hh g hg
  have hLf := T.L_mem f hf
  have hLh := T.L_mem h hh
  filter_upwards [L_congr_ae (T.Γ_mem _ (add_mem hf hh) g hg) (add_mem hΓf hΓh)
      (Γ_add_left hf hh hg), L_add hΓf hΓh, Γ_add_left hf hh (T.L_mem g hg),
    Γ_congr_ae_left (T.L_mem _ (add_mem hf hh)) (add_mem hLf hLh) hg (L_add hf hh),
    Γ_add_left hLf hLh hg] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply] at h₂ h₃ h₅ ⊢
  simp only [Γ₂_apply, h₁, h₂, h₃, h₄, h₅]
  ring

/-- {name}`Γ₂` is homogeneous in its first argument. -/
theorem Γ₂_smul_left (c : ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ₂ (c • f) g =ᵐ[T.μ] c • T.Γ₂ f g := by
  have hΓ := T.Γ_mem f hf g hg
  have hLf := T.L_mem f hf
  filter_upwards [L_congr_ae (T.Γ_mem _ (SMulMemClass.smul_mem c hf) g hg)
      (SMulMemClass.smul_mem c hΓ) (Γ_smul_left c hf hg), L_smul c hΓ,
    Γ_smul_left c hf (T.L_mem g hg),
    Γ_congr_ae_left (T.L_mem _ (SMulMemClass.smul_mem c hf)) (SMulMemClass.smul_mem c hLf) hg
      (L_smul c hf), Γ_smul_left c hLf hg] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₅ ⊢
  simp only [Γ₂_apply, h₁, h₂, h₃, h₄, h₅]
  ring

/-- {name}`Γ₂` is additive in its second argument. -/
theorem Γ₂_add_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ₂ g (f + h) =ᵐ[T.μ] T.Γ₂ g f + T.Γ₂ g h := by
  filter_upwards [Γ₂_comm hg (add_mem hf hh), Γ₂_add_left hf hh hg, Γ₂_comm hf hg,
    Γ₂_comm hh hg] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-- {name}`Γ₂` is homogeneous in its second argument. -/
theorem Γ₂_smul_right (c : ℝ) (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) :
    T.Γ₂ g (c • f) =ᵐ[T.μ] c • T.Γ₂ g f := by
  filter_upwards [Γ₂_comm hg (SMulMemClass.smul_mem c hf), Γ₂_smul_left c hf hg,
    Γ₂_comm hf hg] with x h₁ h₂ h₃
  simp only [Pi.smul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃]

/-! ### The Hessian -/

/-- The Hessian
$`H(f)(g, h) = \frac{1}{2} (\Gamma(g, \Gamma(f, h)) + \Gamma(h, \Gamma(f, g)) - \Gamma(f, \Gamma(g, h)))`
(Bakry–Gentil–Ledoux, (3.3.3)–(3.3.4)). For $`L = \Delta` on $`\mathbb{R}^d`, where
$`\Gamma(f, g) = \nabla f \cdot \nabla g`, it is $`\nabla^2 f(\nabla g, \nabla h)`. -/
def hessian (T : DiffusionTriple E) (f g h : E → ℝ) : E → ℝ :=
  fun x ↦ (T.Γ g (T.Γ f h) x + T.Γ h (T.Γ f g) x - T.Γ f (T.Γ g h) x) / 2

/-- The defining formula of the Hessian. -/
theorem hessian_apply (f g h : E → ℝ) (x : E) :
    T.hessian f g h x = (T.Γ g (T.Γ f h) x + T.Γ h (T.Γ f g) x - T.Γ f (T.Γ g h) x) / 2 := (rfl)

/-- The Hessian of an element of {name}`A₀` maps $`A_0 \times A_0` into {name}`A₀`. -/
theorem hessian_mem (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.hessian f g h ∈ T.A₀ := by
  have e : T.hessian f g h =
      (2⁻¹ : ℝ) • (T.Γ g (T.Γ f h) + T.Γ h (T.Γ f g) - T.Γ f (T.Γ g h)) := by
    ext x
    simp only [hessian_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e]
  exact SMulMemClass.smul_mem _ (sub_mem (add_mem (T.Γ_mem g hg _ (T.Γ_mem f hf h hh))
    (T.Γ_mem h hh _ (T.Γ_mem f hf g hg))) (T.Γ_mem f hf _ (T.Γ_mem g hg h hh)))

/-- The Hessian is symmetric: $`H(f)(g, h) = H(f)(h, g)`. -/
theorem hessian_comm (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.hessian f g h =ᵐ[T.μ] T.hessian f h g := by
  filter_upwards [Γ_congr_ae_right hf (T.Γ_mem g hg h hh) (T.Γ_mem h hh g hg)
    (T.Γ_comm g hg h hh)] with x hx
  simp only [hessian_apply, hx]
  ring

/-- The Leibniz rule for the Hessian, $`H(h)(fg, k) = f H(h)(g, k) + g H(h)(f, k)`
(Bakry–Gentil–Ledoux, §3.3): the Hessian is a first-order operator in its first argument, and
by {name}`hessian_comm` in its second. -/
theorem hessian_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hk : k ∈ T.A₀) :
    T.hessian h (f * g) k =ᵐ[T.μ] f * T.hessian h g k + g * T.hessian h f k := by
  have hhf := T.Γ_mem h hh f hf
  have hhg := T.Γ_mem h hh g hg
  have hgk := T.Γ_mem g hg k hk
  have hfk := T.Γ_mem f hf k hk
  filter_upwards [Γ_mul_left hf hg (T.Γ_mem h hh k hk),
    -- `Γ(k, Γ(h, fg)) = f Γ(k, Γ(h, g)) + g Γ(k, Γ(h, f)) + Γ(h, g) Γ(k, f) + Γ(h, f) Γ(k, g)`
    Γ_congr_ae_right hk (T.Γ_mem h hh _ (mul_mem hf hg))
      (add_mem (mul_mem hf hhg) (mul_mem hg hhf)) (Γ_mul_right hh hf hg),
    Γ_add_right hk (mul_mem hf hhg) (mul_mem hg hhf), Γ_mul_right hk hf hhg,
    Γ_mul_right hk hg hhf,
    -- `Γ(h, Γ(fg, k)) = f Γ(h, Γ(g, k)) + g Γ(h, Γ(f, k)) + Γ(g, k) Γ(h, f) + Γ(f, k) Γ(h, g)`
    Γ_congr_ae_right hh (T.Γ_mem _ (mul_mem hf hg) k hk)
      (add_mem (mul_mem hf hgk) (mul_mem hg hfk)) (Γ_mul_left hf hg hk),
    Γ_add_right hh (mul_mem hf hgk) (mul_mem hg hfk), Γ_mul_right hh hf hgk,
    Γ_mul_right hh hg hfk, T.Γ_comm k hk f hf, T.Γ_comm k hk g hg]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  simp only [Pi.add_apply, Pi.mul_apply] at h₁ h₃ h₄ h₅ h₇ h₈ h₉ ⊢
  simp only [hessian_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]
  ring

/-- The Leibniz rule for the Hessian in its second argument,
$`H(h)(k, fg) = f H(h)(k, g) + g H(h)(k, f)`. -/
theorem hessian_mul_right (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hk : k ∈ T.A₀) :
    T.hessian h k (f * g) =ᵐ[T.μ] f * T.hessian h k g + g * T.hessian h k f := by
  filter_upwards [hessian_comm hh hk (mul_mem hf hg), hessian_mul_left hf hg hh hk,
    hessian_comm hh hg hk, hessian_comm hh hf hk] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-! ### The product rule for {forward}`Γ₂` -/

/-- $`L \Gamma(fg, h) = f L \Gamma(g, h) + g L \Gamma(f, h) + \Gamma(g, h) Lf + \Gamma(f, h) Lg
  + 2 \Gamma(f, \Gamma(g, h)) + 2 \Gamma(g, \Gamma(f, h))`,
by the Leibniz rule for {name}`Γ` and the fundamental identity. -/
private theorem L_Γ_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    ∀ᵐ x ∂T.μ, T.L (T.Γ (f * g) h) x =
      f x * T.L (T.Γ g h) x + g x * T.L (T.Γ f h) x + T.Γ g h x * T.L f x +
        T.Γ f h x * T.L g x + 2 * T.Γ f (T.Γ g h) x + 2 * T.Γ g (T.Γ f h) x := by
  have hgh := T.Γ_mem g hg h hh
  have hfh := T.Γ_mem f hf h hh
  filter_upwards [L_congr_ae (T.Γ_mem _ (mul_mem hf hg) h hh)
      (add_mem (mul_mem hf hgh) (mul_mem hg hfh)) (Γ_mul_left hf hg hh),
    L_add (mul_mem hf hgh) (mul_mem hg hfh), L_mul hf hgh, L_mul hg hfh] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

/-- $`\Gamma(L(fg), h) = f \Gamma(Lg, h) + g \Gamma(Lf, h) + Lg \, \Gamma(f, h) + Lf \, \Gamma(g, h)
  + 2 \Gamma(\Gamma(f, g), h)`,
by the fundamental identity and the Leibniz rule for {name}`Γ`. -/
private theorem Γ_L_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    ∀ᵐ x ∂T.μ, T.Γ (T.L (f * g)) h x =
      f x * T.Γ (T.L g) h x + g x * T.Γ (T.L f) h x + T.L g x * T.Γ f h x +
        T.L f x * T.Γ g h x + 2 * T.Γ (T.Γ f g) h x := by
  have hLf := T.L_mem f hf
  have hLg := T.L_mem g hg
  have hfLg := mul_mem hf hLg
  have hgLf := mul_mem hg hLf
  have h2Γ := SMulMemClass.smul_mem (2 : ℝ) (T.Γ_mem f hf g hg)
  filter_upwards [Γ_congr_ae_left (T.L_mem _ (mul_mem hf hg))
      (add_mem (add_mem hfLg hgLf) h2Γ) hh (L_mul hf hg),
    Γ_add_left (add_mem hfLg hgLf) h2Γ hh, Γ_add_left hfLg hgLf hh,
    Γ_smul_left 2 (T.Γ_mem f hf g hg) hh, Γ_mul_left hf hLg hh, Γ_mul_left hg hLf hh]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- The product rule $`\Gamma_2(fg, h) = f \Gamma_2(g, h) + g \Gamma_2(f, h) + 2 H(h)(f, g)`
(Bakry–Gentil–Ledoux, (3.3.3)–(3.3.4)). -/
theorem Γ₂_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ₂ (f * g) h =ᵐ[T.μ] f * T.Γ₂ g h + g * T.Γ₂ f h + (2 : ℝ) • T.hessian h f g := by
  filter_upwards [L_Γ_mul_left hf hg hh, Γ_L_mul_left hf hg hh,
    Γ_mul_left hf hg (T.L_mem h hh),
    Γ_congr_ae_right hf (T.Γ_mem g hg h hh) (T.Γ_mem h hh g hg) (T.Γ_comm g hg h hh),
    Γ_congr_ae_right hg (T.Γ_mem f hf h hh) (T.Γ_mem h hh f hf) (T.Γ_comm f hf h hh),
    T.Γ_comm _ (T.Γ_mem f hf g hg) h hh] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, Pi.mul_apply] at h₃
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Γ₂_apply, hessian_apply,
    h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- The product rule in the second argument,
$`\Gamma_2(h, fg) = f \Gamma_2(h, g) + g \Gamma_2(h, f) + 2 H(h)(f, g)`.
-/
theorem Γ₂_mul_right (hh : h ∈ T.A₀) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ₂ h (f * g) =ᵐ[T.μ] f * T.Γ₂ h g + g * T.Γ₂ h f + (2 : ℝ) • T.hessian h f g := by
  filter_upwards [Γ₂_comm hh (mul_mem hf hg), Γ₂_mul_left hf hg hh, Γ₂_comm hg hh,
    Γ₂_comm hf hh] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-! ### The integrated identity -/

/-- The integrated identity $`\int \Gamma_2(f, g) \, d\mu = \int Lf \, Lg \, d\mu`
(Bakry–Gentil–Ledoux, (3.3.8)): the term $`L \Gamma(f, g)` integrates to zero by invariance of
{name}`μ`, and the other two terms by integration by parts. -/
theorem integral_Γ₂ (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, T.Γ₂ f g x ∂T.μ = ∫ x, T.L f x * T.L g x ∂T.μ := by
  have hLf := T.L_mem f hf
  have hLg := T.L_mem g hg
  simp only [Γ₂_apply]
  have h₁ := integrable_of_mem (T.L_mem _ (T.Γ_mem f hf g hg))
  have h₂ := integrable_of_mem (T.Γ_mem f hf _ hLg)
  rw [integral_div, integral_sub (f := fun x ↦ T.L (T.Γ f g) x - T.Γ f (T.L g) x) (h₁.sub h₂)
      (integrable_of_mem (T.Γ_mem _ hLf g hg)),
    integral_sub h₁ h₂,
    T.integral_L _ (T.Γ_mem f hf g hg), integral_Γ hLf hg]
  have e := T.integral_mul_L f hf _ hLg
  simp only [mul_comm (T.L g _)] at e
  linarith

/-! ### The curvature-dimension condition -/

/-- The curvature-dimension condition $`\operatorname{CD}(\rho, n)` on the test algebra
(Bakry–Gentil–Ledoux, Definition 3.3.14): for every $`f \in A_0`,
$`\Gamma_2(f, f) \ge \rho \Gamma(f, f) + (Lf)^2 / n` almost everywhere. The dimension {lean}`n`
ranges over $`[1, \infty]`, and the term $`(Lf)^2 / n` is
$`\operatorname{toReal}(n^{-1}) \cdot (Lf)^2`, which vanishes for $`n = \infty`. -/
structure CD (T : DiffusionTriple E) (ρ : ℝ) (n : ℝ≥0∞) : Prop where
  /-- The dimension is at least $`1`. -/
  one_le : 1 ≤ n
  /-- The curvature-dimension inequality $`\rho \Gamma(f, f) + (Lf)^2 / n \le \Gamma_2(f, f)`. -/
  ae_le_Γ₂ : ∀ f ∈ T.A₀,
    (fun x ↦ ρ * T.Γ f f x + (n⁻¹).toReal * T.L f x ^ 2) ≤ᵐ[T.μ] T.Γ₂ f f

variable {ρ ρ' : ℝ} {n n' : ℝ≥0∞}

/-- $`\operatorname{CD}(\rho, n)` implies $`\operatorname{CD}(\rho', n')` for $`\rho' \le \rho` and
$`n \le n'`. -/
theorem CD.mono (h : T.CD ρ n) (hρ : ρ' ≤ ρ) (hn : n ≤ n') : T.CD ρ' n' where
  one_le := h.one_le.trans hn
  ae_le_Γ₂ f hf := by
    have hinv : (n'⁻¹).toReal ≤ (n⁻¹).toReal :=
      ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le h.one_le).ne')
        (ENNReal.inv_le_inv.2 hn)
    filter_upwards [h.ae_le_Γ₂ f hf, T.Γ_self_nonneg f hf] with x h₁ h₂
    have := mul_le_mul_of_nonneg_right hinv (sq_nonneg (T.L f x))
    rw [Pi.zero_apply] at h₂
    have := mul_le_mul_of_nonneg_right hρ h₂
    linarith

/-- The integrated curvature-dimension inequality: under $`\operatorname{CD}(\rho, n)`,
$`\rho \int \Gamma(f, f) \, d\mu + (1 / n) \int (Lf)^2 \, d\mu \le \int (Lf)^2 \, d\mu` for
$`f \in A_0`. -/
theorem CD.integral_le (h : T.CD ρ n) (hf : f ∈ T.A₀) :
    ρ * ∫ x, T.Γ f f x ∂T.μ + (n⁻¹).toReal * ∫ x, T.L f x ^ 2 ∂T.μ ≤
      ∫ x, T.L f x ^ 2 ∂T.μ := by
  have hLf := T.L_mem f hf
  have hsq : Integrable (fun x ↦ T.L f x ^ 2) T.μ := by
    simpa only [sq] using integrable_mul_of_mem hLf hLf
  have hΓ := integrable_of_mem (T.Γ_mem f hf f hf)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hΓ.const_mul ρ)
    (hsq.const_mul _)]
  calc ∫ x, ρ * T.Γ f f x + (n⁻¹).toReal * T.L f x ^ 2 ∂T.μ
      ≤ ∫ x, T.Γ₂ f f x ∂T.μ :=
        integral_mono_ae ((hΓ.const_mul ρ).add (hsq.const_mul _))
          (integrable_of_mem (Γ₂_mem hf hf)) (h.ae_le_Γ₂ f hf)
    _ = ∫ x, T.L f x ^ 2 ∂T.μ := by simp only [integral_Γ₂ hf hf, sq]

end DiffusionTriple

end TauCeti
