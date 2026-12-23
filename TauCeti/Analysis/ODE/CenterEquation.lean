/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar center equation at a degenerate end

Near a degenerate critical point whose linearization has a one-dimensional kernel and a nonzero
quadratic fold coefficient $`\kappa`, the component $`\beta` of a gradient trajectory along the
kernel (its _center amplitude_) satisfies, after reduction to a center manifold, the scalar equation

$`\beta' = -\kappa \beta^2 + o(\beta^2)` as $`s \to +\infty`.

This file shows that, when $`\kappa > 0`, such an amplitude which tends to $`0` and is not
eventually zero decays polynomially rather than exponentially, at the exact rate of the model
solution $`\beta(s) = (\kappa s)^{-1}` of $`\beta' = -\kappa \beta^2`:

* it is eventually positive
  ({forward (full := TauCeti.IsCenterEquationSolution.eventually_pos)}`IsCenterEquationSolution.eventually_pos`);
  without the nonvanishing assumption, it is either eventually zero or eventually positive
  ({forward (full := TauCeti.IsCenterEquationSolution.eventuallyEq_zero_or_eventually_pos)}`IsCenterEquationSolution.eventuallyEq_zero_or_eventually_pos`);
* $`s \beta(s) \to \kappa^{-1}`
  ({forward (full := TauCeti.IsCenterEquationSolution.tendsto_mul)}`IsCenterEquationSolution.tendsto_mul`),
  that is $`\beta \sim (\kappa s)^{-1}`
  ({forward (full := TauCeti.IsCenterEquationSolution.isEquivalent)}`IsCenterEquationSolution.isEquivalent`),
  and $`\beta' \sim -(\kappa s^2)^{-1}`
  ({forward (full := TauCeti.IsCenterEquationSolution.isEquivalent_deriv)}`IsCenterEquationSolution.isEquivalent_deriv`);
* hence the two-sided bounds $`c s^{-1} \le \beta(s) \le C s^{-1}` and
  $`c s^{-2} \le |\beta'(s)| \le C s^{-2}` for large $`s` (equivalently with $`1 + s` in place of
  $`s`), stated as {name}`Asymptotics.IsTheta` relations
  ({forward (full := TauCeti.IsCenterEquationSolution.isTheta)}`IsCenterEquationSolution.isTheta`,
  {forward (full := TauCeti.IsCenterEquationSolution.isTheta_deriv)}`IsCenterEquationSolution.isTheta_deriv`).

The remainder is only assumed to be $`o(\beta^2)`, which includes the usual $`O(\beta^3)` remainder
of a center manifold reduction since $`\beta \to 0` ({name}`Asymptotics.IsBigO.trans_isLittleO`). It
may depend on $`s`, so that the transverse components of the trajectory can enter it.

For an autonomous equation $`\beta' = f(\beta)` with $`f(0) = f'(0) = 0` and $`f''(0) = -2\kappa`,
the vector field is $`f(x) = -\kappa x^2 + o(x^2)`
({forward}`TauCeti.isLittleO_add_mul_sq_nhds_zero`), so every solution tending to $`0` solves the
center equation ({forward}`TauCeti.isCenterEquationSolution_comp`). If moreover $`\kappa > 0` and
the solution is not eventually zero, the second derivative $`\beta'' = f'(\beta) f(\beta)` is
equivalent to $`2 (\kappa s^3)^{-1}`, the second derivative of the model solution
({forward (full := TauCeti.IsCenterEquationSolution.isEquivalent_comp_mul)}`IsCenterEquationSolution.isEquivalent_comp_mul`),
so $`\beta'' =\Theta s^{-3}`
({forward (full := TauCeti.IsCenterEquationSolution.isTheta_comp_mul)}`IsCenterEquationSolution.isTheta_comp_mul`).
Both hold for $`f'(\beta) \beta'` with any solution $`\beta` of the center equation with derivative
$`\beta'`.

## Main definitions

* {forward_lean}`TauCeti.IsCenterEquationSolution κ β β'`: $`\beta` has derivative $`\beta'` near
  $`+\infty`, satisfies $`\beta' + \kappa \beta^2 = o(\beta^2)` and tends to $`0`.

## Implementation notes

The proof passes to $`y = 1 / \beta`: the equation becomes $`y' = \kappa + o(1)`, so
$`y(s) / s \to \kappa` by the mean value inequality
({name}`TauCeti.tendsto_inv_smul_atTop_of_tendsto_deriv`). Positivity comes from monotonicity:
$`\beta' \le -(\kappa / 2) \beta^2 \le 0` eventually, so $`\beta` decreases to its limit $`0`.

## References

* J. Carr, _Applications of Centre Manifold Theory_, Springer, 1981, Chapter 2: the reduced
  equation on a center manifold.
-/

public section

open Filter Topology Asymptotics Set

namespace TauCeti

/-- {lean}`β` solves the *scalar center equation* $`\beta' = -\kappa \beta^2 + o(\beta^2)` near
$`+\infty`, with derivative {lean}`β'`, and tends to $`0`. This is the equation of the center
amplitude of a trajectory that converges to a degenerate critical point with fold coefficient
{lean}`κ`. -/
structure IsCenterEquationSolution (κ : ℝ) (β β' : ℝ → ℝ) : Prop where
  /-- {lean}`β` has derivative {lean}`β'` near $`+\infty`. -/
  hasDerivAt : ∀ᶠ s in atTop, HasDerivAt β (β' s) s
  /-- The remainder $`\beta' + \kappa \beta^2` is negligible compared with $`\beta^2`. -/
  isLittleO : (fun s ↦ β' s + κ * β s ^ 2) =o[atTop] fun s ↦ β s ^ 2
  /-- {lean}`β` tends to $`0` at $`+\infty`. -/
  tendsto : Tendsto β atTop (𝓝 0)

/-- The model solution $`\beta(s) = (\kappa s)^{-1}` of $`\beta' = -\kappa \beta^2`. -/
theorem isCenterEquationSolution_inv_mul {κ : ℝ} (hκ : κ ≠ 0) :
    IsCenterEquationSolution κ (fun s ↦ (κ * s)⁻¹) fun s ↦ -(κ * s ^ 2)⁻¹ where
  hasDerivAt := by
    filter_upwards [eventually_ne_atTop 0] with s hs
    convert ((hasDerivAt_id' s).const_mul κ).inv (mul_ne_zero hκ hs) using 1
    field_simp
  isLittleO := by
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_atTop 0] with s hs
    field_simp
    ring
  tendsto := by
    have := tendsto_inv_atTop_zero.const_mul κ⁻¹
    rw [mul_zero] at this
    exact this.congr fun s ↦ (mul_inv κ s).symm

namespace IsCenterEquationSolution

variable {κ : ℝ} {β β' : ℝ → ℝ}

/-- Eventually $`\beta' \le -(\kappa / 2) \beta^2`. -/
private lemma eventually_deriv_le (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) :
    ∀ᶠ s in atTop, β' s ≤ -(κ / 2) * β s ^ 2 := by
  filter_upwards [h.isLittleO.def (half_pos hκ)] with s hs
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, sq_abs] at hs
  linarith [le_abs_self (β' s + κ * β s ^ 2)]

/-- For $`\kappa > 0`, a solution of the center equation is eventually antitone. -/
theorem exists_antitoneOn_Ici (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) :
    ∃ a, AntitoneOn β (Ici a) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.hasDerivAt.and (h.eventually_deriv_le hκ))
  refine ⟨a, antitoneOn_of_hasDerivWithinAt_nonpos (f' := β') (convex_Ici a)
    (fun s hs ↦ (ha s hs).1.continuousAt.continuousWithinAt) ?_ ?_⟩ <;> rw [interior_Ici]
  · exact fun s hs ↦ (ha s hs.le).1.hasDerivWithinAt
  · intro s hs
    nlinarith [(ha s hs.le).2, sq_nonneg (β s)]

/-- For $`\kappa > 0`, a solution of the center equation is eventually nonnegative: it decreases to
its limit $`0`. -/
theorem eventually_nonneg (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) :
    ∀ᶠ s in atTop, 0 ≤ β s := by
  obtain ⟨a, ha⟩ := h.exists_antitoneOn_Ici hκ
  filter_upwards [eventually_ge_atTop a] with s hs
  by_contra! hneg
  obtain ⟨t, ht, hst⟩ :=
    ((h.tendsto.eventually (lt_mem_nhds hneg)).and (eventually_ge_atTop s)).exists
  exact absurd ht (not_lt.2 (ha (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst))

/-- For $`\kappa > 0`, a solution of the center equation is either eventually zero or eventually
positive. -/
theorem eventuallyEq_zero_or_eventually_pos (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) :
    β =ᶠ[atTop] 0 ∨ ∀ᶠ s in atTop, 0 < β s := by
  obtain ⟨a, ha⟩ := h.exists_antitoneOn_Ici hκ
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h.eventually_nonneg hκ)
  by_cases hz : ∃ s ≥ max a b, β s = 0
  · -- Once `β` vanishes it stays at `0`, being antitone and nonnegative.
    obtain ⟨s, hs, hs0⟩ := hz
    refine Or.inl ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    have hat : a ≤ s := (le_max_left a b).trans hs
    have hts := ha (mem_Ici.2 hat) (mem_Ici.2 (hat.trans ht)) ht
    rw [hs0] at hts
    exact le_antisymm hts (hb t (((le_max_right a b).trans hs).trans ht))
  · push Not at hz
    refine Or.inr ?_
    filter_upwards [eventually_ge_atTop (max a b)] with s hs
    exact (hb s ((le_max_right a b).trans hs)).lt_of_ne (hz s hs).symm

/-- For $`\kappa > 0`, a solution of the center equation that is not eventually zero is eventually
positive. -/
theorem eventually_pos (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ)
    (hne : ¬β =ᶠ[atTop] 0) : ∀ᶠ s in atTop, 0 < β s :=
  (h.eventuallyEq_zero_or_eventually_pos hκ).resolve_left hne

/-- *Polynomial decay at the exact rate.* For $`\kappa > 0`, a solution of the center equation that
is not eventually zero satisfies $`s \beta(s) \to \kappa^{-1}`. -/
theorem tendsto_mul (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) (hne : ¬β =ᶠ[atTop] 0) :
    Tendsto (fun s ↦ s * β s) atTop (𝓝 κ⁻¹) := by
  have hpos := h.eventually_pos hκ hne
  -- The reciprocal `y = 1 / β` satisfies `y' = κ - (β' + κ β²) / β² = κ + o(1)`.
  have hinv : ∀ᶠ s in atTop,
      HasDerivAt (fun s ↦ (β s)⁻¹) (κ - (β' s + κ * β s ^ 2) / β s ^ 2) s := by
    filter_upwards [h.hasDerivAt, hpos] with s hs hs0
    convert hs.inv hs0.ne' using 1
    field_simp
    ring
  have hlim : Tendsto (fun s ↦ κ - (β' s + κ * β s ^ 2) / β s ^ 2) atTop (𝓝 κ) := by
    simpa using h.isLittleO.tendsto_div_nhds_zero.const_sub κ
  refine ((tendsto_inv_smul_atTop_of_tendsto_deriv hinv hlim).inv₀ hκ.ne').congr' ?_
  filter_upwards [hpos] with s _
  simp [mul_comm]

/-- For $`\kappa > 0`, a solution of the center equation that is not eventually zero is
asymptotically equivalent to the model solution $`(\kappa s)^{-1}`. -/
theorem isEquivalent (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) (hne : ¬β =ᶠ[atTop] 0) :
    β ~[atTop] fun s ↦ (κ * s)⁻¹ := by
  refine isEquivalent_of_tendsto_one ?_
  have := (h.tendsto_mul hκ hne).const_mul κ
  rw [mul_inv_cancel₀ hκ.ne'] at this
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s _
  simp only [Pi.div_apply, div_inv_eq_mul]
  ring

/-- For $`\kappa > 0`, the derivative of a solution of the center equation that is not eventually
zero is asymptotically equivalent to the derivative $`-(\kappa s^2)^{-1}` of the model solution. -/
theorem isEquivalent_deriv (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ)
    (hne : ¬β =ᶠ[atTop] 0) : β' ~[atTop] fun s ↦ -(κ * s ^ 2)⁻¹ := by
  -- First `β' ~ -κ β²`, since the remainder is `o(β²)`.
  have h₁ : β' ~[atTop] fun s ↦ -κ * β s ^ 2 :=
    (h.isLittleO.trans_isBigO
      ((isTheta_const_mul_left (neg_ne_zero.2 hκ.ne')).2 (isTheta_refl _ _)).2).congr_left
      fun s ↦ by simp
  have h₂ : (fun s ↦ -κ * β s ^ 2) ~[atTop] fun s ↦ -κ * (κ * s)⁻¹ ^ 2 :=
    (IsEquivalent.refl (u := fun _ ↦ -κ)).mul ((h.isEquivalent hκ hne).pow 2)
  refine (h₁.trans h₂).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  field_simp

/-- *Two-sided polynomial bounds.* For $`\kappa > 0`, a solution of the center equation that is not
eventually zero satisfies $`\beta =\Theta s^{-1}` at $`+\infty`: $`c / s \le \beta(s) \le C / s` for
large $`s`. -/
theorem isTheta (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) (hne : ¬β =ᶠ[atTop] 0) :
    β =Θ[atTop] fun s ↦ s⁻¹ :=
  (h.isEquivalent hκ hne).isTheta.trans <|
    EventuallyEq.trans_isTheta (f₂ := fun s ↦ κ⁻¹ * s⁻¹) (.of_forall fun s ↦ mul_inv κ s)
      ((isTheta_const_mul_left (inv_ne_zero hκ.ne')).2 (isTheta_refl _ _))

/-- *Two-sided polynomial bounds on the derivative.* For $`\kappa > 0`, the derivative of a solution
of the center equation that is not eventually zero satisfies $`\beta' =\Theta (s^2)^{-1}` at
$`+\infty`. -/
theorem isTheta_deriv (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ)
    (hne : ¬β =ᶠ[atTop] 0) : β' =Θ[atTop] fun s ↦ (s ^ 2)⁻¹ :=
  (h.isEquivalent_deriv hκ hne).isTheta.trans <|
    EventuallyEq.trans_isTheta (f₂ := fun s ↦ -κ⁻¹ * (s ^ 2)⁻¹)
      (.of_forall fun s ↦ by simp only [mul_inv, neg_mul])
      ((isTheta_const_mul_left (neg_ne_zero.2 (inv_ne_zero hκ.ne'))).2 (isTheta_refl _ _))

end IsCenterEquationSolution

/-! ### The autonomous center equation -/

section Autonomous

variable {κ : ℝ} {β f f' : ℝ → ℝ}

/-- *The reduced vector field of a fold.* Let {lean}`f` be differentiable near $`0` with
$`f(0) = 0`, $`f'(0) = 0` and $`f''(0) = -2\kappa`. Then $`f(x) = -\kappa x^2 + o(x^2)` as
$`x \to 0`. -/
theorem isLittleO_add_mul_sq_nhds_zero (hf : ∀ᶠ x in 𝓝 0, HasDerivAt f (f' x) x) (hf₀ : f 0 = 0)
    (hf'₀ : f' 0 = 0) (hf' : HasDerivAt f' (-(2 * κ)) 0) :
    (fun x ↦ f x + κ * x ^ 2) =o[𝓝 0] fun x ↦ x ^ 2 := by
  -- The second-order Taylor expansion at `0`, with `f''(0) = -2κ` viewed as a bilinear map.
  have := isLittleO_sub_taylor_two_of_hasFDerivAt (hf.mono fun x hx ↦ hx.hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).hasFDerivAt.comp 0
      hf'.hasFDerivAt)
  convert this using 2 with x
  · simp only [hf₀, sub_zero, hf'₀, ContinuousLinearMap.toSpanSingleton_zero, zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_neg, ContinuousLinearEquiv.coe_coe, map_neg, neg_apply,
      ContinuousLinearMap.toSpanSingletonCLE_apply_apply, sub_neg_eq_add, add_right_inj]
    ring
  · simp only [sub_zero, Real.norm_eq_abs, sq_abs]

/-- *The autonomous center equation.* Let {lean}`f` be differentiable near $`0` with $`f(0) = 0`,
$`f'(0) = 0` and $`f''(0) = -2\kappa`. A solution {lean}`β` of $`\beta' = f(\beta)` that tends to
$`0` at $`+\infty` solves the center equation $`\beta' = -\kappa \beta^2 + o(\beta^2)`. -/
theorem isCenterEquationSolution_comp (hf : ∀ᶠ x in 𝓝 0, HasDerivAt f (f' x) x) (hf₀ : f 0 = 0)
    (hf'₀ : f' 0 = 0) (hf' : HasDerivAt f' (-(2 * κ)) 0)
    (hβ : ∀ᶠ s in atTop, HasDerivAt β (f (β s)) s) (hlim : Tendsto β atTop (𝓝 0)) :
    IsCenterEquationSolution κ β fun s ↦ f (β s) where
  hasDerivAt := hβ
  isLittleO := (isLittleO_add_mul_sq_nhds_zero hf hf₀ hf'₀ hf').comp_tendsto hlim
  tendsto := hlim

namespace IsCenterEquationSolution

/-- *Second derivative at the exact rate.* Let $`\kappa > 0`, and let {lean}`β` be a solution of the
center equation with derivative {lean}`β'`, not eventually zero, and let $`f'(0) = 0` and
$`f''(0) = -2\kappa`. Then $`f'(\beta) \beta'` is asymptotically equivalent to
$`2 (\kappa s^3)^{-1}`, the second derivative of the model solution $`(\kappa s)^{-1}`. For a
solution of the autonomous equation $`\beta' = f(\beta)`, where $`f` has derivative {lean}`f'` near
$`0`, $`f'(\beta) f(\beta)` is $`\beta''` by the chain rule. -/
theorem isEquivalent_comp_mul {β' : ℝ → ℝ} (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ)
    (hne : ¬β =ᶠ[atTop] 0) (hf'₀ : f' 0 = 0) (hf' : HasDerivAt f' (-(2 * κ)) 0) :
    (fun s ↦ f' (β s) * β' s) ~[atTop] fun s ↦ 2 * (κ * s ^ 3)⁻¹ := by
  -- `f' x ~ -2 κ x` at `0`, hence `f'(β) ~ -2 κ β ~ -2 κ (κ s)⁻¹`.
  have hf'eq : f' ~[𝓝 0] fun x ↦ -(2 * κ) * x := by
    simpa [hf'₀, Function.comp_def, mul_comm] using
      hf'.isEquivalent_sub (neg_ne_zero.2 (by positivity))
  have h₁ : (fun s ↦ f' (β s)) ~[atTop] fun s ↦ -(2 * κ) * (κ * s)⁻¹ :=
    (hf'eq.comp_tendsto h.tendsto).trans
      ((IsEquivalent.refl (u := fun _ ↦ -(2 * κ))).mul (h.isEquivalent hκ hne))
  refine (h₁.mul (h.isEquivalent_deriv hκ hne)).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  simp only [Pi.mul_apply]
  field_simp

/-- *Two-sided polynomial bounds on the second derivative.* Under the hypotheses of
{name}`IsCenterEquationSolution.isEquivalent_comp_mul`, $`f'(\beta) \beta' =\Theta (s^3)^{-1}` at
$`+\infty`. -/
theorem isTheta_comp_mul {β' : ℝ → ℝ} (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ)
    (hne : ¬β =ᶠ[atTop] 0) (hf'₀ : f' 0 = 0) (hf' : HasDerivAt f' (-(2 * κ)) 0) :
    (fun s ↦ f' (β s) * β' s) =Θ[atTop] fun s ↦ (s ^ 3)⁻¹ :=
  (h.isEquivalent_comp_mul hκ hne hf'₀ hf').isTheta.trans <|
    EventuallyEq.trans_isTheta (f₂ := fun s ↦ 2 * κ⁻¹ * (s ^ 3)⁻¹)
      (.of_forall fun s ↦ by simp only [mul_inv, mul_assoc])
      ((isTheta_const_mul_left (mul_ne_zero two_ne_zero (inv_ne_zero hκ.ne'))).2
        (isTheta_refl _ _))

end IsCenterEquationSolution

end Autonomous

end TauCeti
