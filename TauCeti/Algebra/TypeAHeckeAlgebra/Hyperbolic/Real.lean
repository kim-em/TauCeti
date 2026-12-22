/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Analytic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# The positive-real hyperbolic projection parameter family

In {module}`TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic`, at the Hecke parameter
$`q = \exp(-\theta)` and rescaled braid generators $`\gamma_i = I \exp(-\alpha) \cdot T_i`, the
positive and negative stabilization constants of a Markov trace with native projection parameter
$`\eta` agree (when $`\cosh\alpha \cosh\theta \ne 0`) if and only if
$`\eta = (1 - \tanh\alpha \tanh\theta) / 2` ({name}`TauCeti.hyperbolicProjParam`), while the
complementary projection convention assigns $`1 - \eta = (1 + \tanh\alpha \tanh\theta) / 2`
({name}`TauCeti.hyperbolicWenzlProjParam`).

This file develops the real parameter family $`\alpha, \theta \in \mathbb{R}`
($`Q = \exp(-2\theta) > 0`), without any root-of-unity dependencies:

* For $`0 < \theta`, $`\alpha \mapsto (1 - \tanh\alpha \tanh\theta) / 2` is a strictly decreasing
  bijection from $`\mathbb{R}` onto the open interval $`(Q / (1 + Q), 1 / (1 + Q))`, with
  $`\alpha \to \pm\infty` endpoint limits $`Q / (1 + Q)` and $`1 / (1 + Q)`.
* For every real $`\theta`, the closure of the range is
  $`[\min(1 / (1 + Q), Q / (1 + Q)), \max(1 / (1 + Q), Q / (1 + Q))]` (reducing to $`\{1 / 2\}` at
  $`\theta = 0`, $`Q = 1`), and its endpoints {name}`sInf` and {name}`sSup` tend to $`0` and $`1`
  as $`\theta \to \pm\infty`.

## Main definitions

* {forward}`TauCeti.realHyperbolicProjParam`: the real native hyperbolic projection parameter
  $`(1 - \tanh\alpha \tanh\theta) / 2`.
* {forward}`TauCeti.realHyperbolicWenzlProjParam`: the real complementary hyperbolic projection
  parameter $`(1 + \tanh\alpha \tanh\theta) / 2`.

## Main results

* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_hyperbolicGen_ofReal_eq_iff`: for
  real $`\alpha, \theta`, the stabilization constants agree if and only if
  {forward_lean (ns := TauCeti)}`η = realHyperbolicProjParam α θ`.
* {forward}`TauCeti.tendsto_realHyperbolicProjParam_atTop` and
  {forward}`TauCeti.tendsto_realHyperbolicProjParam_atBot`: the $`\alpha \to \pm\infty` endpoint
  limits.
* {forward}`TauCeti.bijOn_realHyperbolicProjParam`,
  {forward}`TauCeti.range_realHyperbolicProjParam_of_ne_zero`, and
  {forward}`TauCeti.closure_range_realHyperbolicProjParam`: the monotone bijection onto the open
  interval for $`0 < \theta` and its range and closure for every real $`\theta`.
* {forward}`TauCeti.sInf_range_realHyperbolicProjParam`,
  {forward}`TauCeti.sSup_range_realHyperbolicProjParam`, and
  {forward}`TauCeti.tendsto_sInf_range_realHyperbolicProjParam_atTop`: the interval endpoints and
  their scalar limits $`\{0, 1\}` as $`\theta \to \pm\infty`.
* {forward}`TauCeti.inv_four_mul_cosh_sq_eq_mul_one_sub_iff`,
  {forward}`TauCeti.inv_four_mul_cosh_sq_le_mul_one_sub_iff`, and
  {forward}`TauCeti.inv_four_mul_cosh_sq_lt_mul_one_sub_iff`: the quadratic boundary relation
  $`(4 \cosh^2\theta)^{-1} = \eta (1 - \eta)` and its closed and open interval characterizations.

## References

* V. F. R. Jones, _Hecke algebra representations of braid groups and link polynomials_,
  Ann. of Math. 126 (1987), 335–388, Section 6.
* H. Wenzl, _Hecke algebras of type $`A_n` and subfactors_, Invent. Math. 92 (1988), 349–383, §§2–3.
-/

public section

open Complex
open scoped Real Topology

namespace TauCeti

/-- The real native hyperbolic projection parameter {lean}`(1 - Real.tanh α * Real.tanh θ) / 2`. -/
noncomputable def realHyperbolicProjParam (α θ : ℝ) : ℝ :=
  (1 - Real.tanh α * Real.tanh θ) / 2

/-- The real Wenzl hyperbolic projection parameter {lean}`(1 + Real.tanh α * Real.tanh θ) / 2`. -/
noncomputable def realHyperbolicWenzlProjParam (α θ : ℝ) : ℝ :=
  (1 + Real.tanh α * Real.tanh θ) / 2

/-- Defining formula for {name}`realHyperbolicProjParam`. -/
theorem realHyperbolicProjParam_def (α θ : ℝ) :
    realHyperbolicProjParam α θ = (1 - Real.tanh α * Real.tanh θ) / 2 := (rfl)

/-- Defining formula for {name}`realHyperbolicWenzlProjParam`. -/
theorem realHyperbolicWenzlProjParam_def (α θ : ℝ) :
    realHyperbolicWenzlProjParam α θ = (1 + Real.tanh α * Real.tanh θ) / 2 := (rfl)

/-- Coercion of {name}`realHyperbolicProjParam` to $`\mathbb{C}` agrees with
{name}`hyperbolicProjParam`. -/
@[simp]
theorem ofReal_realHyperbolicProjParam (α θ : ℝ) :
    (realHyperbolicProjParam α θ : ℂ) = hyperbolicProjParam α θ := by
  simp [realHyperbolicProjParam_def, hyperbolicProjParam_def]

/-- Coercion of {name}`realHyperbolicWenzlProjParam` to $`\mathbb{C}` agrees with
{name}`hyperbolicWenzlProjParam`. -/
@[simp]
theorem ofReal_realHyperbolicWenzlProjParam (α θ : ℝ) :
    (realHyperbolicWenzlProjParam α θ : ℂ) = hyperbolicWenzlProjParam α θ := by
  simp [realHyperbolicWenzlProjParam_def, hyperbolicWenzlProjParam_def]

/-- {name}`realHyperbolicWenzlProjParam` is $`1` minus {name}`realHyperbolicProjParam`. -/
theorem realHyperbolicWenzlProjParam_eq_one_sub (α θ : ℝ) :
    realHyperbolicWenzlProjParam α θ = 1 - realHyperbolicProjParam α θ := by
  rw [realHyperbolicWenzlProjParam_def, realHyperbolicProjParam_def]
  ring

/-- The real native and Wenzl hyperbolic projection parameters sum to $`1`. -/
theorem realHyperbolicProjParam_add_realHyperbolicWenzlProjParam (α θ : ℝ) :
    realHyperbolicProjParam α θ + realHyperbolicWenzlProjParam α θ = 1 := by
  rw [realHyperbolicWenzlProjParam_eq_one_sub]
  ring

/-- Negating {lean}`α` exchanges the real native and Wenzl hyperbolic projection parameters. -/
@[simp]
theorem realHyperbolicProjParam_neg_left (α θ : ℝ) :
    realHyperbolicProjParam (-α) θ = realHyperbolicWenzlProjParam α θ := by
  simp [realHyperbolicProjParam_def, realHyperbolicWenzlProjParam_def, Real.tanh_neg,
    sub_eq_add_neg]

/-- Negating {lean}`θ` exchanges the real native and Wenzl hyperbolic projection parameters. -/
@[simp]
theorem realHyperbolicProjParam_neg_right (α θ : ℝ) :
    realHyperbolicProjParam α (-θ) = realHyperbolicWenzlProjParam α θ := by
  simp [realHyperbolicProjParam_def, realHyperbolicWenzlProjParam_def, Real.tanh_neg,
    sub_eq_add_neg]

/-- Negating {lean}`α` turns the real Wenzl hyperbolic projection parameter into the native one. -/
@[simp]
theorem realHyperbolicWenzlProjParam_neg_left (α θ : ℝ) :
    realHyperbolicWenzlProjParam (-α) θ = realHyperbolicProjParam α θ := by
  simp [realHyperbolicProjParam_def, realHyperbolicWenzlProjParam_def, Real.tanh_neg,
    sub_eq_add_neg]

/-- Negating {lean}`θ` turns the real Wenzl hyperbolic projection parameter into the native one. -/
@[simp]
theorem realHyperbolicWenzlProjParam_neg_right (α θ : ℝ) :
    realHyperbolicWenzlProjParam α (-θ) = realHyperbolicProjParam α θ := by
  simp [realHyperbolicProjParam_def, realHyperbolicWenzlProjParam_def, Real.tanh_neg,
    sub_eq_add_neg]

/-- Negating both {lean}`α` and {lean}`θ` leaves {name}`realHyperbolicProjParam` unchanged. -/
theorem realHyperbolicProjParam_neg_neg (α θ : ℝ) :
    realHyperbolicProjParam (-α) (-θ) = realHyperbolicProjParam α θ := by
  simp

/-- At $`\alpha = 0`, {lean}`realHyperbolicProjParam 0 θ = 1 / 2` for every real {lean}`θ`. -/
@[simp]
theorem realHyperbolicProjParam_zero_left (θ : ℝ) : realHyperbolicProjParam 0 θ = 1 / 2 := by
  simp [realHyperbolicProjParam_def]

/-- At $`\theta = 0` ($`Q = 1`), {lean}`realHyperbolicProjParam α 0 = 1 / 2` for every real
{lean}`α`. -/
@[simp]
theorem realHyperbolicProjParam_zero_right (α : ℝ) : realHyperbolicProjParam α 0 = 1 / 2 := by
  simp [realHyperbolicProjParam_def]

/-- At $`\alpha = 0`, {lean}`realHyperbolicWenzlProjParam 0 θ = 1 / 2` for every real {lean}`θ`. -/
@[simp]
theorem realHyperbolicWenzlProjParam_zero_left (θ : ℝ) :
    realHyperbolicWenzlProjParam 0 θ = 1 / 2 := by
  simp [realHyperbolicWenzlProjParam_def]

/-- At $`\theta = 0` ($`Q = 1`), {lean}`realHyperbolicWenzlProjParam α 0 = 1 / 2` for every real
{lean}`α`. -/
@[simp]
theorem realHyperbolicWenzlProjParam_zero_right (α : ℝ) :
    realHyperbolicWenzlProjParam α 0 = 1 / 2 := by
  simp [realHyperbolicWenzlProjParam_def]

/-- On the real hyperbolic family ($`\alpha, \theta \in \mathbb{R}`), no nonvanishing
side-conditions are needed: the stabilization constants of a Markov trace with native parameter
{lean}`η` agree if and only if {lean}`η = realHyperbolicProjParam α θ`. -/
theorem InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_hyperbolicGen_ofReal_eq_iff {α θ : ℝ}
    {z η : ℂ} {τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam θ) →ₗ[ℂ] ℂ}
    (hτ : InfiniteTypeAHeckeAlgebra.IsMarkovTrace z τ)
    (hz : z = exp (-(θ : ℂ)) * η - exp (θ : ℂ) * (1 - η)) (n : ℕ) :
    τ (InfiniteTypeAHeckeAlgebra.hyperbolicGen α θ n) =
        τ ↑(InfiniteTypeAHeckeAlgebra.hyperbolicGen α θ n)⁻¹ ↔
      η = realHyperbolicProjParam α θ := by
  rw [hτ.map_hyperbolicGen_eq_map_inv_iff hz (cosh_ofReal_ne_zero α) (cosh_ofReal_ne_zero θ) n,
    ofReal_realHyperbolicProjParam]

/-- Negating {lean}`θ` leaves the range of {lean}`fun α ↦ realHyperbolicProjParam α θ` unchanged. -/
theorem range_realHyperbolicProjParam_neg (θ : ℝ) :
    (Set.range fun α ↦ realHyperbolicProjParam α (-θ)) =
      Set.range fun α ↦ realHyperbolicProjParam α θ := by
  ext y
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨-α, ?_⟩, fun ⟨α, hα⟩ ↦ ⟨-α, ?_⟩⟩
  · dsimp only at hα ⊢
    rw [← realHyperbolicProjParam_neg_neg (-α) θ, neg_neg, hα]
  · dsimp only at hα ⊢
    rw [realHyperbolicProjParam_neg_neg α θ, hα]

/-- *Upper-$`\alpha` endpoint limit.* For every real {lean}`θ`, as $`\alpha \to +\infty`,
{forward_lean}`realHyperbolicProjParam α θ` tends to
{lean}`Real.sigmoid (-(2 * θ)) = exp (-2 * θ) / (1 + exp (-2 * θ))`. -/
theorem tendsto_realHyperbolicProjParam_atTop (θ : ℝ) :
    Filter.Tendsto (fun α ↦ realHyperbolicProjParam α θ) Filter.atTop
      (𝓝 (Real.sigmoid (-(2 * θ)))) := by
  simp_rw [realHyperbolicProjParam_def, ← Real.one_sub_tanh_div_two]
  simpa using (tendsto_const_nhds.sub (Real.tendsto_tanh_atTop.mul_const _)).div_const 2

/-- *Lower-$`\alpha` endpoint limit.* For every real {lean}`θ`, as $`\alpha \to -\infty`,
{forward_lean}`realHyperbolicProjParam α θ` tends to
{lean}`Real.sigmoid (2 * θ) = 1 / (1 + exp (-2 * θ))`. -/
theorem tendsto_realHyperbolicProjParam_atBot (θ : ℝ) :
    Filter.Tendsto (fun α ↦ realHyperbolicProjParam α θ) Filter.atBot
      (𝓝 (Real.sigmoid (2 * θ))) := by
  simp_rw [realHyperbolicProjParam_def, ← Real.one_add_tanh_div_two]
  simpa using (tendsto_const_nhds.sub (Real.tendsto_tanh_atBot.mul_const _)).div_const 2

/-- For every real {lean}`θ`, as $`\alpha \to +\infty`,
{forward_lean}`realHyperbolicWenzlProjParam α θ` tends to
{lean}`Real.sigmoid (2 * θ) = 1 / (1 + exp (-2 * θ))`. -/
theorem tendsto_realHyperbolicWenzlProjParam_atTop (θ : ℝ) :
    Filter.Tendsto (fun α ↦ realHyperbolicWenzlProjParam α θ) Filter.atTop
      (𝓝 (Real.sigmoid (2 * θ))) := by
  simpa [Function.comp_def] using
    (tendsto_realHyperbolicProjParam_atBot θ).comp Filter.tendsto_neg_atTop_atBot

/-- For every real {lean}`θ`, as $`\alpha \to -\infty`,
{forward_lean}`realHyperbolicWenzlProjParam α θ` tends to
{lean}`Real.sigmoid (-(2 * θ)) = exp (-2 * θ) / (1 + exp (-2 * θ))`. -/
theorem tendsto_realHyperbolicWenzlProjParam_atBot (θ : ℝ) :
    Filter.Tendsto (fun α ↦ realHyperbolicWenzlProjParam α θ) Filter.atBot
      (𝓝 (Real.sigmoid (-(2 * θ)))) := by
  simpa [Function.comp_def] using
    (tendsto_realHyperbolicProjParam_atTop θ).comp Filter.tendsto_neg_atBot_atTop

/-- For $`0 < \theta`, {lean}`fun α ↦ realHyperbolicProjParam α θ` is strictly decreasing. -/
theorem strictAnti_realHyperbolicProjParam {θ : ℝ} (hθ : 0 < θ) :
    StrictAnti fun α ↦ realHyperbolicProjParam α θ := by
  have ht : 0 < Real.tanh θ := by simpa using Real.tanh_strictMono hθ
  intro a b hab
  have h := mul_lt_mul_of_pos_right (Real.tanh_strictMono hab) ht
  dsimp only
  rw [realHyperbolicProjParam_def, realHyperbolicProjParam_def]
  linarith

/-- For $`0 < \theta`, {lean}`fun α ↦ realHyperbolicWenzlProjParam α θ` is strictly increasing. -/
theorem strictMono_realHyperbolicWenzlProjParam {θ : ℝ} (hθ : 0 < θ) :
    StrictMono fun α ↦ realHyperbolicWenzlProjParam α θ := by
  intro a b hab
  simpa only [realHyperbolicWenzlProjParam_eq_one_sub, sub_lt_sub_iff_left] using
    strictAnti_realHyperbolicProjParam hθ hab

/-- *Positive-real interval bijection ($`0 < \theta`).* For $`0 < \theta` (so
$`Q = \exp (-2 \cdot \theta) \in (0, 1)`), {lean}`fun α ↦ realHyperbolicProjParam α θ` is a
bijection from $`\mathbb{R}` onto the open interval
{forward_lean}`(Real.sigmoid (-(2 * θ)), Real.sigmoid (2 * θ)) = (Q / (1 + Q), 1 / (1 + Q))`. -/
theorem bijOn_realHyperbolicProjParam {θ : ℝ} (hθ : 0 < θ) :
    Set.BijOn (fun α ↦ realHyperbolicProjParam α θ) Set.univ
      (Set.Ioo (Real.sigmoid (-(2 * θ))) (Real.sigmoid (2 * θ))) := by
  have ht : 0 < Real.tanh θ := by simpa using Real.tanh_strictMono hθ
  have haff : Set.BijOn (fun t : ℝ ↦ (1 - t * Real.tanh θ) / 2) (Set.Ioo (-1 : ℝ) 1)
      (Set.Ioo ((1 - Real.tanh θ) / 2) ((1 + Real.tanh θ) / 2)) := by
    refine ⟨fun t ht' ↦ ⟨by nlinarith [ht'.2], by nlinarith [ht'.1]⟩,
      fun a _ b _ h ↦ mul_right_cancel₀ ht.ne' (by linarith), fun η hη ↦ ?_⟩
    refine ⟨(1 - 2 * η) / Real.tanh θ, ?_, ?_⟩
    · rw [Set.mem_Ioo, lt_div_iff₀ ht, div_lt_iff₀ ht]
      exact ⟨by linarith [hη.2], by linarith [hη.1]⟩
    · field_simp [ht.ne']
      ring
  rw [← Real.one_sub_tanh_div_two, ← Real.one_add_tanh_div_two]
  simpa only [Function.comp_def, ← realHyperbolicProjParam_def] using haff.comp Real.tanh_bijOn

/-- For $`0 < \theta`, Wenzl's parameter {lean}`fun α ↦ realHyperbolicWenzlProjParam α θ` is also a
bijection from $`\mathbb{R}` onto {lean}`(Real.sigmoid (-(2 * θ)), Real.sigmoid (2 * θ))`. -/
theorem bijOn_realHyperbolicWenzlProjParam {θ : ℝ} (hθ : 0 < θ) :
    Set.BijOn (fun α ↦ realHyperbolicWenzlProjParam α θ) Set.univ
      (Set.Ioo (Real.sigmoid (-(2 * θ))) (Real.sigmoid (2 * θ))) := by
  have hneg : Set.BijOn Neg.neg (Set.univ : Set ℝ) Set.univ :=
    ⟨fun _ _ ↦ trivial, neg_injective.injOn, fun x _ ↦ ⟨-x, trivial, neg_neg x⟩⟩
  simpa [Function.comp_def] using (bijOn_realHyperbolicProjParam hθ).comp hneg

/-- For $`0 < \theta`, the range of {lean}`fun α ↦ realHyperbolicProjParam α θ` is
{lean}`(Real.sigmoid (-(2 * θ)), Real.sigmoid (2 * θ))`. -/
theorem range_realHyperbolicProjParam_of_pos {θ : ℝ} (hθ : 0 < θ) :
    Set.range (fun α ↦ realHyperbolicProjParam α θ) =
      Set.Ioo (Real.sigmoid (-(2 * θ))) (Real.sigmoid (2 * θ)) := by
  rw [← Set.image_univ]
  exact (bijOn_realHyperbolicProjParam hθ).image_eq

/-- For every nonzero real {lean}`θ`, the range of {lean}`fun α ↦ realHyperbolicProjParam α θ` is
the open interval between {lean}`Real.sigmoid (2 * θ)` and {lean}`Real.sigmoid (-(2 * θ))`. -/
theorem range_realHyperbolicProjParam_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    Set.range (fun α ↦ realHyperbolicProjParam α θ) =
      Set.Ioo (min (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))))
        (max (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ)))) := by
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · have hle : Real.sigmoid (2 * θ) ≤ Real.sigmoid (-(2 * θ)) :=
      Real.sigmoid_le_iff.2 (by linarith)
    rw [← range_realHyperbolicProjParam_neg, range_realHyperbolicProjParam_of_pos (neg_pos.2 hlt),
      mul_neg, neg_neg, min_eq_left hle, max_eq_right hle]
  · have hle : Real.sigmoid (-(2 * θ)) ≤ Real.sigmoid (2 * θ) :=
      Real.sigmoid_le_iff.2 (by linarith)
    rw [range_realHyperbolicProjParam_of_pos hgt, min_eq_right hle, max_eq_left hle]

private theorem min_lt_max_realHyperbolicProjParam_endpoints {θ : ℝ} (hθ : θ ≠ 0) :
    min (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))) <
      max (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))) :=
  Set.nonempty_Ioo.1 (range_realHyperbolicProjParam_of_ne_zero hθ ▸ Set.range_nonempty _)

/-- *Closure of the real hyperbolic family.* For every real {lean}`θ` (including $`\theta = 0`,
where both sides equal {lean}`({1 / 2} : Set ℝ)`), the closure of the range of
{lean}`fun α ↦ realHyperbolicProjParam α θ` is the closed interval
{lean}`Set.Icc (min (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ)))) (max (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))))`.
-/
theorem closure_range_realHyperbolicProjParam (θ : ℝ) :
    closure (Set.range fun α ↦ realHyperbolicProjParam α θ) =
      Set.Icc (min (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))))
        (max (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ)))) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [Set.range_const, one_div]
  · rw [range_realHyperbolicProjParam_of_ne_zero hθ]
    exact closure_Ioo (min_lt_max_realHyperbolicProjParam_endpoints hθ).ne

/-- The greatest lower bound of {lean}`fun α ↦ realHyperbolicProjParam α θ` is
{lean}`min (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ)))`. -/
theorem sInf_range_realHyperbolicProjParam (θ : ℝ) :
    sInf (Set.range fun α ↦ realHyperbolicProjParam α θ) =
      min (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [Set.range_const, one_div]
  · rw [range_realHyperbolicProjParam_of_ne_zero hθ]
    exact csInf_Ioo (min_lt_max_realHyperbolicProjParam_endpoints hθ)

/-- The least upper bound of {lean}`fun α ↦ realHyperbolicProjParam α θ` is
{lean}`max (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ)))`. -/
theorem sSup_range_realHyperbolicProjParam (θ : ℝ) :
    sSup (Set.range fun α ↦ realHyperbolicProjParam α θ) =
      max (Real.sigmoid (2 * θ)) (Real.sigmoid (-(2 * θ))) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [Set.range_const, one_div]
  · rw [range_realHyperbolicProjParam_of_ne_zero hθ]
    exact csSup_Ioo (min_lt_max_realHyperbolicProjParam_endpoints hθ)

/-- *Scalar limit of the lower interval endpoint as $`\theta \to +\infty`.* As $`\theta \to +\infty`
($`Q \to 0^+`), the lower endpoint of the real hyperbolic interval tends to $`0 = a_{-1}(Q)`. -/
theorem tendsto_sInf_range_realHyperbolicProjParam_atTop :
    Filter.Tendsto (fun θ ↦ sInf (Set.range fun α ↦ realHyperbolicProjParam α θ)) Filter.atTop
      (𝓝 0) := by
  simp_rw [sInf_range_realHyperbolicProjParam]
  have h1 : Filter.Tendsto (fun θ : ℝ ↦ Real.sigmoid (2 * θ)) Filter.atTop (𝓝 1) :=
    Real.tendsto_sigmoid_atTop.comp (Filter.tendsto_id.const_mul_atTop zero_lt_two)
  have h2 : Filter.Tendsto (fun θ : ℝ ↦ Real.sigmoid (-(2 * θ))) Filter.atTop (𝓝 0) :=
    Real.tendsto_sigmoid_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop zero_lt_two))
  simpa using h1.min h2

/-- *Scalar limit of the upper interval endpoint as $`\theta \to +\infty`.* As $`\theta \to +\infty`
($`Q \to 0^+`), the upper endpoint of the real hyperbolic interval tends to $`1 = a_1(Q)`. -/
theorem tendsto_sSup_range_realHyperbolicProjParam_atTop :
    Filter.Tendsto (fun θ ↦ sSup (Set.range fun α ↦ realHyperbolicProjParam α θ)) Filter.atTop
      (𝓝 1) := by
  simp_rw [sSup_range_realHyperbolicProjParam]
  have h1 : Filter.Tendsto (fun θ : ℝ ↦ Real.sigmoid (2 * θ)) Filter.atTop (𝓝 1) :=
    Real.tendsto_sigmoid_atTop.comp (Filter.tendsto_id.const_mul_atTop zero_lt_two)
  have h2 : Filter.Tendsto (fun θ : ℝ ↦ Real.sigmoid (-(2 * θ))) Filter.atTop (𝓝 0) :=
    Real.tendsto_sigmoid_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop zero_lt_two))
  simpa using h1.max h2

/-- *Scalar limit of the lower interval endpoint as $`\theta \to -\infty`.* As $`\theta \to -\infty`
($`Q \to +\infty`), the lower endpoint of the real hyperbolic interval tends to $`0`. -/
theorem tendsto_sInf_range_realHyperbolicProjParam_atBot :
    Filter.Tendsto (fun θ ↦ sInf (Set.range fun α ↦ realHyperbolicProjParam α θ)) Filter.atBot
      (𝓝 0) := by
  have h : (fun θ : ℝ ↦ sInf (Set.range fun α ↦ realHyperbolicProjParam α θ)) =
      (fun θ : ℝ ↦ sInf (Set.range fun α ↦ realHyperbolicProjParam α (-θ))) := by
    ext θ; rw [range_realHyperbolicProjParam_neg]
  rw [h]
  exact tendsto_sInf_range_realHyperbolicProjParam_atTop.comp Filter.tendsto_neg_atBot_atTop

/-- *Scalar limit of the upper interval endpoint as $`\theta \to -\infty`.* As $`\theta \to -\infty`
($`Q \to +\infty`), the upper endpoint of the real hyperbolic interval tends to $`1`. -/
theorem tendsto_sSup_range_realHyperbolicProjParam_atBot :
    Filter.Tendsto (fun θ ↦ sSup (Set.range fun α ↦ realHyperbolicProjParam α θ)) Filter.atBot
      (𝓝 1) := by
  have h : (fun θ : ℝ ↦ sSup (Set.range fun α ↦ realHyperbolicProjParam α θ)) =
      (fun θ : ℝ ↦ sSup (Set.range fun α ↦ realHyperbolicProjParam α (-θ))) := by
    ext θ; rw [range_realHyperbolicProjParam_neg]
  rw [h]
  exact tendsto_sSup_range_realHyperbolicProjParam_atTop.comp Filter.tendsto_neg_atBot_atTop

private theorem one_div_one_add_exp_neg_two_mul_eq_sigmoid (θ : ℝ) :
    1 / (1 + Real.exp (-2 * θ)) = Real.sigmoid (2 * θ) := by
  rw [Real.sigmoid_def, one_div, neg_mul]

private theorem exp_neg_two_mul_div_one_add_eq_sigmoid_neg (θ : ℝ) :
    Real.exp (-2 * θ) / (1 + Real.exp (-2 * θ)) = Real.sigmoid (-(2 * θ)) := by
  rw [← Real.sigmoid_mul_rexp_neg (2 * θ), Real.sigmoid_def, div_eq_mul_inv, neg_mul, mul_comm]

/-- *Boundary relation $`\tau = \eta \cdot (1 - \eta)`.* For every real {lean}`θ` and {lean}`η`,
{forward_lean}`(4 * cosh θ ^ 2)⁻¹ = η * (1 - η)` holds if and only if {lean}`η` is one of the two
interval endpoints {lean}`Real.sigmoid (2 * θ)` or {lean}`Real.sigmoid (-(2 * θ))`. -/
theorem inv_four_mul_cosh_sq_eq_mul_one_sub_iff {θ η : ℝ} :
    (4 * Real.cosh θ ^ 2)⁻¹ = η * (1 - η) ↔
      η = Real.sigmoid (2 * θ) ∨ η = Real.sigmoid (-(2 * θ)) := by
  rw [← wenzlParam_neg_two_real_exp_neg_two_mul,
    wenzlParam_neg_two_eq_mul_one_sub_iff (by positivity),
    one_div_one_add_exp_neg_two_mul_eq_sigmoid, exp_neg_two_mul_div_one_add_eq_sigmoid_neg]

/-- *Closed-interval characterization {lean}`(4 * Real.cosh θ ^ 2)⁻¹ ≤ η * (1 - η)`.* For every real
{lean}`θ` and {lean}`η`, {lean}`(4 * Real.cosh θ ^ 2)⁻¹ ≤ η * (1 - η)` holds if and only if
{lean}`η` belongs to the closure of the real hyperbolic parameter family
{lean}`fun α ↦ realHyperbolicProjParam α θ`. -/
theorem inv_four_mul_cosh_sq_le_mul_one_sub_iff {θ η : ℝ} :
    (4 * Real.cosh θ ^ 2)⁻¹ ≤ η * (1 - η) ↔
      η ∈ closure (Set.range fun α ↦ realHyperbolicProjParam α θ) := by
  rw [← wenzlParam_neg_two_real_exp_neg_two_mul,
    wenzlParam_neg_two_le_mul_one_sub_iff (by positivity),
    one_div_one_add_exp_neg_two_mul_eq_sigmoid, exp_neg_two_mul_div_one_add_eq_sigmoid_neg,
    closure_range_realHyperbolicProjParam]

/-- *Open-interval characterization {lean}`(4 * Real.cosh θ ^ 2)⁻¹ < η * (1 - η)`.* For every real
{lean}`θ` and {lean}`η`, the strict inequality {lean}`(4 * Real.cosh θ ^ 2)⁻¹ < η * (1 - η)` holds
if and only if $`\theta \ne 0` and {forward_lean}`η = realHyperbolicProjParam α θ` for some
$`\alpha : \mathbb{R}`.
-/
theorem inv_four_mul_cosh_sq_lt_mul_one_sub_iff {θ η : ℝ} :
    (4 * Real.cosh θ ^ 2)⁻¹ < η * (1 - η) ↔
      θ ≠ 0 ∧ η ∈ Set.range fun α ↦ realHyperbolicProjParam α θ := by
  rw [← wenzlParam_neg_two_real_exp_neg_two_mul,
    wenzlParam_neg_two_lt_mul_one_sub_iff (by positivity),
    one_div_one_add_exp_neg_two_mul_eq_sigmoid, exp_neg_two_mul_div_one_add_eq_sigmoid_neg]
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  · simp [hθ, range_realHyperbolicProjParam_of_ne_zero hθ]

end TauCeti
