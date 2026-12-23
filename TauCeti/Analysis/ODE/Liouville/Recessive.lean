/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Liouville.Interval
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.ODE.SecondOrder.Linear
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Order.Filter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Recessive and dominant Liouville–Green solutions

Let $`I = (a_1, a_2)` be an open interval of $`\mathbb{R}`, with
$`-\infty \le a_1 < a_2 \le \infty`, let $`f` be positive on $`I` and let $`\xi` be a primitive of
$`f^{1/2}` there. The Liouville–Green approximants of the solutions of a second-order equation
$`w'' = q w` are

  $`y_- = f^{-1/4} e^{-\xi}` and $`y_+ = f^{-1/4} e^{\xi}`.

The limits $`x \to a_2-` and $`x \to a_1+` within $`I` are the images {name}`Filter.map` of the
coercion along {name}`Filter.atTop` and $`\operatorname{map}(\uparrow, \operatorname{atBot})` of the
filters {name}`Filter.atTop` and {name}`Filter.atBot` on the subtype $`I`. For $`I = (a_1, a_2)`
with $`a_2` finite, the first is $`\mathcal{N}[<] a_2` ({name}`map_coe_Ioo_atTop`); for
$`I = (a_1, \infty)` it is {name}`Filter.atTop` ({name}`Filter.map_val_Ioi_atTop`), and dually at
the left end.

When $`\xi(x) \to \infty` as $`x \to a_2-`, a solution $`w_2 \sim y_-` is _recessive_ at $`a_2`, and
every solution whose Wronskian with it does not vanish is _dominant_. Precisely, if $`w_2 \sim y_-`
as $`x \to a_2-` then every solution $`w` satisfies

  $`w / y_+ \to W(w_2, w) / 2` as $`x \to a_2-`,

where $`W(w_2, w) = w_2 w' - w_2' w` is the (constant) Wronskian
({forward}`TauCeti.tendsto_div_liouvilleGreen_atTop`). Consequently:
* every solution $`w` with $`W(w_2, w) \ne 0` satisfies $`w_2 / w \to 0`
  ({forward}`TauCeti.tendsto_div_of_wronskian_ne_zero_atTop`);
* if $`q` is continuous on $`I`, then $`w_2` is the only solution with $`w_2 \sim y_-`
  ({forward}`TauCeti.eqOn_of_isEquivalent_liouvilleGreen_atTop`);
* if $`q` is continuous on $`I`, then there is a solution $`w_3 \sim y_+`, and $`w_2 / w_3 \to 0`
  ({forward}`TauCeti.exists_liouvilleGreen_dominant_atTop`).
The solution $`w_3` is not unique: $`w_3 + c w_2` has the same property for every constant $`c`.

At the left end the roles of $`y_-` and $`y_+` are exchanged. When $`\xi(x) \to -\infty` as
$`x \to a_1+`, a solution $`w_1 \sim y_+` there is recessive: every solution $`w` satisfies
$`w / y_- \to -W(w_1, w) / 2` ({forward}`TauCeti.tendsto_div_liouvilleGreen_atBot`), the solutions
with $`W(w_1, w) \ne 0` dominate $`w_1` ({forward}`TauCeti.tendsto_div_of_wronskian_ne_zero_atBot`),
$`w_1` is the only solution with $`w_1 \sim y_+`
({forward}`TauCeti.eqOn_of_isEquivalent_liouvilleGreen_atBot`), and there is a solution
$`w_4 \sim y_-` with $`w_1 / w_4 \to 0` ({forward}`TauCeti.exists_liouvilleGreen_dominant_atBot`).

For the Liouville–Green equation $`w'' = (f + g) w`, under the hypotheses of the Liouville–Green
theorem {name}`TauCeti.exists_liouvilleGreen_right`, its solution $`w_2 = y_- (1 + \varepsilon)` has
$`\varepsilon(x) \to 0` as $`x \to a_2-`, so $`w_2 \sim y_-` there
({forward}`TauCeti.exists_liouvilleGreen_isEquivalent_atTop`); likewise the solution
$`w_1 = y_+ (1 + \varepsilon)` of {name}`TauCeti.exists_liouvilleGreen_left` has $`w_1 \sim y_+` as
$`x \to a_1+` ({forward}`TauCeti.exists_liouvilleGreen_isEquivalent_atBot`). This is DLMF 2.7.26,
and holds without $`\xi` being unbounded; the characterization of $`w_1` and $`w_2` by this
property, and the results above, use it.

## Proof

On a neighbourhood of $`a_2` where $`w_2` does not vanish, $`(w / w_2)' = W / w_2^2`. Writing
$`w_2 = y_- \rho` with $`\rho \to 1`, one has $`1 / w_2^2 = f^{1/2} e^{2\xi} / \rho^2`, so
$`G = w / w_2 - (W / 2) e^{2\xi}` has derivative $`(W / 2) (\rho^{-2} - 1) (e^{2\xi})'`, which is
$`o((e^{2\xi})')`. Since $`e^{2\xi} \to \infty`, L'Hôpital's rule for little-o at the right end of
an interval ({name}`TauCeti.isLittleO_map_val_atTop_of_hasDerivAt`) gives $`G = o(e^{2\xi})`, and
$`w / y_+ = (W / 2 + G e^{-2\xi}) \rho \to W / 2`. The uniqueness of $`w_2` follows: a solution
$`w \sim y_-` must have $`W(w_2, w) = 0`, since otherwise
$`|w / y_-| = |w / y_+| e^{2\xi} \to \infty`, and then $`w` is a multiple of $`w_2`
({name}`TauCeti.eqOn_mul_of_wronskian_eq_zero`), necessarily $`w_2` itself. The dominant solution is
the solution with $`w_3(x_0) = 0` and $`w_3'(x_0) = 2 / w_2(x_0)`, whose Wronskian with $`w_2` is
$`2` ({name}`TauCeti.exists_contDiffOn_iteratedDeriv_eq_mul`).

The left end reduces to the right end by the reflection $`x \mapsto -x`, which maps $`I` to $`-I`,
the filter $`x \to a_1+` to $`t \to -a_1-`, and the data $`f`, $`\xi`, $`q` to $`f(-t)`,
$`-\xi(-t)`, $`q(-t)`. It exchanges the two approximants and changes the sign of the Wronskian.

## References

* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §2.
* NIST Digital Library of Mathematical Functions, §2.7(iii), equations (2.7.26)–(2.7.30),
  {url}`https://dlmf.nist.gov/2.7.iii`.
-/

public section

open Set Filter Asymptotics MeasureTheory
open scoped Topology

namespace TauCeti

variable {I : Set ℝ} {f ξ : ℝ → ℝ} {q w₁ w₂ w : ℝ → ℂ}

/-- The approximant $`y_- = f^{-1/4} e^{-\xi}` and the derivative $`2 f^{1/2} e^{2\xi}` of
$`e^{2\xi}` satisfy $`y_-^2 \cdot 2 f^{1/2} e^{2\xi} = 2`. -/
private lemma liouvilleGreen_approximant_sq_mul_deriv_exp {x : ℝ} (hfx : 0 < f x) :
    ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) ^ 2 *
      ((Real.exp (2 * ξ x) * (2 * √(f x)) : ℝ) : ℂ) = 2 := by
  have he : Real.exp (-ξ x) ^ 2 * Real.exp (2 * ξ x) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; simp
  have hr : (f x ^ (-(1 / 4) : ℝ)) ^ 2 * √(f x) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hfx.le, ← Real.rpow_add hfx]
    norm_num
  have h : (f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x)) ^ 2 * (Real.exp (2 * ξ x) * (2 * √(f x))) =
      2 := by
    linear_combination (2 * Real.exp (-ξ x) ^ 2 * Real.exp (2 * ξ x)) * hr + 2 * he
  exact_mod_cast h

/-- The approximants $`y_- = f^{-1/4} e^{-\xi}` and $`y_+ = f^{-1/4} e^{\xi}` satisfy
$`y_- e^{2\xi} = y_+`. -/
private lemma liouvilleGreen_approximant_mul_exp {x : ℝ} :
    ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) * ((Real.exp (2 * ξ x) : ℝ) : ℂ) =
      ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ) := by
  have h : f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) * Real.exp (2 * ξ x) =
      f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  exact_mod_cast h

/-- The approximant $`f^{-1/4} e^{\sigma \xi}` does not vanish where $`f > 0`. -/
private lemma liouvilleGreen_approximant_ne_zero {x σ : ℝ} (hfx : 0 < f x) :
    ((f x ^ (-(1 / 4) : ℝ) * Real.exp σ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (mul_ne_zero (Real.rpow_pos_of_pos hfx _).ne' (Real.exp_pos _).ne')

/-- Where $`f > 0`, the quotients by the approximants $`y_- = f^{-1/4} e^{-\xi}` and
$`y_+ = f^{-1/4} e^{\xi}` are related by $`u / y_- = (u / y_+) e^{2\xi}`. -/
private lemma div_approximant_eq_div_mul_exp {u : ℂ} {x : ℝ} (hfx : 0 < f x) :
    u / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) =
      u / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ) * ((Real.exp (2 * ξ x) : ℝ) : ℂ) := by
  have hyx := liouvilleGreen_approximant_ne_zero (σ := -ξ x) hfx
  have hEx : ((Real.exp (2 * ξ x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [← liouvilleGreen_approximant_mul_exp]
  generalize ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) = A at hyx ⊢
  generalize ((Real.exp (2 * ξ x) : ℝ) : ℂ) = C at hEx ⊢
  field_simp

/-- A function asymptotic to $`y_- = f^{-1/4} e^{-\xi}` has ratio to it tending to $`1`. -/
private lemma tendsto_div_of_isEquivalent_approximant {l : Filter ℝ} {u : ℝ → ℂ}
    (hl : ∀ᶠ x in l, x ∈ I) (hf0 : ∀ x ∈ I, 0 < f x)
    (hu : u ~[l] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)) :
    Tendsto (fun x ↦ u x / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)) l (𝓝 1) :=
  (isEquivalent_iff_tendsto_one (hl.mono fun x hx ↦
    liouvilleGreen_approximant_ne_zero (hf0 x hx))).1 hu

/-- A function asymptotic to $`y_- = f^{-1/4} e^{-\xi}` eventually does not vanish. -/
private lemma eventually_ne_zero_of_isEquivalent_approximant {l : Filter ℝ} {u : ℝ → ℂ}
    (hl : ∀ᶠ x in l, x ∈ I) (hf0 : ∀ x ∈ I, 0 < f x)
    (hu : u ~[l] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)) :
    ∀ᶠ x in l, x ∈ I ∧ u x ≠ 0 :=
  hl.and <| hu.eventually_ne_zero <| hl.mono fun x hx ↦
    liouvilleGreen_approximant_ne_zero (hf0 x hx)

/-- Where $`w_2 \ne 0`, the function $`w / w_2 - (W / 2) e^{2\xi}` has derivative
$`(W / 2) ((w_2 / y_-)^{-2} - 1) (e^{2\xi})'`, where $`W = w_2 w' - w_2' w` and
$`y_- = f^{-1/4} e^{-\xi}`. -/
private lemma hasDerivAt_div_sub_exp {x : ℝ} {W : ℂ} (hfx : 0 < f x)
    (hξx : HasDerivAt ξ (√(f x)) x) (hw₂x : HasDerivAt w₂ (deriv w₂ x) x)
    (hwx : HasDerivAt w (deriv w x) x) (hx2 : w₂ x ≠ 0)
    (hW : w₂ x * deriv w x - deriv w₂ x * w x = W) :
    HasDerivAt (fun t ↦ w t / w₂ t - W / 2 * ((Real.exp (2 * ξ t) : ℝ) : ℂ))
      (W / 2 * ((w₂ x / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))⁻¹ ^ 2 - 1) *
        ((Real.exp (2 * ξ x) * (2 * √(f x)) : ℝ) : ℂ)) x := by
  convert (hwx.div hw₂x hx2).sub ((hξx.const_mul 2).exp.ofReal_comp.const_mul (W / 2)) using 1
  have hid := liouvilleGreen_approximant_sq_mul_deriv_exp (ξ := ξ) hfx
  have hyx := liouvilleGreen_approximant_ne_zero (σ := -ξ x) hfx
  rw [mul_comm (deriv w x), mul_comm (w x), hW]
  generalize ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) = A at hid hyx ⊢
  generalize ((Real.exp (2 * ξ x) * (2 * √(f x)) : ℝ) : ℂ) = B at hid ⊢
  generalize w₂ x = V at hx2 ⊢
  field_simp
  linear_combination W * hid

/-- With $`W = w_2 w' - w_2' w` the Wronskian, $`w / w_2 - (W / 2) e^{2\xi} = o(e^{2\xi})` as
$`x \to a_2-`, by L'Hôpital's rule for little-o. -/
private lemma isLittleO_div_sub_exp {W : ℂ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atTop) atTop) (hw₂ : ContDiffOn ℝ 2 w₂ I)
    (hw₂e : w₂ ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hW : ∀ x ∈ I, w₂ x * deriv w x - deriv w₂ x * w x = W) :
    (fun x ↦ w x / w₂ x - W / 2 * ((Real.exp (2 * ξ x) : ℝ) : ℂ)) =o[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((Real.exp (2 * ξ x) : ℝ) : ℂ) := by
  have hl := eventually_mem_map_val (s := I) atTop
  refine Complex.isLittleO_ofReal_right.2 <| isLittleO_map_val_atTop_of_hasDerivAt hIc
    ((eventually_ne_zero_of_isEquivalent_approximant hl hf0 hw₂e).mono fun x hx ↦
      hasDerivAt_div_sub_exp (hf0 x hx.1) (hξ x hx.1)
        (hw₂.hasDerivAt_and_hasDerivAt_deriv hI hx.1).1
        (hw.hasDerivAt_and_hasDerivAt_deriv hI hx.1).1 hx.2 (hW x hx.1))
    (hl.mono fun x hx ↦ ((hξ x hx).const_mul 2).exp)
    (Eventually.of_forall fun x ↦ by positivity)
    (Real.tendsto_exp_atTop.comp (hξt.const_mul_atTop two_pos)) ?_
  have hc := (((tendsto_div_of_isEquivalent_approximant hl hf0 hw₂e).inv₀ one_ne_zero).pow 2
    |>.sub_const 1).const_mul (W / 2)
  rw [inv_one, one_pow, sub_self, mul_zero] at hc
  refine IsLittleO.of_bound fun c hc0 ↦ ?_
  filter_upwards [hc.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hc0)] with x hx
  rw [dist_zero_right] at hx
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- *Dominant behaviour of the solutions independent of a recessive one.* Let $`I = (a_1, a_2)` be
an open interval, let $`f > 0` on {lean}`I`, let {lean}`ξ` be a primitive of $`f^{1/2}` there with
$`\xi(x) \to \infty` as $`x \to a_2-`, and let {lean}`w₂` be a solution of $`w'' = q w`, $`C^2` on
{lean}`I`, with $`w_2 \sim f^{-1/4} e^{-\xi}` as $`x \to a_2-`. Then every solution {lean}`w`
satisfies $`w / (f^{-1/4} e^{\xi}) \to W / 2` as $`x \to a_2-`, where $`W = w_2 w' - w_2' w` is
their Wronskian, at any point $`x_0 \in I`. -/
theorem tendsto_div_liouvilleGreen_atTop (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atTop) atTop)
    (hw₂ : ContDiffOn ℝ 2 w₂ I) (hw₂q : ∀ x ∈ I, iteratedDeriv 2 w₂ x = q x * w₂ x)
    (hw₂e : w₂ ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    Tendsto (fun x ↦ w x / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ))
      (map ((↑) : I → ℝ) atTop)
      (𝓝 ((w₂ x₀ * deriv w x₀ - deriv w₂ x₀ * w x₀) / 2)) := by
  have hl := eventually_mem_map_val (s := I) atTop
  set W := w₂ x₀ * deriv w x₀ - deriv w₂ x₀ * w x₀
  have hGo := isLittleO_div_sub_exp hI hIc hf0 hξ hξt hw₂ hw₂e hw fun x hx ↦
    wronskian_eq_of_iteratedDeriv_eq_mul hI hIc.isPreconnected hw₂ hw₂q hw hwq hx hx₀
  have hGE := hGo.tendsto_div_nhds_zero
  -- `w / y₊ = (W / 2 + (w / w₂ - (W / 2) e^{2ξ}) e^{-2ξ}) (w₂ / y₋)`
  have hlim := (hGE.const_add (W / 2)).mul (tendsto_div_of_isEquivalent_approximant hl hf0 hw₂e)
  rw [add_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_zero_of_isEquivalent_approximant hl hf0 hw₂e] with x hx
  have hyx := liouvilleGreen_approximant_ne_zero (σ := -ξ x) (hf0 x hx.1)
  have hEx : ((Real.exp (2 * ξ x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine mul_right_cancel₀ hEx ?_
  rw [← div_approximant_eq_div_mul_exp (hf0 x hx.1)]
  generalize ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) = A at hyx ⊢
  generalize ((Real.exp (2 * ξ x) : ℝ) : ℂ) = C at hEx ⊢
  have := hx.2
  field_simp
  ring

/-- Under the hypotheses of {name}`TauCeti.tendsto_div_liouvilleGreen_atTop`, a solution {lean}`w`
whose Wronskian with {lean}`w₂` does not vanish satisfies $`|w / y_-| \to \infty`, since
$`w / y_- = (w / y_+) e^{2\xi}`. -/
private lemma tendsto_norm_div_approximant_atTop (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atTop) atTop)
    (hw₂ : ContDiffOn ℝ 2 w₂ I) (hw₂q : ∀ x ∈ I, iteratedDeriv 2 w₂ x = q x * w₂ x)
    (hw₂e : w₂ ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hW : w₂ x₀ * deriv w x₀ - deriv w₂ x₀ * w x₀ ≠ 0) :
    Tendsto (fun x ↦ ‖w x / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)‖)
      (map ((↑) : I → ℝ) atTop)
      atTop := by
  have h := tendsto_div_liouvilleGreen_atTop hI hIc hf0 hξ hξt hw₂ hw₂q hw₂e hw hwq hx₀
  refine ((h.norm.pos_mul_atTop (norm_pos_iff.2 (div_ne_zero hW two_ne_zero))
    (Real.tendsto_exp_atTop.comp (hξt.const_mul_atTop two_pos)))).congr' ?_
  filter_upwards [eventually_mem_map_val (s := I) atTop] with x hx
  rw [Function.comp_apply, div_approximant_eq_div_mul_exp (hf0 x hx), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- *Recessive solutions.* Under the hypotheses of {name}`TauCeti.tendsto_div_liouvilleGreen_atTop`,
every solution {lean}`w` whose Wronskian with {lean}`w₂` is not zero dominates {lean}`w₂`:
$`w_2 / w \to 0` as $`x \to a_2-`. -/
theorem tendsto_div_of_wronskian_ne_zero_atTop (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atTop) atTop)
    (hw₂ : ContDiffOn ℝ 2 w₂ I) (hw₂q : ∀ x ∈ I, iteratedDeriv 2 w₂ x = q x * w₂ x)
    (hw₂e : w₂ ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hW : w₂ x₀ * deriv w x₀ - deriv w₂ x₀ * w x₀ ≠ 0) :
    Tendsto (fun x ↦ w₂ x / w x) (map ((↑) : I → ℝ) atTop) (𝓝 0) := by
  have hl := eventually_mem_map_val (s := I) atTop
  -- `|w₂ / w| = |w₂ / y₋| / |w / y₋|`, with `|w₂ / y₋| → 1` and `|w / y₋| → ∞`
  refine tendsto_zero_iff_norm_tendsto_zero.2 <|
    ((tendsto_div_of_isEquivalent_approximant hl hf0 hw₂e).norm.div_atTop
      (tendsto_norm_div_approximant_atTop hI hIc hf0 hξ hξt hw₂ hw₂q hw₂e hw hwq hx₀
        hW)).congr' ?_
  filter_upwards [hl] with x hx
  rw [norm_div, norm_div, norm_div, div_div_div_cancel_right₀
    (norm_ne_zero_iff.2 (liouvilleGreen_approximant_ne_zero (hf0 x hx)))]

/-- *Uniqueness of the recessive solution.* Let $`I = (a_1, a_2)` be an open interval, let $`f > 0`
on {lean}`I`, let {lean}`ξ` be a primitive of $`f^{1/2}` there with $`\xi(x) \to \infty` as
$`x \to a_2-`, and let {lean}`q` be continuous on {lean}`I`. Two solutions of $`w'' = q w`, $`C^2`
on {lean}`I`, that are both $`\sim f^{-1/4} e^{-\xi}` as $`x \to a_2-` agree on {lean}`I`. -/
theorem eqOn_of_isEquivalent_liouvilleGreen_atTop (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atTop) atTop) (hq : ContinuousOn q I)
    (hw₂ : ContDiffOn ℝ 2 w₂ I) (hw₂q : ∀ x ∈ I, iteratedDeriv 2 w₂ x = q x * w₂ x)
    (hw₂e : w₂ ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    (hwe : w ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)) :
    EqOn w w₂ I := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact eqOn_empty _ _
  have : Nonempty I := hne.to_subtype
  have hl := eventually_mem_map_val (s := I) atTop
  have h₂ := tendsto_div_of_isEquivalent_approximant hl hf0 hw₂e
  have h₁ := tendsto_div_of_isEquivalent_approximant hl hf0 hwe
  obtain ⟨x₀, hx₀, hw₂x₀⟩ := (eventually_ne_zero_of_isEquivalent_approximant hl hf0 hw₂e).exists
  -- the Wronskian vanishes, since otherwise `|w / y₋| → ∞`
  have hW : w₂ x₀ * deriv w x₀ - deriv w₂ x₀ * w x₀ = 0 := by
    by_contra hW
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_norm_div_approximant_atTop hI hIc hf0 hξ hξt hw₂ hw₂q hw₂e hw hwq hx₀ hW) _
      h₁.norm
  -- so `w = c w₂` on `I`, and `c = 1` since both are `∼ y₋`
  have hc := eqOn_mul_of_wronskian_eq_zero hI hIc hq hw₂ hw₂q hw hwq hx₀ hw₂x₀ hW
  have hc1 : w x₀ / w₂ x₀ = 1 := by
    refine tendsto_nhds_unique ?_ h₁
    refine (h₂.const_mul (w x₀ / w₂ x₀)).congr' ?_ |>.trans (by rw [mul_one])
    filter_upwards [hl] with x hx
    rw [hc hx, mul_div_assoc]
  intro x hx
  rw [hc hx]
  simp [hc1]

/-- *Dominant solutions.* Let $`I = (a_1, a_2)` be an open interval, let $`f > 0` on {lean}`I`, let
{lean}`ξ` be a primitive of $`f^{1/2}` there with $`\xi(x) \to \infty` as $`x \to a_2-`, let
{lean}`q` be continuous on {lean}`I`, and let {lean}`w₂` be a solution of $`w'' = q w`, $`C^2` on
{lean}`I`, with $`w_2 \sim f^{-1/4} e^{-\xi}` as $`x \to a_2-`. Then there is a solution $`w_3`,
$`C^2` on {lean}`I`, with $`w_3 \sim f^{-1/4} e^{\xi}` and $`w_2 / w_3 \to 0` as $`x \to a_2-` (DLMF
2.7.29–2.7.30). -/
theorem exists_liouvilleGreen_dominant_atTop (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atTop) atTop) (hq : ContinuousOn q I)
    (hw₂ : ContDiffOn ℝ 2 w₂ I) (hw₂q : ∀ x ∈ I, iteratedDeriv 2 w₂ x = q x * w₂ x)
    (hw₂e : w₂ ~[map ((↑) : I → ℝ) atTop]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)) :
    ∃ w₃ : ℝ → ℂ, ContDiffOn ℝ 2 w₃ I ∧ (∀ x ∈ I, iteratedDeriv 2 w₃ x = q x * w₃ x) ∧
      (w₃ ~[map ((↑) : I → ℝ) atTop] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ)) ∧
      Tendsto (fun x ↦ w₂ x / w₃ x) (map ((↑) : I → ℝ) atTop) (𝓝 0) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have hbot : map ((↑) : (∅ : Set ℝ) → ℝ) atTop = ⊥ := by
      rw [filter_eq_bot_of_isEmpty (atTop : Filter (∅ : Set ℝ)), map_bot]
    exact ⟨0, contDiffOn_empty, fun x hx ↦ hx.elim,
      by rw [hbot]; unfold IsEquivalent; exact isLittleO_bot _ _,
      by rw [hbot]; exact tendsto_bot⟩
  have : Nonempty I := hne.to_subtype
  have hl := eventually_mem_map_val (s := I) atTop
  obtain ⟨x₀, hx₀, hw₂x₀⟩ := (eventually_ne_zero_of_isEquivalent_approximant hl hf0 hw₂e).exists
  -- the solution with `w₃(x₀) = 0` and `w₃'(x₀) = 2 / w₂(x₀)` has Wronskian `2` with `w₂`
  obtain ⟨w₃, hw₃, hw₃q, hw₃0, hw₃1⟩ := exists_contDiffOn_iteratedDeriv_eq_mul hI hIc hq hx₀ 0
    (2 / w₂ x₀)
  have hW : w₂ x₀ * deriv w₃ x₀ - deriv w₂ x₀ * w₃ x₀ = 2 := by
    rw [hw₃0, hw₃1]
    field_simp
    ring
  have h := tendsto_div_liouvilleGreen_atTop hI hIc hf0 hξ hξt hw₂ hw₂q hw₂e hw₃ hw₃q hx₀
  rw [hW, div_self two_ne_zero] at h
  exact ⟨w₃, hw₃, hw₃q, isEquivalent_of_tendsto_one h,
    tendsto_div_of_wronskian_ne_zero_atTop hI hIc hf0 hξ hξt hw₂ hw₂q hw₂e hw₃ hw₃q hx₀
      (hW ▸ two_ne_zero)⟩

/-- A function $`w = f^{-1/4} e^{\sigma} (1 + \varepsilon)` whose relative error is bounded by
$`|\varepsilon| \le \exp(V / 2) - 1`, where $`V \to 0` along a filter {lean}`l` on {lean}`I`, is
asymptotic to $`f^{-1/4} e^{\sigma}` along {lean}`l`. -/
private lemma isEquivalent_approximant_of_tendsto {l : Filter ℝ} {w ε : ℝ → ℂ} {σ V : ℝ → ℝ}
    (hl : ∀ᶠ x in l, x ∈ I) (hf0 : ∀ x ∈ I, 0 < f x)
    (hwε : ∀ x ∈ I, w x = ↑(f x ^ (-(1 / 4) : ℝ) * Real.exp (σ x)) * (1 + ε x) ∧
      ‖ε x‖ ≤ Real.exp (V x / 2) - 1)
    (hV : Tendsto V l (𝓝 0)) :
    w ~[l] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (σ x) : ℝ) : ℂ) := by
  refine isEquivalent_of_tendsto_one ?_
  have hε : Tendsto ε l (𝓝 0) := squeeze_zero_norm' (hl.mono fun x hx ↦ (hwε x hx).2)
    (by simpa using ((hV.div_const 2).rexp.sub_const 1))
  have h := hε.const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hl] with x hx
  rw [Pi.div_apply, (hwε x hx).1,
    mul_div_cancel_left₀ _ (liouvilleGreen_approximant_ne_zero (hf0 x hx))]

/-- *The Liouville–Green solution is asymptotic to its approximant at the right end.* Under the
hypotheses of the Liouville–Green theorem {name}`TauCeti.exists_liouvilleGreen_right` on an open
interval $`I = (a_1, a_2)` ({lean}`f` positive and $`C^2`, {lean}`g` continuous, {lean}`ξ` a
primitive of $`f^{1/2}` on {lean}`I`, and {lean}`Φ` integrable on $`(x, a_2)` for every $`x \in I`),
the equation $`w'' = (f + g) w` has a solution $`w`, $`C^2` on {lean}`I`, with
$`w \sim f^{-1/4} e^{-\xi}` as $`x \to a_2-` (DLMF 2.7.26). -/
theorem exists_liouvilleGreen_isEquivalent_atTop {g Φ : ℝ → ℂ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hf : ContDiffOn ℝ 2 f I) (hf0 : ∀ x ∈ I, 0 < f x)
    (hg : ContinuousOn g I) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hΦ : ∀ x ∈ I, Φ x = ↑(f x ^ (-(1 / 4) : ℝ) *
      iteratedDeriv 2 (fun t ↦ f t ^ (-(1 / 4) : ℝ)) x) - g x / ↑√(f x))
    (hΦi : ∀ x ∈ I, IntegrableOn Φ (Ioi x ∩ I)) :
    ∃ w : ℝ → ℂ, ContDiffOn ℝ 2 w I ∧ (∀ x ∈ I, iteratedDeriv 2 w x = (f x + g x) * w x) ∧
      w ~[map ((↑) : I → ℝ) atTop] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ) := by
  obtain ⟨w, ε, hw, -, hwε⟩ := exists_liouvilleGreen_right hI hIc hf hf0 hg hξ hΦ hΦi
  -- `‖ε(x)‖ ≤ exp(V(x) / 2) - 1 → 0`, since `V(x) = ∫_{(x, a₂)} |Φ| → 0`
  exact ⟨w, hw, fun x hx ↦ (hwε x hx).1, isEquivalent_approximant_of_tendsto
    (eventually_mem_map_val atTop) hf0 (fun x hx ↦ ⟨(hwε x hx).2.1, (hwε x hx).2.2.1⟩)
    (tendsto_setIntegral_Ioi_inter_map_val_atTop hIc fun x hx ↦ (hΦi x hx).norm)⟩

/-! ### The left end

The results at the left end $`a_1` follow from those at the right end by the reflection
$`x \mapsto -x`. -/

/-- The reflection $`x \mapsto -x` turns an open order-connected $`I = (a_1, a_2)`, a positive
{lean}`f` and a primitive {lean}`ξ` of $`f^{1/2}` with $`\xi(x) \to -\infty` as $`x \to a_1+` into
the open order-connected $`-I`, the positive $`f(-t)` and the primitive $`-\xi(-t)` of
$`f(-t)^{1/2}`, which tends to $`\infty` as $`t \to (-a_1)-`. -/
private lemma liouvilleGreen_data_comp_neg (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atBot) atBot) :
    IsOpen (Neg.neg ⁻¹' I) ∧ (Neg.neg ⁻¹' I).OrdConnected ∧ (∀ t ∈ Neg.neg ⁻¹' I, 0 < f (-t)) ∧
      (∀ t ∈ Neg.neg ⁻¹' I, HasDerivAt (fun t ↦ -ξ (-t)) (√(f (-t))) t) ∧
      Tendsto (fun t ↦ -ξ (-t)) (map ((↑) : (Neg.neg ⁻¹' I : Set ℝ) → ℝ) atTop) atTop := by
  refine ⟨hI.preimage continuous_neg, hIc.preimage_anti fun _ _ h ↦ neg_le_neg h,
    fun t ht ↦ hf0 _ ht, fun t ht ↦ ?_,
    tendsto_neg_atBot_atTop.comp (hξt.comp (tendsto_neg_map_val_atTop I))⟩
  convert ((hξ _ ht).comp t (hasDerivAt_neg t)).neg using 1
  · ext
    simp
  · ring

/-- A function asymptotic to $`f^{-1/4} e^{\xi}` as $`x \to a_1+` has its reflection
$`t \mapsto u(-t)` asymptotic, as $`t \to (-a_1)-`, to the approximant
$`f(-t)^{-1/4} e^{-(-\xi(-t))}` of the reflected data. -/
private lemma isEquivalent_comp_neg {u : ℝ → ℂ} (h : u ~[map ((↑) : I → ℝ) atBot]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ)) :
    (fun t ↦ u (-t)) ~[map ((↑) : (Neg.neg ⁻¹' I : Set ℝ) → ℝ) atTop]
      fun t ↦ ((f (-t) ^ (-(1 / 4) : ℝ) * Real.exp (-(-ξ (-t))) : ℝ) : ℂ) :=
  (h.comp_tendsto (tendsto_neg_map_val_atTop I)).congr_right
    (.of_forall fun t ↦ by simp only [Function.comp_apply, neg_neg])

/-- *Dominant behaviour at the left end.* Let $`I = (a_1, a_2)` be an open interval, let $`f > 0` on
{lean}`I`, let {lean}`ξ` be a primitive of $`f^{1/2}` there with $`\xi(x) \to -\infty` as
$`x \to a_1+`, and let {lean}`w₁` be a solution of $`w'' = q w`, $`C^2` on {lean}`I`, with
$`w_1 \sim f^{-1/4} e^{\xi}` as $`x \to a_1+`. Then every solution {lean}`w` satisfies
$`w / (f^{-1/4} e^{-\xi}) \to -W / 2` as $`x \to a_1+`, where $`W = w_1 w' - w_1' w` is their
Wronskian, at any point $`x_0 \in I`. -/
theorem tendsto_div_liouvilleGreen_atBot (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atBot) atBot)
    (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₁q : ∀ x ∈ I, iteratedDeriv 2 w₁ x = q x * w₁ x)
    (hw₁e : w₁ ~[map ((↑) : I → ℝ) atBot]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    Tendsto (fun x ↦ w x / ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ))
      (map ((↑) : I → ℝ) atBot) (𝓝 (-(w₁ x₀ * deriv w x₀ - deriv w₁ x₀ * w x₀) / 2)) := by
  obtain ⟨hI', hIc', hf0', hξ', hξt'⟩ := liouvilleGreen_data_comp_neg hI hIc hf0 hξ hξt
  obtain ⟨hw₁', hw₁q'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw₁ hw₁q
  obtain ⟨hw', hwq'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw hwq
  have h := (tendsto_div_liouvilleGreen_atTop hI' hIc' hf0' hξ' hξt' hw₁' hw₁q'
    (isEquivalent_comp_neg hw₁e) hw' hwq' (x₀ := -x₀) (by simpa using hx₀)).comp
    (tendsto_neg_map_val_atBot I)
  simp only [Function.comp_def, deriv_comp_neg, neg_neg] at h
  convert h using 3
  ring

/-- *Recessive solutions at the left end.* Under the hypotheses of
{name}`TauCeti.tendsto_div_liouvilleGreen_atBot`, every solution {lean}`w` whose Wronskian with
{lean}`w₁` is not zero dominates {lean}`w₁`: $`w_1 / w \to 0` as $`x \to a_1+`. -/
theorem tendsto_div_of_wronskian_ne_zero_atBot (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atBot) atBot)
    (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₁q : ∀ x ∈ I, iteratedDeriv 2 w₁ x = q x * w₁ x)
    (hw₁e : w₁ ~[map ((↑) : I → ℝ) atBot]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hW : w₁ x₀ * deriv w x₀ - deriv w₁ x₀ * w x₀ ≠ 0) :
    Tendsto (fun x ↦ w₁ x / w x) (map ((↑) : I → ℝ) atBot) (𝓝 0) := by
  obtain ⟨hI', hIc', hf0', hξ', hξt'⟩ := liouvilleGreen_data_comp_neg hI hIc hf0 hξ hξt
  obtain ⟨hw₁', hw₁q'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw₁ hw₁q
  obtain ⟨hw', hwq'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw hwq
  have h := (tendsto_div_of_wronskian_ne_zero_atTop hI' hIc' hf0' hξ' hξt' hw₁' hw₁q'
    (isEquivalent_comp_neg hw₁e) hw' hwq' (x₀ := -x₀) (by simpa using hx₀) ?_).comp
    (tendsto_neg_map_val_atBot I)
  · simpa [Function.comp_def] using h
  · -- the Wronskian of the reflected solutions is `-W`
    simp only [deriv_comp_neg, neg_neg]
    intro h0
    exact hW (by linear_combination -h0)

/-- *Uniqueness of the recessive solution at the left end.* Let $`I = (a_1, a_2)` be an open
interval, let $`f > 0` on {lean}`I`, let {lean}`ξ` be a primitive of $`f^{1/2}` there with
$`\xi(x) \to -\infty` as $`x \to a_1+`, and let {lean}`q` be continuous on {lean}`I`. Two solutions
of $`w'' = q w`, $`C^2` on {lean}`I`, that are both $`\sim f^{-1/4} e^{\xi}` as $`x \to a_1+` agree
on {lean}`I`. -/
theorem eqOn_of_isEquivalent_liouvilleGreen_atBot (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atBot) atBot) (hq : ContinuousOn q I)
    (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₁q : ∀ x ∈ I, iteratedDeriv 2 w₁ x = q x * w₁ x)
    (hw₁e : w₁ ~[map ((↑) : I → ℝ) atBot]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ))
    (hw : ContDiffOn ℝ 2 w I) (hwq : ∀ x ∈ I, iteratedDeriv 2 w x = q x * w x)
    (hwe : w ~[map ((↑) : I → ℝ) atBot]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ)) :
    EqOn w w₁ I := by
  obtain ⟨hI', hIc', hf0', hξ', hξt'⟩ := liouvilleGreen_data_comp_neg hI hIc hf0 hξ hξt
  obtain ⟨hw₁', hw₁q'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw₁ hw₁q
  obtain ⟨hw', hwq'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw hwq
  have h := eqOn_of_isEquivalent_liouvilleGreen_atTop hI' hIc' hf0' hξ' hξt'
    (hq.comp continuous_neg.continuousOn fun _ ht ↦ ht) hw₁' hw₁q' (isEquivalent_comp_neg hw₁e)
    hw' hwq' (isEquivalent_comp_neg hwe)
  intro x hx
  simpa using h (x := -x) (by simpa using hx)

/-- *Dominant solutions at the left end.* Let $`I = (a_1, a_2)` be an open interval, let $`f > 0` on
{lean}`I`, let {lean}`ξ` be a primitive of $`f^{1/2}` there with $`\xi(x) \to -\infty` as
$`x \to a_1+`, let {lean}`q` be continuous on {lean}`I`, and let {lean}`w₁` be a solution of
$`w'' = q w`, $`C^2` on {lean}`I`, with $`w_1 \sim f^{-1/4} e^{\xi}` as $`x \to a_1+`. Then there is
a solution $`w_4`, $`C^2` on {lean}`I`, with $`w_4 \sim f^{-1/4} e^{-\xi}` and $`w_1 / w_4 \to 0` as
$`x \to a_1+` (DLMF 2.7.30). -/
theorem exists_liouvilleGreen_dominant_atBot (hI : IsOpen I) (hIc : I.OrdConnected)
    (hf0 : ∀ x ∈ I, 0 < f x) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hξt : Tendsto ξ (map ((↑) : I → ℝ) atBot) atBot) (hq : ContinuousOn q I)
    (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₁q : ∀ x ∈ I, iteratedDeriv 2 w₁ x = q x * w₁ x)
    (hw₁e : w₁ ~[map ((↑) : I → ℝ) atBot]
      fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ)) :
    ∃ w₄ : ℝ → ℂ, ContDiffOn ℝ 2 w₄ I ∧ (∀ x ∈ I, iteratedDeriv 2 w₄ x = q x * w₄ x) ∧
      (w₄ ~[map ((↑) : I → ℝ) atBot] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (-ξ x) : ℝ) : ℂ)) ∧
      Tendsto (fun x ↦ w₁ x / w₄ x) (map ((↑) : I → ℝ) atBot) (𝓝 0) := by
  obtain ⟨hI', hIc', hf0', hξ', hξt'⟩ := liouvilleGreen_data_comp_neg hI hIc hf0 hξ hξt
  obtain ⟨hw₁', hw₁q'⟩ := contDiffOn_iteratedDeriv_eq_mul_comp_neg hw₁ hw₁q
  obtain ⟨w₃, hw₃, hw₃q, hw₃e, hw₃t⟩ := exists_liouvilleGreen_dominant_atTop hI' hIc' hf0' hξ' hξt'
    (hq.comp continuous_neg.continuousOn fun _ ht ↦ ht) hw₁' hw₁q' (isEquivalent_comp_neg hw₁e)
  -- the reflection `w₄(x) = w₃(-x)` of the dominant solution at `(-a₁)-`
  have hmaps : MapsTo Neg.neg I (Neg.neg ⁻¹' I) := fun x hx ↦ by simpa using hx
  refine ⟨fun x ↦ w₃ (-x), hw₃.comp contDiff_neg.contDiffOn hmaps, fun x hx ↦ ?_, ?_, ?_⟩
  · simpa using (contDiffOn_iteratedDeriv_eq_mul_comp_neg hw₃ hw₃q).2 x (by simpa using hx)
  · exact (hw₃e.comp_tendsto (tendsto_neg_map_val_atBot I)).congr_right
      (.of_forall fun x ↦ by simp only [Function.comp_apply, neg_neg])
  · simpa [Function.comp_def] using hw₃t.comp (tendsto_neg_map_val_atBot I)

/-- *The Liouville–Green solution is asymptotic to its approximant at the left end.* Under the
hypotheses of the Liouville–Green theorem {name}`TauCeti.exists_liouvilleGreen_left` on an open
interval $`I = (a_1, a_2)` ({lean}`f` positive and $`C^2`, {lean}`g` continuous, {lean}`ξ` a
primitive of $`f^{1/2}` on {lean}`I`, and {lean}`Φ` integrable on $`(a_1, x)` for every $`x \in I`),
the equation $`w'' = (f + g) w` has a solution $`w`, $`C^2` on {lean}`I`, with
$`w \sim f^{-1/4} e^{\xi}` as $`x \to a_1+` (DLMF 2.7.26). -/
theorem exists_liouvilleGreen_isEquivalent_atBot {g Φ : ℝ → ℂ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hf : ContDiffOn ℝ 2 f I) (hf0 : ∀ x ∈ I, 0 < f x)
    (hg : ContinuousOn g I) (hξ : ∀ x ∈ I, HasDerivAt ξ (√(f x)) x)
    (hΦ : ∀ x ∈ I, Φ x = ↑(f x ^ (-(1 / 4) : ℝ) *
      iteratedDeriv 2 (fun t ↦ f t ^ (-(1 / 4) : ℝ)) x) - g x / ↑√(f x))
    (hΦi : ∀ x ∈ I, IntegrableOn Φ (Iio x ∩ I)) :
    ∃ w : ℝ → ℂ, ContDiffOn ℝ 2 w I ∧ (∀ x ∈ I, iteratedDeriv 2 w x = (f x + g x) * w x) ∧
      w ~[map ((↑) : I → ℝ) atBot] fun x ↦ ((f x ^ (-(1 / 4) : ℝ) * Real.exp (ξ x) : ℝ) : ℂ) := by
  obtain ⟨w, ε, hw, -, hwε⟩ := exists_liouvilleGreen_left hI hIc hf hf0 hg hξ hΦ hΦi
  exact ⟨w, hw, fun x hx ↦ (hwε x hx).1, isEquivalent_approximant_of_tendsto
    (eventually_mem_map_val atBot) hf0 (fun x hx ↦ ⟨(hwε x hx).2.1, (hwε x hx).2.2.1⟩)
    (tendsto_setIntegral_Iio_inter_map_val_atBot hIc fun x hx ↦ (hΦi x hx).norm)⟩

end TauCeti
