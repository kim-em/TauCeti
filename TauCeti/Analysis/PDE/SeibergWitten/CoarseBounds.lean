/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import scripts.DocRoles

set_option doc.verso true

/-!
# Coarse bounds near the zeros of a large-parameter Seiberg–Witten solution

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\psi = \alpha u_0 + \beta`, where $`\alpha` is a
section of the twisting line and $`\beta` the component orthogonal to the canonical spinor $`u_0`.
Write $`w_+ = \max(1 - |\alpha|^2, 0)` for the vacuum defect and $`h = (2 r)^{-1/2}` for the length
scale, so that $`1 / r = 2 h^2`. Taubes's coarse estimates include, with a constant $`C` independent
of $`r` and of the solution,

* the $`L^1` defect bound $`r \int |1 - |\psi|^2| \le C`, where
  $`|\psi|^2 = |\alpha|^2 + |\beta|^2`;
* the pointwise bound $`|\beta|^2 \le (C / r) w_+ + C / r^2`;
* the pointwise gradient bound $`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C`;
* the pointwise bound $`|\alpha|^2 + |\beta|^2 \le 1 + C / r`;
* the $`L^2` bound $`\|\bar\partial_a \alpha\|_2 \le C r^{-1/2} (\|\partial_a \alpha\|_2 + 1)`;
* the projected Dirac equation, which gives
  $`|\bar\partial_a \alpha| \le C (|\nabla\beta| + |\alpha| + |\beta|)`.

This file derives from them the coarse bounds on the region $`\{|\alpha|^2 \le 1 / 2\}`. For a
cutoff function $`\chi` with $`\chi = 1` on $`(1 / 2, \infty)`, that region contains the support of
the cutoff current $`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent")}`TauCeti.SeibergWitten.tsupport_cutoffCurrent_subset`):

* $`\operatorname{Vol} \{|\alpha|^2 \le 1 / 2\} \le 4 C / r = 8 C h^2`
  ({forward}`TauCeti.SeibergWitten.measureReal_setOf_norm_sq_le_le`);
* $`\|\beta\|_2^2 \le 2 C (C + \operatorname{Vol} X) / r^2`, so $`\|\beta\|_2 = O(h^2)`
  ({forward}`TauCeti.SeibergWitten.integral_norm_sq_le_div_sq`);
* $`\|\nabla_a \alpha\|_2^2 \le 2 C (C + \operatorname{Vol} X)`
  ({forward}`TauCeti.SeibergWitten.integral_norm_sq_le_of_add_mul_norm_sq_le`);
* $`\|\bar\partial_a \alpha\|_2^2 \le C^2 (\sqrt{2 C (C + \operatorname{Vol} X)} + 1)^2 / r`, so
  $`\|\bar\partial_a \alpha\|_2 = O(h)` ({forward}`TauCeti.SeibergWitten.integral_norm_sq_le_div`);
* on a measurable set $`S` of finite measure, with the gradient bound
  $`|\nabla_a \alpha|^2 \le C r w_+ + C`,
  $`\int_S |\bar\partial_a \alpha| \le \sqrt{\mu(S)} C (\sqrt{2 C (C + \mu(S))} + 1) / \sqrt{r}`, so
  $`\int_S |\bar\partial_a \alpha| = O(h)`
  ({forward}`TauCeti.SeibergWitten.setIntegral_norm_le_div_sqrt`);
* the pointwise bound $`|\bar\partial_a \alpha| \le C (\sqrt{2 C} + \sqrt{2 (1 + C)})`
  ({forward}`TauCeti.SeibergWitten.norm_le_mul_sqrt_add_sqrt`).

The constants depend only on $`C` and the volume of $`X`, which is what makes these bounds uniform
over a compact family of geometric data and forcing terms. The three integral bounds share one
estimate, {forward}`TauCeti.SeibergWitten.integral_le_of_le_mul_max_one_sub`: a nonnegative function
bounded pointwise by $`C r w_+ + C` has integral at most $`2 C (C + \operatorname{Vol} X)`. It holds
because the $`\beta` bound lets the vacuum defect be absorbed into the $`L^1` defect,
$`w_+ \le 2 |1 - |\psi|^2| + 2 C / r^2` once $`2 C \le r`
({forward}`TauCeti.SeibergWitten.max_one_sub_le_two_mul_abs_sub_add`).

The same absorption gives $`L^1` bounds on a measurable set $`S` of finite measure with a separate
$`L^1` defect constant $`L`: a field with $`\|F\| \le A r w_+ + B` has
$`\int_S \|F\| \le 2 A L + (2 A (C / r) + B) \mu(S)`, with no measurability assumed on $`F`
({forward}`TauCeti.SeibergWitten.setLIntegral_enorm_le_of_norm_le`), and in particular the vacuum
defect satisfies $`r \int_S w_+ \le 2 L + 2 (C / r) \mu(S)`
({forward}`TauCeti.SeibergWitten.mul_setIntegral_max_one_sub_le`). These bound the curvature
$`|F_a|` in $`L^1` independently of $`r`. The modulus defect itself obeys the same bound,
$`r \int_S |1 - |\alpha|^2| \le 2 L + 2 (C / r) \mu(S)`, from the pointwise bound
$`|1 - |\alpha|^2| \le 2 |1 - |\psi|^2| + 2 C / r^2`
({forward}`TauCeti.SeibergWitten.mul_setIntegral_abs_one_sub_le`,
{forward}`TauCeti.SeibergWitten.abs_one_sub_le_two_mul_abs_sub_add`), so
$`\int_S |1 - |\alpha|^2| = O(h^2)`. Once $`r \ge 1`, the pointwise $`\beta` bound alone gives
$`|\beta|^2 \le 2 C / r` ({forward}`TauCeti.SeibergWitten.sq_le_two_mul_div`), and together with
$`|\alpha|^2 \le 1 + C / r` it gives $`|\alpha|^2 + |\beta|^2 \le 1 + 3 C' / r` for every
$`C' \ge \max C 0` ({forward}`TauCeti.SeibergWitten.add_le_one_add_three_mul_div`).

The fields are functions on an arbitrary measure space with values in arbitrary normed groups,
and the hypotheses are the displayed estimates, so the results apply in a coordinate chart and
on the whole manifold alike.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open MeasureTheory Filter

namespace TauCeti.SeibergWitten

variable {X A B F₁ F₂ F₃ F₄ : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
  [NormedAddCommGroup F₃] [NormedAddCommGroup F₄] {α : X → A} {β : X → B} {C r : ℝ}

/-- *The vacuum defect is controlled by the spinor defect.* Let $`s = |\alpha|^2` and
$`t = |\beta|^2`, and suppose $`t \le (C / r) w_+ + C / r^2` for the vacuum defect
$`w_+ = \max (1 - s) 0`. If $`0 \le C` and $`2 C \le r`, then $`w_+ \le 2 |1 - s - t| + 2 C / r^2`.
-/
theorem max_one_sub_le_two_mul_abs_sub_add {s t : ℝ} (hC : 0 ≤ C) (hr : 2 * C ≤ r)
    (ht : t ≤ C / r * max (1 - s) 0 + C / r ^ 2) :
    max (1 - s) 0 ≤ 2 * |1 - s - t| + 2 * (C / r ^ 2) := by
  have hCr : C / r ≤ 1 / 2 := by
    rcases (show (0 : ℝ) ≤ r by linarith).eq_or_lt with h | h
    · simp [← h]
    · rw [div_le_iff₀ h]
      linarith
  have h₂ : 0 ≤ C / r ^ 2 := by positivity
  rcases le_total (1 - s) 0 with h | h
  · rw [max_eq_right h]
    positivity
  · rw [max_eq_left h] at ht ⊢
    have := mul_le_mul_of_nonneg_right hCr h
    have := le_abs_self (1 - s - t)
    linarith

/-- *The modulus defect is controlled by the spinor defect.* Let $`s = |\alpha|^2` and
$`t = |\beta|^2 \ge 0`, and suppose $`t \le (C / r) w_+ + C / r^2` for the vacuum defect
$`w_+ = \max (1 - s) 0`. If $`0 \le C` and $`2 C \le r`, then
$`|1 - s| \le 2 |1 - s - t| + 2 C / r^2`. -/
theorem abs_one_sub_le_two_mul_abs_sub_add {s t : ℝ} (hC : 0 ≤ C) (hr : 2 * C ≤ r)
    (ht₀ : 0 ≤ t) (ht : t ≤ C / r * max (1 - s) 0 + C / r ^ 2) :
    |1 - s| ≤ 2 * |1 - s - t| + 2 * (C / r ^ 2) := by
  have hw := max_one_sub_le_two_mul_abs_sub_add hC hr ht
  -- Since `C / r ≤ 1 / 2`, the `β` bound gives `t ≤ |1 - s - t| + 2 C / r²`.
  have hCr : C / r ≤ 1 / 2 := div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
  have := mul_le_mul_of_nonneg_right hCr (le_max_right (1 - s) 0)
  have h : |1 - s| ≤ |1 - s - t| + t := by
    simpa [abs_of_nonneg ht₀] using abs_add_le (1 - s - t) t
  linarith

/-- *The pointwise $`\beta` bound at large parameter.* The coarse bound
$`b^2 \le (C / r) w + C / r^2`, with $`w \le 1` (such as the vacuum defect
$`w_+ = \max(1 - |\alpha|^2, 0)`), $`0 \le C` and $`1 \le r`, gives $`b^2 \le 2 C / r`. -/
theorem sq_le_two_mul_div {b w : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (hw1 : w ≤ 1)
    (hβ : b ^ 2 ≤ C / r * w + C / r ^ 2) : b ^ 2 ≤ 2 * C / r := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : C / r * w ≤ C / r := by
    calc C / r * w ≤ C / r * 1 := by gcongr
      _ = C / r := mul_one _
  have h2 : C / r ^ 2 ≤ C / r := div_le_div_of_nonneg_left hC hr0 (by nlinarith)
  linarith [show C / r + C / r = 2 * C / r by ring]

/-- *The pointwise bound on $`|\psi|^2` at large parameter.* The coarse bounds $`a \le 1 + C / r`
and $`d \le (C / r) \max (1 - a) 0 + C / r^2`, for $`a = |\alpha|^2 \ge 0` and $`d = |\beta|^2`,
give $`a + d \le 1 + 3 C' / r` for $`1 \le r` and every {lean}`C' ≥ max C 0`. -/
theorem add_le_one_add_three_mul_div {a d C' : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (hCC : C ≤ C')
    (hC' : 0 ≤ C') (haC : a ≤ 1 + C / r) (hdC : d ≤ C / r * max (1 - a) 0 + C / r ^ 2) :
    a + d ≤ 1 + 3 * C' / r := by
  have hm1 : max (1 - a) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h1 : C / r ≤ C' / r := by gcongr
  have h2 : C / r * max (1 - a) 0 ≤ C' / r := by
    calc C / r * max (1 - a) 0 ≤ C' / r * max (1 - a) 0 := by gcongr
      _ ≤ C' / r * 1 := by gcongr
      _ = C' / r := mul_one _
  have h3 : C / r ^ 2 ≤ C' / r := by
    calc C / r ^ 2 ≤ C' / r ^ 2 := by gcongr
      _ ≤ C' / r := by
        gcongr
        nlinarith
  have h4 : 3 * C' / r = C' / r + C' / r + C' / r := by ring
  linarith

/-- *The integrated coarse bound.* Let $`(\alpha, \beta)` satisfy the $`L^1` defect bound
$`r \int |1 - |\alpha|^2 - |\beta|^2| \le C` and, almost everywhere,
$`|\beta|^2 \le (C / r) w_+ + C / r^2` with $`w_+ = \max(1 - |\alpha|^2, 0)`, on a finite measure
space, where $`2 C \le r`. Then every function {lean}`g` with $`0 \le g \le C r w_+ + C` almost
everywhere has integral at most $`2 C (C + \operatorname{Vol} X)`.
-/
theorem integral_le_of_le_mul_max_one_sub [IsFiniteMeasure μ] {g : X → ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hCr : 2 * C ≤ r) (hδ : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2)
    (hg₀ : 0 ≤ᵐ[μ] g) (hg : ∀ᵐ x ∂μ, g x ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C) :
    ∫ x, g x ∂μ ≤ 2 * C * (C + μ.real Set.univ) := by
  have hint : Integrable
      (fun x ↦ 2 * C * r * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + (2 * C ^ 2 / r + C)) μ :=
    (hδ.abs.const_mul _).add (integrable_const _)
  have hCC : 2 * C ^ 2 / r ≤ C := by
    rw [div_le_iff₀ hr]
    nlinarith
  calc ∫ x, g x ∂μ
      ≤ ∫ x, (2 * C * r * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + (2 * C ^ 2 / r + C)) ∂μ := by
        refine integral_mono_of_nonneg hg₀ hint ?_
        filter_upwards [hβ, hg] with x hβx hgx
        -- Absorb the vacuum defect into the `L¹` defect: `w₊ ≤ 2 |1 - |ψ|²| + 2 C / r²`.
        have hw := max_one_sub_le_two_mul_abs_sub_add hC hCr hβx
        calc g x ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C := hgx
          _ ≤ C * r * (2 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + 2 * (C / r ^ 2)) + C := by gcongr
          _ = 2 * C * r * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + (2 * C ^ 2 / r + C) := by
            field_simp
            ring
    _ = 2 * C * (r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ) +
          (2 * C ^ 2 / r + C) * μ.real Set.univ := by
        rw [integral_add (hδ.abs.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        ring
    _ ≤ 2 * C * C + 2 * C * μ.real Set.univ := by
        gcongr
        linarith
    _ = 2 * C * (C + μ.real Set.univ) := by ring

section SetIntegral

variable {S : Set X} {s t : X → ℝ} {L : ℝ}

/-- *$`L^1` bound on the curvature.* Let $`s = |\alpha|^2` and $`t = |\beta|^2` on a measurable set
{lean}`S` of finite measure, with $`t \le (C / r) w_+ + C / r^2` on {lean}`S` for
$`w_+ = \max (1 - s) 0`, $`0 \le C` and $`2 C \le r`, and suppose the spinor defect $`1 - s - t` is
integrable on {lean}`S` with $`r \int_S |1 - s - t| \le L`. Then a field {lean}`F` with the
pointwise bound $`\|F\| \le A r w_+ + B` on {lean}`S`, $`0 \le A`, satisfies
$`\int_S \|F\| \le 2 A L + (2 A (C / r) + B) \mu(S)`. No measurability of {lean}`F` is needed: the
bound is on the lower Lebesgue integral of $`\|F\|`. -/
theorem setLIntegral_enorm_le_of_norm_le {V : Type*} [NormedAddCommGroup V] {F : X → V}
    {A B : ℝ} (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hC : 0 ≤ C) (hr : 2 * C ≤ r)
    (hd : IntegrableOn (fun x ↦ 1 - s x - t x) S μ)
    (ht : ∀ x ∈ S, t x ≤ C / r * max (1 - s x) 0 + C / r ^ 2)
    (hL : r * ∫ x in S, |1 - s x - t x| ∂μ ≤ L) (hA : 0 ≤ A)
    (hF : ∀ x ∈ S, ‖F x‖ ≤ A * r * max (1 - s x) 0 + B) :
    ∫⁻ x in S, ‖F x‖ₑ ∂μ ≤ ENNReal.ofReal (2 * A * L + (2 * A * (C / r) + B) * μ.real S) := by
  have hr₀ : 0 ≤ r := by linarith
  have hrC : r * (C / r ^ 2) = C / r := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · field_simp
  -- The pointwise majorant `g = 2 A r |1 - s - t| + (2 A (C / r) + B)` of `‖F‖` on `S`.
  set g : X → ℝ := fun x ↦ 2 * A * r * |1 - s x - t x| + (2 * A * (C / r) + B)
  have hg : IntegrableOn g S μ :=
    (hd.abs.const_mul (2 * A * r)).add (integrableOn_const hμS)
  have hFg (x : X) (hx : x ∈ S) : ‖F x‖ ≤ g x := by
    have hw := max_one_sub_le_two_mul_abs_sub_add hC hr (ht x hx)
    calc ‖F x‖ ≤ A * r * max (1 - s x) 0 + B := hF x hx
      _ ≤ A * r * (2 * |1 - s x - t x| + 2 * (C / r ^ 2)) + B := by gcongr
      _ = g x := by
          simp only [g]
          rw [← hrC]
          ring
  have hg₀ : 0 ≤ᵐ[μ.restrict S] g :=
    (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx ↦ (norm_nonneg _).trans (hFg x hx))
  calc ∫⁻ x in S, ‖F x‖ₑ ∂μ ≤ ∫⁻ x in S, ENNReal.ofReal (g x) ∂μ :=
        setLIntegral_mono_ae' hS (Eventually.of_forall fun x hx ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hFg x hx))
    _ = ENNReal.ofReal (∫ x in S, g x ∂μ) := (ofReal_integral_eq_lintegral_ofReal hg hg₀).symm
    _ ≤ ENNReal.ofReal (2 * A * L + (2 * A * (C / r) + B) * μ.real S) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (hd.abs.const_mul (2 * A * r)) (integrableOn_const hμS),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        have h2A : 0 ≤ 2 * A := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hL h2A]

/-- *$`L^1` bound on the vacuum defect.* Let $`s = |\alpha|^2` and $`t = |\beta|^2` on a measurable
set {lean}`S` of finite measure, with $`t \le (C / r) w_+ + C / r^2` on {lean}`S` for
$`w_+ = \max (1 - s) 0`, $`0 \le C` and $`2 C \le r`. If the spinor defect $`1 - s - t` is
integrable on {lean}`S` with $`r \int_S |1 - s - t| \le L`, then
$`r \int_S w_+ \le 2 L + 2 (C / r) \mu(S)`. -/
theorem mul_setIntegral_max_one_sub_le (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hC : 0 ≤ C)
    (hr : 2 * C ≤ r) (hd : IntegrableOn (fun x ↦ 1 - s x - t x) S μ)
    (ht : ∀ x ∈ S, t x ≤ C / r * max (1 - s x) 0 + C / r ^ 2)
    (hL : r * ∫ x in S, |1 - s x - t x| ∂μ ≤ L) :
    r * ∫ x in S, max (1 - s x) 0 ∂μ ≤ 2 * L + 2 * (C / r) * μ.real S := by
  have hr₀ : 0 ≤ r := by linarith
  have hL₀ : 0 ≤ L := (mul_nonneg hr₀ (integral_nonneg fun _ ↦ abs_nonneg _)).trans hL
  rcases hr₀.eq_or_lt with rfl | hr₀
  · simpa using hL₀
  -- Apply the `L¹` bound on fields to `F = w₊`, with `A = r⁻¹` and `B = 0`.
  set N : ℝ := 2 * r⁻¹ * L + (2 * r⁻¹ * (C / r) + 0) * μ.real S
  have hint := setLIntegral_enorm_le_of_norm_le (F := fun x ↦ max (1 - s x) 0) (B := 0) hS hμS hC
    hr hd ht hL (inv_nonneg.2 hr₀.le) fun x _ ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _), inv_mul_cancel₀ hr₀.ne', one_mul, add_zero]
  -- The Bochner integral of `w₊` is bounded by its lower Lebesgue integral.
  have hN : ∫ x in S, max (1 - s x) 0 ∂μ ≤ N :=
    calc ∫ x in S, max (1 - s x) 0 ∂μ
        ≤ ‖∫ x in S, max (1 - s x) 0 ∂μ‖ := Real.le_norm_self _
      _ ≤ (∫⁻ x in S, ENNReal.ofReal ‖max (1 - s x) 0‖ ∂μ).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ (ENNReal.ofReal N).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (by simpa only [ofReal_norm] using hint)
      _ = N := ENNReal.toReal_ofReal (by positivity)
  calc r * ∫ x in S, max (1 - s x) 0 ∂μ ≤ r * N := mul_le_mul_of_nonneg_left hN hr₀.le
    _ = 2 * L + 2 * (C / r) * μ.real S := by
        simp only [N]
        field_simp
        ring

/-- *$`L^1` bound on the modulus defect.* Let $`s = |\alpha|^2` and $`t = |\beta|^2 \ge 0` on a
measurable set {lean}`S` of finite measure, with $`t \le (C / r) w_+ + C / r^2` on {lean}`S` for
$`w_+ = \max (1 - s) 0`, $`0 \le C` and $`2 C \le r`. If the spinor defect $`1 - s - t` is
integrable on {lean}`S` with $`r \int_S |1 - s - t| \le L`, then
$`r \int_S |1 - s| \le 2 L + 2 (C / r) \mu(S)`. -/
theorem mul_setIntegral_abs_one_sub_le (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hC : 0 ≤ C)
    (hr : 2 * C ≤ r) (hd : IntegrableOn (fun x ↦ 1 - s x - t x) S μ) (ht₀ : ∀ x ∈ S, 0 ≤ t x)
    (ht : ∀ x ∈ S, t x ≤ C / r * max (1 - s x) 0 + C / r ^ 2)
    (hL : r * ∫ x in S, |1 - s x - t x| ∂μ ≤ L) :
    r * ∫ x in S, |1 - s x| ∂μ ≤ 2 * L + 2 * (C / r) * μ.real S := by
  have hr₀ : 0 ≤ r := by linarith
  have hrC : r * (C / r ^ 2) = C / r := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · field_simp
  -- Integrate the pointwise bound `|1 - s| ≤ 2 |1 - s - t| + 2 C / r²` over `S`.
  have hg : IntegrableOn (fun x ↦ 2 * |1 - s x - t x| + 2 * (C / r ^ 2)) S μ :=
    (hd.abs.const_mul 2).add (integrableOn_const hμS)
  have hle : ∫ x in S, |1 - s x| ∂μ ≤ ∫ x in S, (2 * |1 - s x - t x| + 2 * (C / r ^ 2)) ∂μ :=
    integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hg <|
      (ae_restrict_iff' hS).2 (.of_forall fun x hx ↦
        abs_one_sub_le_two_mul_abs_sub_add hC hr (ht₀ x hx) (ht x hx))
  rw [integral_add (hd.abs.const_mul 2) (integrableOn_const hμS), integral_const_mul,
    setIntegral_const, smul_eq_mul] at hle
  calc r * ∫ x in S, |1 - s x| ∂μ
      ≤ r * (2 * ∫ x in S, |1 - s x - t x| ∂μ + μ.real S * (2 * (C / r ^ 2))) :=
        mul_le_mul_of_nonneg_left hle hr₀
    _ = 2 * (r * ∫ x in S, |1 - s x - t x| ∂μ) + 2 * (r * (C / r ^ 2)) * μ.real S := by ring
    _ ≤ 2 * L + 2 * (C / r) * μ.real S := by
        rw [hrC]
        linarith

end SetIntegral

/-- *The volume of the low-modulus region.* If $`r \int |1 - |\alpha|^2 - |\beta|^2| \le C` and,
almost everywhere, $`|\beta|^2 \le (C / r) w_+ + C / r^2` with $`w_+ = \max(1 - |\alpha|^2, 0)`,
where $`r \ge 1` and $`8 C \le r`, then the region $`\{|\alpha|^2 \le 1 / 2\}` has measure at most
$`4 C / r`, that is $`8 C h^2` for $`h = (2 r)^{-1/2}`. The measure need not be finite. -/
theorem measureReal_setOf_norm_sq_le_le (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r)
    (hδ : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) :
    μ.real {x | ‖α x‖ ^ 2 ≤ 1 / 2} ≤ 4 * C / r := by
  have hr₀ : 0 < r := by linarith
  have hCr₁ : C / r ≤ 1 / 8 := by
    rw [div_le_iff₀ hr₀]
    linarith
  have hCr₂ : C / r ^ 2 ≤ C / r := div_le_div_of_nonneg_left hC hr₀ (by nlinarith)
  -- Where `|α|² ≤ 1 / 2`, the `β` bound gives `|β|² ≤ 1 / 4`, so `|1 - |α|² - |β|²| ≥ 1 / 4`.
  have hsub : {x | ‖α x‖ ^ 2 ≤ 1 / 2} ≤ᵐ[μ]
      {x | 1 / 4 ≤ ‖1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2‖} := by
    filter_upwards [hβ] with x hx hs
    have hw : max (1 - ‖α x‖ ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖α x‖]) zero_le_one
    have : C / r * max (1 - ‖α x‖ ^ 2) 0 ≤ C / r := by
      simpa using mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C / r)
    simp only [Real.norm_eq_abs] at hs ⊢
    exact le_abs.2 (Or.inl (by linarith))
  have hfin := (hδ.measure_norm_ge_lt_top (by norm_num : (0 : ℝ) < 1 / 4)).ne
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x ↦ norm_nonneg _) hδ.norm
    (1 / 4)
  simp only [Real.norm_eq_abs] at hmarkov hfin hsub
  have hint : ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C / r := by
    rw [le_div_iff₀ hr₀]
    linarith
  calc μ.real {x | ‖α x‖ ^ 2 ≤ 1 / 2}
      ≤ μ.real {x | 1 / 4 ≤ |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|} :=
        ENNReal.toReal_mono hfin (measure_mono_ae hsub)
    _ ≤ 4 * C / r := by
        rw [mul_div_assoc]
        linarith

/-- *The $`L^2` bound on {lean}`β`.* Under the $`L^1` defect bound
$`r \int |1 - |\alpha|^2 - |\beta|^2| \le C` and the pointwise bound
$`|\beta|^2 \le (C / r) w_+ + C / r^2`, with $`w_+ = \max(1 - |\alpha|^2, 0)` and $`2 C \le r`, on a
finite measure space, $`\int |\beta|^2 \le 2 C (C + \operatorname{Vol} X) / r^2`. Thus
$`\|\beta\|_2 = O(h^2)` for $`h = (2 r)^{-1/2}`. -/
theorem integral_norm_sq_le_div_sq [IsFiniteMeasure μ] (hr : 0 < r) (hC : 0 ≤ C)
    (hCr : 2 * C ≤ r) (hδ : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) :
    ∫ x, ‖β x‖ ^ 2 ∂μ ≤ 2 * C * (C + μ.real Set.univ) / r ^ 2 := by
  have h := integral_le_of_le_mul_max_one_sub (g := fun x ↦ r ^ 2 * ‖β x‖ ^ 2) hr hC hCr hδ hL1
    hβ (.of_forall fun x ↦ by positivity) <| by
      filter_upwards [hβ] with x hx
      calc r ^ 2 * ‖β x‖ ^ 2 ≤ r ^ 2 * (C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) := by gcongr
        _ = C * r * max (1 - ‖α x‖ ^ 2) 0 + C := by field_simp
  rw [integral_const_mul] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- *The $`L^2` bound on the covariant derivative of {lean}`α`.* Under the $`L^1` defect bound
$`r \int |1 - |\alpha|^2 - |\beta|^2| \le C`, the pointwise bound
$`|\beta|^2 \le (C / r) w_+ + C / r^2` and the pointwise gradient bound
$`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C`, with $`w_+ = \max(1 - |\alpha|^2, 0)`
and $`2 C \le r`, on a finite measure space,
$`\int |\nabla_a \alpha|^2 \le 2 C (C + \operatorname{Vol} X)`. Here $`\nabla_a \alpha` and
$`\nabla\beta` are any functions {lean}`Dα` and {lean}`Dβ` satisfying the gradient bound. -/
theorem integral_norm_sq_le_of_add_mul_norm_sq_le [IsFiniteMeasure μ] {Dα : X → F₁}
    {Dβ : X → F₂} (hr : 0 < r) (hC : 0 ≤ C) (hCr : 2 * C ≤ r)
    (hδ : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C) :
    ∫ x, ‖Dα x‖ ^ 2 ∂μ ≤ 2 * C * (C + μ.real Set.univ) :=
  integral_le_of_le_mul_max_one_sub hr hC hCr hδ hL1 hβ (.of_forall fun x ↦ by positivity) <| by
    filter_upwards [hgrad] with x hx
    have : 0 ≤ r * ‖Dβ x‖ ^ 2 := by positivity
    linarith

/-- *The $`L^2` bound on $`\bar\partial_a \alpha`.* Assume the hypotheses of
{name}`TauCeti.SeibergWitten.integral_norm_sq_le_of_add_mul_norm_sq_le`, that $`\partial_a \alpha`
is pointwise dominated by $`\nabla_a \alpha`, and Taubes's estimate
$`\|\bar\partial_a \alpha\|_2 \le C r^{-1/2} (\|\partial_a \alpha\|_2 + 1)`, written with $`L^2`
norms $`\sqrt{\int |f|^2}`. Then
$`\int |\bar\partial_a \alpha|^2 \le C^2 (\sqrt{2 C (C + \operatorname{Vol} X)} + 1)^2 / r`, so
$`\|\bar\partial_a \alpha\|_2 = O(h)` for $`h = (2 r)^{-1/2}`. Here $`\nabla_a \alpha`,
$`\nabla\beta`, $`\partial_a \alpha` and $`\bar\partial_a \alpha` are any functions {lean}`Dα`,
{lean}`Dβ`, {lean}`Dα'` and {lean}`Dbar` satisfying these hypotheses.
-/
theorem integral_norm_sq_le_div [IsFiniteMeasure μ] {Dα : X → F₁} {Dβ : X → F₂}
    {Dα' : X → F₃} {Dbar : X → F₄} (hr : 0 < r) (hC : 0 ≤ C) (hCr : 2 * C ≤ r)
    (hδ : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C)
    (hDα' : ∀ᵐ x ∂μ, ‖Dα' x‖ ≤ ‖Dα x‖)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα' x‖ ^ 2 ∂μ) + 1)) :
    ∫ x, ‖Dbar x‖ ^ 2 ∂μ ≤ C ^ 2 * (√(2 * C * (C + μ.real Set.univ)) + 1) ^ 2 / r := by
  have hα' : ∫ x, ‖Dα' x‖ ^ 2 ∂μ ≤ 2 * C * (C + μ.real Set.univ) :=
    integral_norm_sq_le_of_add_mul_norm_sq_le (Dβ := Dβ) hr hC hCr hδ hL1 hβ <| by
      filter_upwards [hgrad, hDα'] with x hx hx'
      have := pow_le_pow_left₀ (norm_nonneg _) hx' 2
      linarith
  have hbound : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(2 * C * (C + μ.real Set.univ)) + 1) :=
    hDbar.trans (by gcongr)
  calc ∫ x, ‖Dbar x‖ ^ 2 ∂μ = √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun x ↦ by positivity)).symm
    _ ≤ (C / √r * (√(2 * C * (C + μ.real Set.univ)) + 1)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
    _ = C ^ 2 * (√(2 * C * (C + μ.real Set.univ)) + 1) ^ 2 / r := by
        rw [mul_pow, div_pow, Real.sq_sqrt hr.le]
        ring

/-- *The $`L^1` bound on $`\bar\partial_a \alpha` over a set.* Let {lean}`S` be a measurable set of
finite measure on which the $`L^1` defect bound $`r \int_S |1 - |\alpha|^2 - |\beta|^2| \le C`, the
pointwise bound $`|\beta|^2 \le (C / r) w_+ + C / r^2` and the gradient bound
$`|\nabla_a \alpha|^2 \le C r w_+ + C` hold, with $`w_+ = \max(1 - |\alpha|^2, 0)` and $`2 C \le r`.
If $`|\bar\partial_a \alpha|^2` is integrable on {lean}`S` and
$`\|\bar\partial_a \alpha\|_2 \le C r^{-1/2} (\|\nabla_a \alpha\|_2 + 1)`, with $`L^2` norms over
{lean}`S`, then Cauchy–Schwarz on {lean}`S` gives
$`\int_S |\bar\partial_a \alpha| \le \sqrt{\mu(S)} C (\sqrt{2 C (C + \mu(S))} + 1) / \sqrt{r}`, so
$`\int_S |\bar\partial_a \alpha| = O(h)` for $`h = (2 r)^{-1/2}`. Here $`\nabla_a \alpha` and
$`\bar\partial_a \alpha` are any functions {lean}`Dα` and {lean}`Dbar` satisfying these hypotheses.
-/
theorem setIntegral_norm_le_div_sqrt {S : Set X} {Dα : X → F₁} {Dbar : X → F₂}
    (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hCr : 2 * C ≤ r)
    (hδ : IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) S μ)
    (hL1 : r * ∫ x in S, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ x ∈ S, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ x ∈ S, ‖Dα x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C)
    (hint : IntegrableOn (fun x ↦ ‖Dbar x‖ ^ 2) S μ)
    (hDbar : √(∫ x in S, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x in S, ‖Dα x‖ ^ 2 ∂μ) + 1)) :
    ∫ x in S, ‖Dbar x‖ ∂μ ≤ √(μ.real S) * (C * (√(2 * C * (C + μ.real S)) + 1)) / √r := by
  have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq _ S hμS hint
  rcases le_or_gt r 0 with hr | hr
  · -- For `r ≤ 0`, `√r = 0`, so the `L²` bound forces `∫_S |∂bar_a α|² = 0` and both sides vanish.
    have h0 : √(∫ x in S, ‖Dbar x‖ ^ 2 ∂μ) ≤ 0 := by simpa [Real.sqrt_eq_zero'.2 hr] using hDbar
    replace h0 : ∫ x in S, ‖Dbar x‖ ^ 2 ∂μ ≤ 0 := by simpa using (Real.sqrt_le_left le_rfl).1 h0
    have := mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg h0 (a := μ.real S)
    rw [Real.sqrt_eq_zero'.2 hr, div_zero]
    nlinarith
  have hC : 0 ≤ C := (mul_nonneg hr.le (integral_nonneg fun _ ↦ abs_nonneg _)).trans hL1
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hμS
  -- The `L²` bound on `∇_a α` over `S`.
  have hα : ∫ x in S, ‖Dα x‖ ^ 2 ∂μ ≤ 2 * C * (C + μ.real S) := by
    simpa [measureReal_restrict_apply_univ] using
      integral_le_of_le_mul_max_one_sub (μ := μ.restrict S) hr hC hCr hδ hL1
        ((ae_restrict_iff' hS).2 (.of_forall hβ)) (.of_forall fun _ ↦ by positivity)
        ((ae_restrict_iff' hS).2 (.of_forall hgrad))
  have hbound : √(∫ x in S, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(2 * C * (C + μ.real S)) + 1) :=
    hDbar.trans (by gcongr)
  calc ∫ x in S, ‖Dbar x‖ ∂μ ≤ √(μ.real S * ∫ x in S, ‖Dbar x‖ ^ 2 ∂μ) :=
        Real.le_sqrt_of_sq_le hcs
    _ = √(μ.real S) * √(∫ x in S, ‖Dbar x‖ ^ 2 ∂μ) := Real.sqrt_mul measureReal_nonneg _
    _ ≤ √(μ.real S) * (C / √r * (√(2 * C * (C + μ.real S)) + 1)) := by gcongr
    _ = √(μ.real S) * (C * (√(2 * C * (C + μ.real S)) + 1)) / √r := by ring

/-- *The pointwise bound on $`\bar\partial_a \alpha`.* Let $`r \ge 1` and $`C \ge 0`. At a point
where the spinor components satisfy $`|\alpha|^2 + |\beta|^2 \le 1 + C / r`, the gradient bound
$`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C` with $`w_+ = \max(1 - |\alpha|^2, 0)`,
and the projected Dirac bound $`|\bar\partial_a \alpha| \le C (|\nabla\beta| + |\alpha| + |\beta|)`,
the bound $`|\bar\partial_a \alpha| \le C (\sqrt{2 C} + \sqrt{2 (1 + C)})` holds. Here {lean}`a`,
{lean}`b`, {lean}`Da`, {lean}`Db` and {lean}`d` stand for the values of $`\alpha`, $`\beta`,
$`\nabla_a \alpha`, $`\nabla\beta` and $`\bar\partial_a \alpha` at that point. -/
theorem norm_le_mul_sqrt_add_sqrt {a : A} {b : B} {Da : F₁} {Db : F₂} {d : F₃} (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1 + C / r)
    (hgrad : ‖Da‖ ^ 2 + r * ‖Db‖ ^ 2 ≤ C * r * max (1 - ‖a‖ ^ 2) 0 + C)
    (hd : ‖d‖ ≤ C * (‖Db‖ + ‖a‖ + ‖b‖)) :
    ‖d‖ ≤ C * (√(2 * C) + √(2 * (1 + C))) := by
  -- The gradient bound with `w₊ ≤ 1` and `r ≥ 1` gives `|∇β|² ≤ 2 C`.
  have hDb : ‖Db‖ ≤ √(2 * C) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hw : max (1 - ‖a‖ ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖a‖]) zero_le_one
    have : C * r * max (1 - ‖a‖ ^ 2) 0 ≤ C * r := by
      simpa using mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C * r)
    nlinarith [sq_nonneg ‖Da‖, sq_nonneg ‖Db‖]
  -- `(|α| + |β|)² ≤ 2 (|α|² + |β|²) ≤ 2 (1 + C)`.
  have hab' : ‖a‖ + ‖b‖ ≤ √(2 * (1 + C)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : C / r ≤ C := div_le_self hC hr
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  calc ‖d‖ ≤ C * (‖Db‖ + ‖a‖ + ‖b‖) := hd
    _ ≤ C * (√(2 * C) + √(2 * (1 + C))) := by
        rw [add_assoc]
        gcongr

end TauCeti.SeibergWitten
