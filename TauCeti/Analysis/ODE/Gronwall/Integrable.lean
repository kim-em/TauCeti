/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Grönwall inequality with an integrable kernel

Let $`\beta` be integrable and almost everywhere nonnegative on $`[a, b]`, and let $`u` satisfy
$`u(s) \le \alpha + \int_a^s \beta u` at almost every $`s \in [a, b]`, with $`\beta u` integrable
there. Then $`u(t) \le \alpha \exp\left(\int_a^t \beta\right)` at every $`t \in [a, b]` where the
inequality itself holds ({forward}`TauCeti.le_mul_exp_integral_of_le_add_integral_mul`); in
particular at every $`t \in [a, b]` if it holds everywhere there. If moreover $`0 \le \alpha` and
$`\int_a^b \beta \le B`, then $`u t \le \alpha \exp B`
({forward}`TauCeti.le_mul_exp_of_le_add_integral_mul`). The backward form, with $`\int_t^b` in place
of $`\int_a^t`, is {forward}`TauCeti.le_mul_exp_integral_of_le_add_integral_mul_rev`, and
{forward}`TauCeti.le_mul_exp_abs_integral_of_le_add_abs_integral_mul` combines the two on either
side of a base point. The kernel need not be bounded, nor $`u` continuous.

Energy estimates for evolution equations produce such a recurrence with a constant kernel
$`K \ge 0`. For an integrable $`\varphi` with $`\varphi(s) \le c + K \int_a^s \varphi` at almost
every $`s \in [a, b]`, the bound takes the closed form $`\varphi t \le c \exp (K (t - a))`
({forward}`TauCeti.le_mul_exp_of_le_add_mul_integral`). This corollary asks $`\varphi` itself to be
integrable. The forward form needs only $`K \varphi` integrable, which is weaker when $`K = 0`.

In an energy estimate $`y(t) + D(t) \le c + \int_a^t \beta y` with a nonnegative continuous
dissipation term $`D`, the dissipation can be kept on the left:
$`y(t) + D(t) \le c \exp\left(\int_a^t \beta\right)` at almost every $`t`
({forward}`TauCeti.ae_add_le_mul_exp`).

The sign of the kernel matters: $`u \equiv 1/2`, $`\beta \equiv -1` and $`\alpha = 1` satisfy the
hypothesis on $`[0, 1]`, yet $`1/2 > e^{-1}`.

This is the estimate behind uniqueness and the bounds for linear Carathéodory systems.

## References

* E. A. Coddington, N. Levinson, _Theory of Ordinary Differential Equations_, Chapter 1.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., Appendix B.2.
-/

public section

open Set MeasureTheory Real

namespace TauCeti

/-- *Grönwall's inequality with an integrable kernel.* Let {lean}`β` be integrable and almost
everywhere nonnegative on $`[a, b]`, and let {lean}`u` be such that $`\beta u` is integrable on
$`[a, b]`. If $`u(s) \le \alpha + \int_a^s \beta u` for almost every $`s \in [a, b]`, then
$`u(t) \le \alpha \exp\left(\int_a^t \beta\right)` at every $`t \in [a, b]` where
$`u(t) \le \alpha + \int_a^t \beta u` holds; in particular at every $`t \in [a, b]` if the
hypothesis holds everywhere there. -/
theorem le_mul_exp_integral_of_le_add_integral_mul {u β : ℝ → ℝ} {a b α t : ℝ}
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (Icc a b))
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), u s ≤ α + ∫ r in a..s, β r * u r)
    (ht : t ∈ Icc a b) (hut : u t ≤ α + ∫ s in a..t, β s * u s) :
    u t ≤ α * exp (∫ s in a..t, β s) := by
  -- Integrating factor: with `v t = ∫ₐᵗ β u` and `B t = ∫ₐᵗ β`, the product `(α + v) e^{-B}` is
  -- absolutely continuous on `[a, t]` with derivative `β e^{-B} (u - α - v) ≤ 0` almost
  -- everywhere, so it is at most its value `α` at `a`.
  set B : ℝ → ℝ := fun x ↦ ∫ s in a..x, β s
  set v : ℝ → ℝ := fun x ↦ ∫ s in a..x, β s * u s
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hβi : IntervalIntegrable β volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hβ.mono_set hsub)
  have hβui : IntervalIntegrable (fun s ↦ β s * u s) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hβu.mono_set hsub)
  have hBAC : AbsolutelyContinuousOnInterval B a t :=
    hβi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hvAC : AbsolutelyContinuousOnInterval v a t :=
    hβui.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hEAC : AbsolutelyContinuousOnInterval (fun x ↦ exp (-B x)) a t :=
    hBAC.neg.comp_of_contDiffAt (φ := exp) fun _ _ ↦ contDiff_exp.contDiffAt
  have hgAC : AbsolutelyContinuousOnInterval (fun x ↦ (α + v x) * exp (-B x)) a t :=
    ((LipschitzWith.const α).lipschitzOnWith.absolutelyContinuousOnInterval.add hvAC).fun_mul
      hEAC
  -- Its derivative `β e^{-B} (u - α - v)` is almost everywhere nonpositive on `[a, t]`.
  have hderiv : (fun x ↦ deriv (fun x ↦ (α + v x) * exp (-B x)) x)
      ≤ᵐ[volume.restrict (Icc a t)] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_of_ae hβi.ae_hasDerivAt_integral,
      ae_restrict_of_ae hβui.ae_hasDerivAt_integral,
      ae_restrict_of_ae_restrict_of_subset hsub (hβ₀.and h), ae_restrict_mem measurableSet_Icc]
      with x hB hv ⟨hx₀, hxu⟩ hx
    have hx' : x ∈ uIcc a t := by rwa [uIcc_of_le ht.1]
    have hd : HasDerivAt (fun y ↦ (α + v y) * exp (-B y))
        ((0 + β x * u x) * exp (-B x) + (α + v x) * (exp (-B x) * -β x)) x :=
      ((hasDerivAt_const x α).add (hv hx' a left_mem_uIcc)).mul
        (hB hx' a left_mem_uIcc).neg.exp
    have hxrec : u x ≤ α + v x := by simpa only [v] using hxu
    rw [hd.deriv]
    nlinarith [mul_nonneg (mul_nonneg hx₀ (exp_pos (-B x)).le) (sub_nonneg.2 hxrec)]
  have hle := intervalIntegral.integral_mono_ae_restrict ht.1 hgAC.intervalIntegrable_deriv
    intervalIntegrable_const hderiv
  rw [hgAC.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_zero] at hle
  simp only [B, v, intervalIntegral.integral_same, neg_zero, exp_zero, add_zero, mul_one,
    sub_nonpos] at hle hut ⊢
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hle
  linarith

/-- *Grönwall's inequality with a bound on the kernel's integral.* Under the hypotheses of
{name}`le_mul_exp_integral_of_le_add_integral_mul`, if moreover $`0 \le \alpha` and
$`\int_a^b \beta \le B`, then $`u t \le \alpha \exp B`: the bound no longer depends on {lean}`t`. -/
theorem le_mul_exp_of_le_add_integral_mul {u β : ℝ → ℝ} {a b α B t : ℝ}
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (Icc a b))
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), u s ≤ α + ∫ r in a..s, β r * u r)
    (hα : 0 ≤ α) (hβB : ∫ s in a..b, β s ≤ B)
    (ht : t ∈ Icc a b) (hut : u t ≤ α + ∫ s in a..t, β s * u s) :
    u t ≤ α * exp B := by
  refine (le_mul_exp_integral_of_le_add_integral_mul hβ hβ₀ hβu h ht hut).trans ?_
  gcongr
  -- `∫ₐᵗ β ≤ ∫ₐᵇ β` because `β ≥ 0` on `[t, b]`.
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ₀)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).2 hβ)).trans hβB

/-- *Grönwall's inequality with an integrable kernel, backward form.* Let {lean}`β` be integrable
and almost everywhere nonnegative on $`[a, b]`, and let {lean}`u` be such that $`\beta u` is
integrable on $`[a, b]`. If $`u(s) \le \alpha + \int_s^b \beta u` for almost every $`s \in [a, b]`,
then $`u(t) \le \alpha \exp\left(\int_t^b \beta\right)` at every $`t \in [a, b]` where
$`u(t) \le \alpha + \int_t^b \beta u` holds; in particular at every $`t \in [a, b]` if the
hypothesis holds everywhere there. -/
theorem le_mul_exp_integral_of_le_add_integral_mul_rev {u β : ℝ → ℝ} {a b α t : ℝ}
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (Icc a b))
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), u s ≤ α + ∫ r in s..b, β r * u r)
    (ht : t ∈ Icc a b) (hut : u t ≤ α + ∫ s in t..b, β s * u s) :
    u t ≤ α * exp (∫ s in t..b, β s) := by
  -- Reflect `[a, b]` to `[-b, -a]` and apply the forward form to `u ∘ neg` and `β ∘ neg`. One
  -- measure-preserving negation between the restricted measures transports both the
  -- integrability and the almost-everywhere hypotheses.
  have hpre : Neg.neg ⁻¹' Icc a b = Icc (-b) (-a) := by simp [neg_preimage, neg_Icc]
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-b) (-a)))
      (volume.restrict (Icc a b)) := by
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      measurableSet_Icc
  have key := le_mul_exp_integral_of_le_add_integral_mul (u := fun s ↦ u (-s))
    (β := fun s ↦ β (-s)) (α := α) ((hmp.integrable_comp_emb measurableEmbedding_neg).2 hβ)
    (hmp.quasiMeasurePreserving.ae hβ₀) ((hmp.integrable_comp_emb measurableEmbedding_neg).2 hβu)
    ((hmp.quasiMeasurePreserving.ae h).mono fun s hs ↦ by
      simpa [intervalIntegral.integral_comp_neg (fun s ↦ β s * u s)] using hs)
    ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    (by simpa [intervalIntegral.integral_comp_neg (fun s ↦ β s * u s)] using hut)
  simpa [intervalIntegral.integral_comp_neg β] using key

/-- *Grönwall's inequality with a constant kernel.* Let {lean}`φ` be integrable on $`[a, b]` and
$`0 \le K`, with $`\varphi(s) \le c + K \int_a^s \varphi` for almost every $`s \in [a, b]`. Then
$`\varphi t \le c \exp (K (t - a))` at every $`t \in [a, b]` where
$`\varphi(t) \le c + K \int_a^t \varphi` holds; in particular at every $`t \in [a, b]` if the
hypothesis holds everywhere there, and at almost every $`t \in [a, b]` in general. -/
theorem le_mul_exp_of_le_add_mul_integral {φ : ℝ → ℝ} {a b c K t : ℝ}
    (hφ : IntegrableOn φ (Icc a b)) (hK : 0 ≤ K)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), φ s ≤ c + K * ∫ r in a..s, φ r)
    (ht : t ∈ Icc a b) (hφt : φ t ≤ c + K * ∫ s in a..t, φ s) :
    φ t ≤ c * exp (K * (t - a)) := by
  -- Apply the integrable-kernel inequality to the constant kernel `K`, which integrates to
  -- `∫ₐᵗ K = (t - a) K`.
  have hgr := le_mul_exp_integral_of_le_add_integral_mul (integrableOn_const measure_Icc_lt_top.ne)
    (.of_forall fun _ ↦ hK) (hφ.const_mul K)
    (by simpa only [intervalIntegral.integral_const_mul] using h) ht
    (by rwa [intervalIntegral.integral_const_mul])
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a)] at hgr

/-- *Grönwall's inequality on either side of the base point.* Let {lean}`β` be integrable and almost
everywhere nonnegative between {lean}`t₀` and {lean}`t`, and let {lean}`u` be nonnegative there with
$`\beta u` integrable. If $`u(s) \le \alpha + \left|\int_{t_0}^{s} \beta(r) u(r) \, dr\right|` for
every $`s` between {lean}`t₀` and {lean}`t`, then {lean}`u t ≤ α * exp |∫ r in t₀..t, β r|`. This
combines {name}`le_mul_exp_integral_of_le_add_integral_mul` and its backward form
{name}`le_mul_exp_integral_of_le_add_integral_mul_rev`. -/
theorem le_mul_exp_abs_integral_of_le_add_abs_integral_mul {u β : ℝ → ℝ} {t₀ t α : ℝ}
    (hβ : IntegrableOn β (uIcc t₀ t)) (hβ₀ : ∀ᵐ s ∂volume.restrict (uIcc t₀ t), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (uIcc t₀ t)) (hu₀ : ∀ s ∈ uIcc t₀ t, 0 ≤ u s)
    (h : ∀ s ∈ uIcc t₀ t, u s ≤ α + |∫ r in t₀..s, β r * u r|) :
    u t ≤ α * exp |∫ r in t₀..t, β r| := by
  rcases le_total t₀ t with hle | hle
  · rw [uIcc_of_le hle] at hβ hβ₀ hβu hu₀ h
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hle hβ₀)]
    have h' : ∀ s ∈ Icc t₀ t, u s ≤ α + ∫ r in t₀..s, β r * u r := fun s hs ↦ by
      have hβu₀ : ∀ᵐ r ∂volume.restrict (Icc t₀ s), 0 ≤ β r * u r := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hβ₀,
          ae_restrict_mem measurableSet_Icc] with r hr hrI
        exact mul_nonneg hr (hu₀ r ⟨hrI.1, hrI.2.trans hs.2⟩)
      rw [← abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hs.1 hβu₀)]
      exact h s hs
    exact le_mul_exp_integral_of_le_add_integral_mul hβ hβ₀ hβu
      (ae_restrict_of_forall_mem measurableSet_Icc h') ⟨hle, le_rfl⟩ (h' t ⟨hle, le_rfl⟩)
  · rw [uIcc_of_ge hle] at hβ hβ₀ hβu hu₀ h
    rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hle hβ₀)]
    have h' : ∀ s ∈ Icc t t₀, u s ≤ α + ∫ r in s..t₀, β r * u r := fun s hs ↦ by
      have hβu₀ : ∀ᵐ r ∂volume.restrict (Icc s t₀), 0 ≤ β r * u r := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hβ₀,
          ae_restrict_mem measurableSet_Icc] with r hr hrI
        exact mul_nonneg hr (hu₀ r ⟨hs.1.trans hrI.1, hrI.2⟩)
      rw [← abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hs.2 hβu₀), ← abs_neg,
        ← intervalIntegral.integral_symm]
      exact h s hs
    exact le_mul_exp_integral_of_le_add_integral_mul_rev hβ hβ₀ hβu
      (ae_restrict_of_forall_mem measurableSet_Icc h') ⟨le_rfl, hle⟩ (h' t ⟨le_rfl, hle⟩)

/-- *Grönwall's inequality with a nonnegative correction.* Let {lean}`β` be integrable and almost
everywhere nonnegative on $`[a, b]` with $`\beta y` integrable on $`(a, b)`, and let {lean}`D` be
continuous and nonnegative on $`[a, b]`. If $`y(t) + D(t) \le c + \int_a^t \beta y` for almost every
$`t \in (a, b)`, then $`y(t) + D(t) \le c \exp\left(\int_a^t \beta\right)` for almost every
$`t \in (a, b)`. The correction {lean}`D`, for instance a dissipation term in an energy estimate,
need not appear under the integral. -/
theorem ae_add_le_mul_exp {a b c : ℝ} {y D β : ℝ → ℝ} (hab : a < b)
    (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s) (hβ : IntegrableOn β (Icc a b))
    (hβy : IntegrableOn (fun s ↦ β s * y s) (Ioo a b)) (hDc : ContinuousOn D (Icc a b))
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t)
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), y t + D t ≤ c + ∫ s in a..t, β s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), y t + D t ≤ c * Real.exp (∫ s in a..t, β s) := by
  have hβyI : IntegrableOn (fun s ↦ β s * y s) (Icc a b) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hβy' : IntegrableOn (fun s ↦ β s * (y s + D s)) (Icc a b) :=
    (hβyI.add (hβ.mul_continuousOn hDc isCompact_Icc)).congr_fun
      (fun s _ ↦ by simp only [Pi.add_apply, mul_add]) measurableSet_Icc
  have h' : ∀ᵐ t ∂volume.restrict (Ioo a b), y t + D t ≤
      c + ∫ s in a..t, β s * (y s + D s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h] with t ht h
    refine h.trans (add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict ht.1.le
      (hβy.intervalIntegrable_of_mem_Icc (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht))
      ((hβy'.mono_set Ioo_subset_Icc_self).intervalIntegrable_of_mem_Icc
        (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht)) ?_))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2.le) hβ₀,
      ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hD₀ s ⟨hsI.1, hsI.2.trans ht.2.le⟩)) hs
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h'] with t ht h
  exact le_mul_exp_integral_of_le_add_integral_mul (u := fun s ↦ y s + D s) hβ hβ₀ hβy'
    (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact h') (Ioo_subset_Icc_self ht) h

end TauCeti
