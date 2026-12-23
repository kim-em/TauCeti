/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.NonlinearCaratheodory.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The nonlinear Carathéodory theorem on a ball

Let $`E` be a Banach space, $`x_0 : E`, $`r \ge 0`, and let $`B` be the closed ball of radius $`r`
about $`x_0`. Let $`F : \mathbb{R} \to E \to E` be such that, on the time interval $`[t_0, T]`,
every section $`t \mapsto F t x` with $`x \in B` is strongly measurable, $`F(t)` is Lipschitz on
$`B` with constant $`L(t)` for almost every $`t`, and $`\|F t x_0\| \le m t` almost everywhere, with
$`L` and $`m` integrable. If

$`\left(\int_{t_0}^{T} m(t)\,dt\right) \exp\left(\int_{t_0}^{T} L(t)\,dt\right) \le r`,

then the integral equation $`x(t) = x_0 + \int_{t_0}^{t} F(s, x(s))\,ds` has a solution on
$`[t_0, T]` with values in $`B`
({forward}`TauCeti.exists_continuousOn_mapsTo_closedBall_forall_mem_Icc_eq_picard`), and two
solutions with values in $`B` agree there, as on any interval $`[a, b]` containing $`t_0` on which
the sections are integrable and $`F(t)` is Lipschitz on $`B`
({forward}`TauCeti.eqOn_of_mapsTo_closedBall_of_forall_mem_Icc_eq_picard`). If the inequality is
strict, every continuous solution on $`[t_0, T]` takes values in $`B`
({forward}`TauCeti.mapsTo_closedBall_of_forall_mem_Icc_eq_picard`), so any two solutions agree.

The proof truncates $`F` by the radial retraction $`\pi` onto $`B`
({name}`TauCeti.centeredRadialRetraction`). The field $`G(t, y) = F(t, \pi(y))` satisfies the
hypotheses of the global theorem
({name}`TauCeti.exists_continuousOn_forall_mem_Icc_eq_picard_of_lipschitzWith`) with the Lipschitz
constant $`2 L(t)`, and $`\|G t y - G t x_0\| \le L t \|y - x_0\|` because $`\pi` moves no point
farther from $`x_0`. The a priori bound at the initial value
({name}`TauCeti.norm_sub_le_mul_exp_of_forall_mem_Icc_eq_picard_of_dist_le`) therefore keeps every
solution of the truncated equation in $`B`, where $`G = F`. For the strict inequality, a solution
leaving $`B` reaches the sphere $`\|x - x_0\| = r` at a first time $`t^*`, and the same bound on
$`[t_0, t^*]`, where the solution solves the truncated equation, puts it strictly inside $`B`.

## Main results

* {forward}`TauCeti.exists_continuousOn_mapsTo_closedBall_forall_mem_Icc_eq_picard`: existence of a
  solution with values in the ball.
* {forward}`TauCeti.eqOn_of_mapsTo_closedBall_of_forall_mem_Icc_eq_picard`: uniqueness among
  solutions with values in the ball.
* {forward}`TauCeti.mapsTo_closedBall_of_forall_mem_Icc_eq_picard`: under the strict inequality,
  every solution stays in the ball.

## References

* E. A. Coddington, N. Levinson, _Theory of Ordinary Differential Equations_, Chapter 2, §1.
-/

public section

open MeasureTheory Set Metric Real

open scoped NNReal Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E} {L : ℝ → ℝ≥0}
  {a b t₀ T r : ℝ} {x₀ : E} {m : ℝ → ℝ}

omit [NormedSpace ℝ E] in
/-- The bound of the a priori estimate grows with the time interval: for $`t \in [t_0, T]`,
{lean}`|∫ s in t₀..t, m s| * exp |∫ s in t₀..t, (L s : ℝ)| ≤ (∫ s in t₀..T, m s) * exp (∫ s in t₀..T, (L s : ℝ))`
when {lean}`‖F t x₀‖ ≤ m t`, so that $`m \ge 0`, almost everywhere. -/
private theorem abs_integral_mul_exp_abs_integral_le (hm : IntegrableOn m (Icc t₀ T))
    (hFm : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖F t x₀‖ ≤ m t)
    (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc t₀ T)) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    |∫ s in t₀..t, m s| * exp |∫ s in t₀..t, (L s : ℝ)| ≤
      (∫ s in t₀..T, m s) * exp (∫ s in t₀..T, (L s : ℝ)) := by
  have hm₀ : ∀ᵐ t ∂volume.restrict (Icc t₀ T), 0 ≤ m t := hFm.mono fun _ h ↦ (norm_nonneg _).trans h
  have hT : t₀ ≤ T := ht.1.trans ht.2
  have hsub : Ι t₀ t ⊆ Ι t₀ T := uIoc_subset_uIoc_of_uIcc_subset_uIcc
    (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact ht))
  have hIoc : Ι t₀ T ⊆ Icc t₀ T := uIoc_subset_uIcc.trans (uIcc_of_le hT).le
  have hm₀' : 0 ≤ᵐ[volume.restrict (Ι t₀ T)] m := ae_restrict_of_ae_restrict_of_subset hIoc hm₀
  have hL₀' : 0 ≤ᵐ[volume.restrict (Ι t₀ T)] fun s ↦ (L s : ℝ) :=
    .of_forall fun s ↦ (L s).coe_nonneg
  have h1 := intervalIntegral.abs_integral_mono_interval hsub hm₀'
    ((hm.mono_set (uIcc_of_le hT).le).intervalIntegrable)
  have h2 := intervalIntegral.abs_integral_mono_interval hsub hL₀'
    ((hL.mono_set (uIcc_of_le hT).le).intervalIntegrable)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hT hm₀)] at h1
  have h2' : |∫ s in t₀..t, (L s : ℝ)| ≤ ∫ s in t₀..T, (L s : ℝ) :=
    h2.trans_eq (abs_of_nonneg (intervalIntegral.integral_nonneg hT fun s _ ↦ (L s).coe_nonneg))
  exact mul_le_mul h1 (exp_le_exp.2 h2') (exp_pos _).le
    ((abs_nonneg _).trans h1)

omit [NormedSpace ℝ E] in
/-- The bound of the a priori estimate is nonnegative when $`\|F t x_0\| \le m t` almost everywhere.
-/
private theorem integral_mul_exp_integral_nonneg (hm : IntegrableOn m (Icc t₀ T))
    (hFm : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖F t x₀‖ ≤ m t)
    (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc t₀ T)) (hT : t₀ ≤ T) :
    0 ≤ (∫ t in t₀..T, m t) * exp (∫ t in t₀..T, (L t : ℝ)) :=
  (mul_nonneg (abs_nonneg _) (exp_pos _).le).trans
    (abs_integral_mul_exp_abs_integral_le hm hFm hL (left_mem_Icc.2 hT))

/-- The truncation $`G(t, y) = F(t, \pi(y))` of a field Lipschitz on the ball, by the radial
retraction $`\pi` onto the ball, satisfies the hypotheses of the global theorem on $`[a, b]`, with
the Lipschitz constant $`2 L(t)`. -/
private theorem integrableOn_lipschitzWith_comp_centeredRadialRetraction (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall x₀ r, IntegrableOn (fun t ↦ F t x) (Icc a b))
    (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc a b))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc a b), LipschitzOnWith (L t) (F t) (closedBall x₀ r)) :
    (∀ y, IntegrableOn (fun t ↦ F t (centeredRadialRetraction x₀ r y)) (Icc a b)) ∧
      IntegrableOn (fun t ↦ ((L t * 2 : ℝ≥0) : ℝ)) (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        LipschitzWith (L t * 2) (fun y ↦ F t (centeredRadialRetraction x₀ r y)) :=
  ⟨fun y ↦ hF _ (centeredRadialRetraction_mem_closedBall hr y),
    by
      have h : IntegrableOn (fun t ↦ (L t : ℝ) * 2) (Icc a b) := hL.mul_const 2
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using h,
    hLip.mono fun _ ht ↦ ht.comp_centeredRadialRetraction hr⟩

/-- Along a curve with values in the ball on $`[t_0, t]`, the integral equations of {lean}`F` and of
its truncation $`G(t, y) = F(t, \pi(y))` agree at {lean}`t`. -/
private theorem picard_comp_centeredRadialRetraction {x : ℝ → E} {t : ℝ}
    (hx : ∀ s ∈ uIcc t₀ t, x s ∈ closedBall x₀ r) :
    ODE.picard (fun s y ↦ F s (centeredRadialRetraction x₀ r y)) t₀ x₀ x t =
      ODE.picard F t₀ x₀ x t := by
  simp only [ODE.picard_apply]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    simp only [centeredRadialRetraction_of_mem_closedBall (hx s hs)]

/-- A curve with values in the ball on $`[a, b] \ni t_0` solves the integral equation of {lean}`F`
there if and only if it solves that of the truncation $`G(t, y) = F(t, \pi(y))`. -/
private theorem forall_mem_Icc_eq_picard_comp_centeredRadialRetraction_iff (ht₀ : t₀ ∈ Icc a b)
    {x : ℝ → E} (hB : MapsTo x (Icc a b) (closedBall x₀ r)) :
    (∀ t ∈ Icc a b,
      x t = ODE.picard (fun s y ↦ F s (centeredRadialRetraction x₀ r y)) t₀ x₀ x t) ↔
      ∀ t ∈ Icc a b, x t = ODE.picard F t₀ x₀ x t :=
  forall₂_congr fun _ ht ↦ by
    rw [picard_comp_centeredRadialRetraction (F := F) fun s hs ↦ hB (uIcc_subset_Icc ht₀ ht hs)]

/-- A solution on $`[a, b] \ni t_0` of the integral equation of the truncation
$`G(t, y) = F(t, \pi(y))` satisfies the a priori bound at the initial value with the constant
{lean}`L t`, because $`\pi` moves no point farther from {lean}`x₀`. -/
private theorem norm_sub_le_of_forall_mem_Icc_eq_picard_comp_centeredRadialRetraction
    (hr : 0 ≤ r) (ht₀ : t₀ ∈ Icc a b) (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc a b))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc a b), LipschitzOnWith (L t) (F t) (closedBall x₀ r))
    (hm : IntegrableOn m (Icc a b)) (hFm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖F t x₀‖ ≤ m t)
    {x : ℝ → E} (hx : ContinuousOn x (Icc a b))
    (h : ∀ t ∈ Icc a b,
      x t = ODE.picard (fun s y ↦ F s (centeredRadialRetraction x₀ r y)) t₀ x₀ x t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t - x₀‖ ≤ |∫ s in t₀..t, m s| * exp |∫ s in t₀..t, (L s : ℝ)| := by
  have hG₀ : centeredRadialRetraction x₀ r x₀ = x₀ :=
    centeredRadialRetraction_of_mem_closedBall (mem_closedBall_self hr)
  have hLx₀ : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y,
      dist (F t (centeredRadialRetraction x₀ r y)) (F t x₀) ≤ L t * dist y x₀ :=
    hLip.mono fun _ ht ↦ ht.dist_comp_centeredRadialRetraction_le hr
  exact norm_sub_le_mul_exp_of_forall_mem_Icc_eq_picard_of_dist_le hL ht₀ hm
    (by simpa only [hG₀] using hFm) (by simpa only [hG₀] using hLx₀) hx h ht

/-- *The nonlinear Carathéodory theorem on a ball: existence.* Let the sections $`t \mapsto F t x`,
$`x \in \operatorname{closedBall}(x_0, r)`, be strongly measurable on $`[t_0, T]`, let $`F(t)` be
Lipschitz on the ball with constant $`L(t)` and $`\|F t x_0\| \le m t` for almost every
$`t \in [t_0, T]`, with {lean}`L` and {lean}`m` integrable, and let
$`\left(\int_{t_0}^{T} m(t)\,dt\right) \exp\left(\int_{t_0}^{T} L(t)\,dt\right) \le r`. Then there
is a curve $`x` continuous on $`[t_0, T]`, with values in the ball, such that
$`x(t) = x_0 + \int_{t_0}^{t} F(s, x(s))\,ds` for $`t \in [t_0, T]`. -/
theorem exists_continuousOn_mapsTo_closedBall_forall_mem_Icc_eq_picard [CompleteSpace E]
    (hF : ∀ x ∈ closedBall x₀ r,
      AEStronglyMeasurable (fun t ↦ F t x) (volume.restrict (Icc t₀ T)))
    (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc t₀ T))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc t₀ T), LipschitzOnWith (L t) (F t) (closedBall x₀ r))
    (hm : IntegrableOn m (Icc t₀ T)) (hFm : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖F t x₀‖ ≤ m t)
    (hr : (∫ t in t₀..T, m t) * exp (∫ t in t₀..T, (L t : ℝ)) ≤ r) :
    ∃ x : ℝ → E, ContinuousOn x (Icc t₀ T) ∧ MapsTo x (Icc t₀ T) (closedBall x₀ r) ∧
      ∀ t ∈ Icc t₀ T, x t = ODE.picard F t₀ x₀ x t := by
  rcases lt_or_ge T t₀ with hT | hT
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hT], by simp [Icc_eq_empty_of_lt hT, mapsTo_empty],
      by simp [Icc_eq_empty_of_lt hT]⟩
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.2 hT
  have hr₀ : 0 ≤ r := (integral_mul_exp_integral_nonneg hm hFm hL hT).trans hr
  -- On the ball, `‖F t x‖ ≤ m t + L t * r`, so the measurable sections are integrable.
  have hFi : ∀ x ∈ closedBall x₀ r, IntegrableOn (fun t ↦ F t x) (Icc t₀ T) := fun x hx ↦
    (hm.add (hL.mul_const r)).mono' (hF x hx) <| (hLip.and hFm).mono fun t ⟨hLt, hFt⟩ ↦
      calc ‖F t x‖ ≤ ‖F t x₀‖ + ‖F t x - F t x₀‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ m t + L t * r := add_le_add hFt <| (dist_eq_norm (F t x) (F t x₀)).symm.trans_le <|
        (hLt.dist_le_mul x hx x₀ (mem_closedBall_self hr₀)).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) (L t).coe_nonneg)
  obtain ⟨hG, hL₂, hGLip⟩ :=
    integrableOn_lipschitzWith_comp_centeredRadialRetraction hr₀ hFi hL hLip
  obtain ⟨x, hx, hxe⟩ :=
    exists_continuousOn_forall_mem_Icc_eq_picard_of_lipschitzWith hG hL₂ hGLip ht₀ x₀
  have hB : MapsTo x (Icc t₀ T) (closedBall x₀ r) := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le_of_forall_mem_Icc_eq_picard_comp_centeredRadialRetraction hr₀ ht₀ hL hLip
      hm hFm hx hxe ht).trans ((abs_integral_mul_exp_abs_integral_le hm hFm hL ht).trans hr)
  exact ⟨x, hx, hB, (forall_mem_Icc_eq_picard_comp_centeredRadialRetraction_iff ht₀ hB).1 hxe⟩

/-- *The nonlinear Carathéodory theorem on a ball: uniqueness.* Let $`t_0 \in [a, b]`, let the
sections $`t \mapsto F t x`, $`x \in \operatorname{closedBall}(x_0, r)`, be integrable on $`[a, b]`
and let $`F(t)` be Lipschitz on the ball with constant $`L(t)` for almost every $`t \in [a, b]`,
with {lean}`L` integrable. Two curves continuous on $`[a, b]`, with values in the ball, that solve
$`x(t) = x_0 + \int_{t_0}^{t} F(s, x(s))\,ds` there agree on $`[a, b]`. -/
theorem eqOn_of_mapsTo_closedBall_of_forall_mem_Icc_eq_picard (ht₀ : t₀ ∈ Icc a b)
    (hF : ∀ x ∈ closedBall x₀ r, IntegrableOn (fun t ↦ F t x) (Icc a b))
    (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc a b))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc a b), LipschitzOnWith (L t) (F t) (closedBall x₀ r))
    {x₁ x₂ : ℝ → E} (hx₁ : ContinuousOn x₁ (Icc a b)) (hx₂ : ContinuousOn x₂ (Icc a b))
    (hB₁ : MapsTo x₁ (Icc a b) (closedBall x₀ r)) (hB₂ : MapsTo x₂ (Icc a b) (closedBall x₀ r))
    (h₁ : ∀ t ∈ Icc a b, x₁ t = ODE.picard F t₀ x₀ x₁ t)
    (h₂ : ∀ t ∈ Icc a b, x₂ t = ODE.picard F t₀ x₀ x₂ t) :
    EqOn x₁ x₂ (Icc a b) := by
  have hr₀ : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 (hB₁ ht₀))
  obtain ⟨hG, hL₂, hGLip⟩ :=
    integrableOn_lipschitzWith_comp_centeredRadialRetraction hr₀ hF hL hLip
  exact eqOn_of_forall_mem_Icc_eq_picard_of_lipschitzWith hG hL₂ hGLip ht₀ hx₁ hx₂
    ((forall_mem_Icc_eq_picard_comp_centeredRadialRetraction_iff ht₀ hB₁).2 h₁)
    ((forall_mem_Icc_eq_picard_comp_centeredRadialRetraction_iff ht₀ hB₂).2 h₂)

/-- *Solutions stay in the ball under the strict inequality.* Let $`F(t)` be Lipschitz on
{lean}`closedBall x₀ r` with constant $`L(t)` and $`\|F t x_0\| \le m t` for almost every
$`t \in [t_0, T]`, with {lean}`L` and {lean}`m` integrable, and let
{lean}`(∫ t in t₀..T, m t) * exp (∫ t in t₀..T, (L t : ℝ)) < r`. Then every curve continuous on
$`[t_0, T]` with $`x(t) = x_0 + \int_{t_0}^{t} F(s, x(s))\,ds` there takes values in the ball. -/
theorem mapsTo_closedBall_of_forall_mem_Icc_eq_picard
    (hL : IntegrableOn (fun t ↦ (L t : ℝ)) (Icc t₀ T))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc t₀ T), LipschitzOnWith (L t) (F t) (closedBall x₀ r))
    (hm : IntegrableOn m (Icc t₀ T)) (hFm : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖F t x₀‖ ≤ m t)
    (hr : (∫ t in t₀..T, m t) * exp (∫ t in t₀..T, (L t : ℝ)) < r) {x : ℝ → E}
    (hx : ContinuousOn x (Icc t₀ T)) (h : ∀ t ∈ Icc t₀ T, x t = ODE.picard F t₀ x₀ x t) :
    MapsTo x (Icc t₀ T) (closedBall x₀ r) := by
  by_contra hc
  obtain ⟨t₁, ht₁, ht₁B⟩ := not_forall₂.1 hc
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.2 (ht₁.1.trans ht₁.2)
  have hr₀ : 0 < r := (integral_mul_exp_integral_nonneg hm hFm hL (ht₁.1.trans ht₁.2)).trans_lt hr
  -- The first time `b` at which `x` reaches the sphere.
  set S := Icc t₀ T ∩ x ⁻¹' {y | r ≤ dist y x₀}
  have hSc : IsClosed S := hx.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have ht₁S : t₁ ∈ S := ⟨ht₁, (not_le.1 fun h' ↦ ht₁B (mem_closedBall.2 h')).le⟩
  set b := sInf S
  have hbdd : BddBelow S := ⟨t₀, fun u hu ↦ hu.1.1⟩
  have hbS : b ∈ S := hSc.csInf_mem ⟨t₁, ht₁S⟩ hbdd
  have hbI : b ∈ Icc t₀ T := hbS.1
  have hbr : r ≤ dist (x b) x₀ := hbS.2
  have hlt : ∀ s ∈ Ico t₀ b, dist (x s) x₀ < r := fun s hs ↦ not_le.1 fun h' ↦
    (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hbI.2⟩, h'⟩).not_gt hs.2
  have htb : t₀ < b := lt_of_le_of_ne hbI.1 fun he ↦ by
    have hx₀ : x t₀ = x₀ := by rw [h t₀ ht₀]; simp [ODE.picard_apply]
    rw [← he, hx₀, dist_self] at hbr
    exact hbr.not_gt hr₀
  -- On `[t₀, b]` the curve stays in the ball.
  have hsub : Icc t₀ b ⊆ Icc t₀ T := Icc_subset_Icc_right hbI.2
  have hBb : MapsTo x (Icc t₀ b) (closedBall x₀ r) := fun s hs ↦ by
    have hcl : s ∈ closure (Ico t₀ b) := (closure_Ico htb.ne).symm ▸ hs
    have hcw : ContinuousWithinAt x (Ico t₀ b) s :=
      (hx s (hsub hs)).mono (Ico_subset_Icc_self.trans hsub)
    refine isClosed_closedBall.closure_subset_iff.2 ?_ (hcw.mem_closure_image hcl)
    rintro _ ⟨u, hu, rfl⟩
    exact mem_closedBall.2 (hlt u hu).le
  have htb' : t₀ ∈ Icc t₀ b := left_mem_Icc.2 htb.le
  have hbound := norm_sub_le_of_forall_mem_Icc_eq_picard_comp_centeredRadialRetraction hr₀.le
    htb' (hL.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hLip) (hm.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hFm) (hx.mono hsub)
    ((forall_mem_Icc_eq_picard_comp_centeredRadialRetraction_iff htb' hBb).2
      fun s hs ↦ h s (hsub hs)) (right_mem_Icc.2 htb.le)
  have := (hbound.trans (abs_integral_mul_exp_abs_integral_le hm hFm hL hbI)).trans_lt hr
  rw [← dist_eq_norm] at this
  exact this.not_ge hbr

end TauCeti
