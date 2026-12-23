/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Crossing.Finiteness
public import TauCeti.Analysis.Contour.RegularityConditions
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Crossing.Windows
import TauCeti.Analysis.Contour.InvSubCPVExistence
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The crossing angles of a closed immersion, modulo an integer

Hungerbühler–Wasem Proposition 2.2 decomposes a closed piecewise-$`C^1` immersion $`\Lambda` meeting
a point $`s` at the finitely many parameters $`t_1, \ldots, t_n` as
$`\Lambda = \tilde{\Lambda} + \Gamma_1 + \cdots + \Gamma_n`, with $`\tilde{\Lambda}` avoiding $`s`
and each $`\Gamma_{\mathcal{l}}` a model sector of opening angle $`\alpha_{\mathcal{l}}`, and
concludes

$`n_s(\Lambda) = n_s(\tilde{\Lambda}) + \sum_{\ell} \alpha_{\ell} / 2\pi`.

Since $`\tilde{\Lambda}` avoids $`s`, its winding number is an integer
({name}`AbsolutelyContinuousOnInterval.exists_int_windingNumber`). This file proves the identity in
the form that does not name the surgered curve:

$`n_s(\Lambda) - \sum_{\mathcal{l}} \alpha_{\mathcal{l}} / 2\pi \in \mathbb{Z}`,

where $`\alpha_{\mathcal{l}} = \operatorname{crossingAngle}(\Lambda, t_{\mathcal{l}})` is read off
the one-sided tangents at the crossing. Nothing here builds $`\tilde{\Lambda}`, so the integer is
produced abstractly rather than identified with $`n_s(\tilde{\Lambda})`; that identification, which
needs the excise-and-cap construction, is what remains of HW Proposition 2.2.

The proof does not decompose the curve either. It exponentiates. The principal value
$`2\pi i \cdot n_s(\Lambda)` is aggregated out of plain pieces and crossing windows exactly as the
existence proof aggregates it ({name}`TauCeti.Contour.IsPwC1ImmersionOn.cauchyPVExistsAt_inv_sub`),
and both kinds of contribution exponentiate to a chord ratio: a plain piece to
$`(\Lambda u - s)/(\Lambda l - s)`
({name}`AbsolutelyContinuousOnInterval.exp_two_pi_I_mul_windingNumber`), and a crossing window to
that same ratio times $`\exp(i(\alpha_{\mathcal{l}}))`
({forward}`TauCeti.Contour.exp_log_norm_add_arg_eq_mul_exp_crossingAngle` below, which is where the
crossing angle enters). The ratios telescope along the curve and cancel at the closed-up basepoint,
leaving $`\exp(2\pi i \cdot n_s(\Lambda)) = \exp(i \sum_{\ell} \alpha_{\ell})`. Reading that off is
the whole content: with no crossings it is the classical integrality statement, and each crossing
shifts the winding number by its angle over $`2\pi`.

## Main results

* {forward}`TauCeti.Contour.exp_log_norm_add_arg_eq_mul_exp_crossingAngle` — the per-window
  principal value of the Cauchy kernel exponentiates to the window's chord ratio times
  $`\exp(i \cdot \operatorname{crossingAngle})`.
* {forward}`TauCeti.Contour.IsPwC1ImmersionOn.exp_two_pi_I_mul_windingNumber_eq_exp_sum_crossingAngle`
  — $`\exp(2\pi i \cdot n_s(\gamma)) = \exp(i \sum \alpha)` for a closed piecewise-$`C^1` immersion
  based off $`s`.
* {forward}`TauCeti.Contour.IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_sum_crossingAngle` —
  *HW Proposition 2.2, modulo the integer*: $`n_s(\gamma) = k + (\sum \alpha) / 2\pi` for some
  $`k : \mathbb{Z}`, and
  {forward}`TauCeti.Contour.IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_sum_crossingAngle_toFinset`,
  the same against the canonical crossing set of the immersion.
* {forward}`TauCeti.Contour.IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_card_div_two` — the
  smooth case: if every crossing is smooth, each contributes $`\frac{1}{2}`.

## Provenance

No formal source is vendored for the exponential argument. Its two inputs are migrated material:
the per-window principal value of the Cauchy kernel
({module}`TauCeti.Analysis.Contour.PerWindow.CPV`, from the file LocalCutoffs.lean of the AINTLIB
LeanModularForms development) and the crossing-angle reading of its boundary arguments
({module}`TauCeti.Analysis.Contour.RegularityConditions`).

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Proposition 2.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti.Contour

/-- *The per-window principal value exponentiates to the chord ratio times the crossing angle.*
{name (scope := "TauCeti.Analysis.Contour.PerWindow.CPV")}`TauCeti.Contour.perWindow_truncated_integral_tendsto`
evaluates the $`\varepsilon`-truncated integral of the Cauchy kernel over a crossing window to
$`(\log \|w_R\| - \log \|w_L\|) + i \cdot (\arg (-L_L / w_L) + \arg (w_R / L_R))`, where
{lean}`w_L`, {lean}`w_R` are the chords to the two window endpoints and {lean}`L_L`, {lean}`L_R` the
one-sided tangents at the crossing. This identity says its exponential is
$`w_R / w_L \cdot \exp(i \cdot \operatorname{crossingAngle}(\gamma, t_0))`: the log-norm part
supplies the modulus of the chord ratio, and the two boundary arguments supply its argument plus
exactly the crossing angle, by
{name}`TauCeti.Contour.coe_crossingAngle_eq_arg_neg_div_add_arg_div_sub_arg_div`.

The chords {lean}`w_L`, {lean}`w_R` are left free, as they are there; the intended reading takes
them to be $`\gamma (t_0 - \rho) - s` and $`\gamma (t_0 + \rho) - s`. -/
theorem exp_log_norm_add_arg_eq_mul_exp_crossingAngle {γ : ℝ → ℂ} {t₀ : ℝ} {L_R L_L w_L w_R : ℂ}
    (hL_L : L_L ≠ 0) (hL_R : L_R ≠ 0) (hw_L : w_L ≠ 0) (hw_R : w_R ≠ 0)
    (h_R : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L_R))
    (h_L : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L_L)) :
    Complex.exp (((Real.log ‖w_R‖ - Real.log ‖w_L‖ : ℝ) : ℂ) +
        ((((-L_L) / w_L).arg + (w_R / L_R).arg : ℝ) : ℂ) * Complex.I)
      = w_R / w_L * Complex.exp ((crossingAngle γ t₀ : ℂ) * Complex.I) := by
  have hangle : ((((-L_L) / w_L).arg + (w_R / L_R).arg : ℝ) : Real.Angle)
      = ((crossingAngle γ t₀ + (w_R / w_L).arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add,
      coe_crossingAngle_eq_arg_neg_div_add_arg_div_sub_arg_div hL_L hL_R hw_L hw_R h_R h_L]
    abel
  have hnorm : Complex.exp (((Real.log ‖w_R‖ - Real.log ‖w_L‖ : ℝ) : ℂ))
      = ((‖w_R / w_L‖ : ℝ) : ℂ) := by
    rw [norm_div, ← Real.log_div (norm_ne_zero_iff.mpr hw_R) (norm_ne_zero_iff.mpr hw_L),
      ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have hsplit : Complex.exp (((crossingAngle γ t₀ + (w_R / w_L).arg : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((crossingAngle γ t₀ : ℂ) * Complex.I) *
        Complex.exp ((((w_R / w_L).arg : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.exp_add, exp_mul_I_congr_angle hangle, hnorm, hsplit]
  calc ((‖w_R / w_L‖ : ℝ) : ℂ) * (Complex.exp ((crossingAngle γ t₀ : ℂ) * Complex.I) *
        Complex.exp ((((w_R / w_L).arg : ℝ) : ℂ) * Complex.I))
      = (((‖w_R / w_L‖ : ℝ) : ℂ) * Complex.exp ((((w_R / w_L).arg : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((crossingAngle γ t₀ : ℂ) * Complex.I) := by ring
    _ = w_R / w_L * Complex.exp ((crossingAngle γ t₀ : ℂ) * Complex.I) := by
        rw [Complex.norm_mul_exp_arg_mul_I]

/-- *A plain piece of the aggregation.* On a piece $`[l, u]` of $`[a, b]` that keeps a positive
distance from {lean}`s`, the principal value is the winding integral, and its exponential carries
the chord {lean}`γ l - s` to {lean}`γ u - s`; no point of {lean}`T` lies in the piece, so the sector
product is the same at both ends. -/
private theorem exists_hasCauchyPVAt_exp_mul_eq_of_forall_le {γ : ℝ → ℂ} {a b : ℝ} {s : ℂ}
    {T : Finset ℝ} (h_imm : IsPwC1ImmersionOn γ a b) (hab : a ≤ b)
    (hT : ∀ t, t ∈ T ↔ t ∈ Icc a b ∧ γ t = s) {cf : ℝ → ℂ} {m l u : ℝ} (hm_pos : 0 < m)
    (hal : a ≤ l) (hlu : l ≤ u) (hub : u ≤ b) (hfar : ∀ t ∈ Icc l u, m ≤ ‖γ t - s‖) :
    ∃ v : ℂ, HasCauchyPVAt γ l u (fun z => (z - s)⁻¹) s v ∧
      Complex.exp v * ((γ l - s) * ∏ t ∈ T.filter (fun t => t < l), cf t) =
        (γ u - s) * ∏ t ∈ T.filter (fun t => t < u), cf t := by
  have havoid : ∀ t ∈ uIcc l u, γ t ≠ s := by
    intro t ht he
    rw [uIcc_of_le hlu] at ht
    have hle := hfar t ht
    rw [he, sub_self, norm_zero] at hle
    linarith
  have hpc : IsPiecewiseC1On γ l u := h_imm.isPiecewiseC1On.mono (by
    rw [uIcc_of_le hlu, uIcc_of_le hab]
    exact Icc_subset_Icc hal hub)
  have hac := hpc.absolutelyContinuousOnInterval
  have hw : s ∉ γ '' uIcc l u := fun ⟨t, ht, h⟩ ↦ havoid t ht h
  have hint := hac.intervalIntegrable_inv_sub_mul_deriv hw
  have hval : 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ l u s
      = ∫ t in l..u, (γ t - s)⁻¹ * deriv γ t := by
    rw [hac.windingNumber_eq_integral hw, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  refine ⟨2 * (Real.pi : ℂ) * Complex.I * windingNumber γ l u s, ?_, ?_⟩
  · have h0 : HasCauchyPVAt γ l u (fun z => (z - s)⁻¹) s
        (∫ t in l..u, (γ t - s)⁻¹ * deriv γ t) :=
      HasCauchyPVAt.of_avoidance hpc.continuousOn havoid hint
    rwa [← hval] at h0
  · have hfilter : T.filter (fun t => t < l) = T.filter (fun t => t < u) := by
      refine Finset.filter_congr fun t ht => ⟨fun h => by linarith, fun h => ?_⟩
      by_contra hlt
      rw [not_lt] at hlt
      have hle := hfar t ⟨hlt, h.le⟩
      rw [((hT t).mp ht).2, sub_self, norm_zero] at hle
      linarith
    have hl : γ l - s ≠ 0 := sub_ne_zero.mpr (havoid l left_mem_uIcc)
    simp only [hac.exp_two_pi_I_mul_windingNumber hw, hfilter]
    field_simp

/-- *A crossing window of the aggregation.* On a window $`[t_0 - \rho, t_0 + \rho]` inside $`[a, b]`
whose only point on {lean}`s` is the crossing $`t_0 \in T`, with the one-sided tangents {lean}`L_L`,
{lean}`L_R` at {lean}`t₀` and the truncated integral converging to the per-window value
{lean}`hspec` for windows of radius $`\rho \le R`, the principal value exponentiates to the chord
ratio times $`\exp(i \cdot \operatorname{crossingAngle}(\gamma, t_0))`, which is the factor the
sector product {lean}`cf` gains at {lean}`t₀`. -/
private theorem exists_hasCauchyPVAt_exp_mul_eq_of_crossing_window {γ : ℝ → ℂ} {a b : ℝ} {s : ℂ}
    {T : Finset ℝ} (h_imm : IsPwC1ImmersionOn γ a b) (hab : a ≤ b)
    (hT : ∀ t, t ∈ T ↔ t ∈ Icc a b ∧ γ t = s) {cf : ℝ → ℂ} {t₀ ρ R : ℝ} {L_R L_L : ℂ}
    (ht₀ : t₀ ∈ T) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hlo : a < t₀ - ρ) (hhi : t₀ + ρ ≤ b)
    (h_unique : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), γ t = s → t = t₀)
    (hL_R : L_R ≠ 0) (hL_L : L_L ≠ 0)
    (h_tend_R : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L_R))
    (h_tend_L : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L_L))
    (hspec : ∀ l u : ℝ, t₀ - R ≤ l → l < t₀ → t₀ < u → u ≤ t₀ + R → a < l → u ≤ b →
      Tendsto (fun ε : ℝ => ∫ v in l..u,
        if ‖γ v - s‖ > ε then (γ v - s)⁻¹ * deriv γ v else 0) (𝓝[>] (0 : ℝ))
        (𝓝 (((Real.log ‖γ u - s‖ - Real.log ‖γ l - s‖ : ℝ) : ℂ) +
          ((((-L_L) / (γ l - s)).arg + ((γ u - s) / L_R).arg : ℝ) : ℂ) * Complex.I)))
    (hcf : cf t₀ = Complex.exp ((crossingAngle γ t₀ : ℂ) * Complex.I)) :
    ∃ v : ℂ, HasCauchyPVAt γ (t₀ - ρ) (t₀ + ρ) (fun z => (z - s)⁻¹) s v ∧
      Complex.exp v * ((γ (t₀ - ρ) - s) * ∏ t ∈ T.filter (fun t => t < t₀ - ρ), cf t) =
        (γ (t₀ + ρ) - s) * ∏ t ∈ T.filter (fun t => t < t₀ + ρ), cf t := by
  have hwin : uIcc (t₀ - ρ) (t₀ + ρ) ⊆ uIcc a b := by
    rw [uIcc_of_le (by linarith : t₀ - ρ ≤ t₀ + ρ), uIcc_of_le hab]
    exact Icc_subset_Icc hlo.le hhi
  have hpc : IsPiecewiseC1On γ (t₀ - ρ) (t₀ + ρ) := h_imm.isPiecewiseC1On.mono hwin
  have hne : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), t ≠ t₀ → γ t - s ≠ 0 := fun t ht hne0 h0 =>
    hne0 (h_unique t ht (sub_eq_zero.mp h0))
  have hw_L : γ (t₀ - ρ) - s ≠ 0 := hne _ ⟨le_rfl, by linarith⟩ (by intro h; linarith)
  have hw_R : γ (t₀ + ρ) - s ≠ 0 := hne _ ⟨by linarith, le_rfl⟩ (by intro h; linarith)
  refine ⟨_, hasCauchyPVAt_iff.mpr ⟨Filter.eventually_iff_exists_mem.mpr ⟨Ioi 0,
    self_mem_nhdsWithin, fun ε hε => intervalIntegrable_inv_sub_truncated
      hpc.intervalIntegrable_deriv hε⟩, hspec _ _ (by linarith) (by linarith) (by linarith)
      (by linarith) hlo hhi⟩, ?_⟩
  have hnotmem : t₀ ∉ T.filter (fun t => t < t₀ - ρ) := by simp [hρ.le]
  have hfil : T.filter (fun t => t < t₀ + ρ) = insert t₀ (T.filter (fun t => t < t₀ - ρ)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨htT, hlt⟩ => ?_, ?_⟩
    · by_cases h : t < t₀ - ρ
      · exact Or.inr ⟨htT, h⟩
      · exact Or.inl (h_unique t ⟨not_lt.mp h, hlt.le⟩ ((hT t).mp htT).2)
    · rintro (rfl | ⟨htT, hlt⟩)
      · exact ⟨ht₀, by linarith⟩
      · exact ⟨htT, by linarith⟩
  rw [hfil, Finset.prod_insert hnotmem, hcf,
    exp_log_norm_add_arg_eq_mul_exp_crossingAngle hL_L hL_R hw_L hw_R h_tend_R h_tend_L]
  field_simp

/-- *The winding number of a closed immersion exponentiates to its crossing angles.* For a closed
piecewise-$`C^1` immersion {lean}`γ` on $`[a, b]` whose basepoint avoids {lean}`s`, and a finset
{lean}`T` listing exactly the parameters where {lean}`γ` meets {lean}`s`,

$`\exp(2\pi i \cdot n_s(\gamma)) = \exp(i \cdot \sum_{t \in T} \operatorname{crossingAngle}(\gamma, t))`.

The principal value on the left is aggregated by cutting $`[a, b]` into plain pieces, on which
{lean}`γ` keeps a positive distance from {lean}`s`, and one window around each crossing.
Exponentiated, a plain piece contributes the chord ratio of its endpoints, and a crossing window
contributes that ratio times $`\exp(i \cdot \operatorname{crossingAngle})`
({name}`TauCeti.Contour.exp_log_norm_add_arg_eq_mul_exp_crossingAngle`); the ratios telescope, and
closedness cancels the two ends. With $`T = \emptyset` this is the endpoint-ratio proof of
integrality. -/
theorem IsPwC1ImmersionOn.exp_two_pi_I_mul_windingNumber_eq_exp_sum_crossingAngle
    {γ : ℝ → ℂ} {a b : ℝ} {s : ℂ} {T : Finset ℝ}
    (h_imm : IsPwC1ImmersionOn γ a b) (hab : a ≤ b) (hclosed : γ a = γ b) (hbase : γ a ≠ s)
    (hT : ∀ t, t ∈ T ↔ t ∈ Icc a b ∧ γ t = s) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b s)
      = Complex.exp (((∑ t ∈ T, crossingAngle γ t : ℝ) : ℂ) * Complex.I) := by
  have h_Ioo : ∀ t ∈ T, t ∈ Ioo a b := fun t ht =>
    let ⟨⟨h1, h2⟩, he⟩ := (hT t).mp ht
    ⟨h1.lt_of_ne fun h => hbase (h ▸ he), h2.lt_of_ne fun h => hbase (hclosed.trans (h ▸ he))⟩
  have h_complete : ∀ t ∈ Icc a b, γ t = s → t ∈ T := fun t ht he => (hT t).mpr ⟨ht, he⟩
  choose! R hR_pos L_R L_L hL_R hL_L h_tend_R h_tend_L h_spec using
    fun t₀ (ht₀ : t₀ ∈ T) => exists_radius_perWindow_tendsto_log_norm_add_arg h_imm
      (h_Ioo t₀ ht₀) ((hT t₀).mp ht₀).2
  obtain ⟨ρ, hρ_pos, h_endpts, h_pair, hρ_le_R⟩ := exists_common_window_radius_le h_Ioo R hR_pos
  obtain ⟨m, hm_pos, hm⟩ := exists_complement_windows_dist_lower_bound
    (h_imm.continuousOn.mono (uIcc_of_le hab).ge) h_complete
    (fun _ => ρ) fun _ _ => hρ_pos
  have h_unique : ∀ t₀ ∈ T, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), γ t = s → t = t₀ :=
    fun t₀ ht₀ t ht he => eq_of_mem_window_of_eq_of_lt_of_two_mul_lt (h_endpts t₀ ht₀)
      (h_pair t₀ ht₀) h_complete ht he
  set cf : ℝ → ℂ := fun t => Complex.exp ((crossingAngle γ t : ℂ) * Complex.I) with hcf
  set Φ : ℝ → ℂ := fun x => (γ x - s) * ∏ t ∈ T.filter (fun t => t < x), cf t with hΦ
  -- The aggregated principal value, with its exponential telescoped along `Φ`.
  have hQ : ∃ v : ℂ, HasCauchyPVAt γ a b (fun z => (z - s)⁻¹) s v ∧ Complex.exp v * Φ a = Φ b := by
    refine sorted_crossing_gluing_induction
      (Q := fun l u => ∃ v : ℂ, HasCauchyPVAt γ l u (fun z => (z - s)⁻¹) s v ∧
        Complex.exp v * Φ l = Φ u)
      (γ := γ) (s := s) (A := a) (b := b) (r := ρ) (m := m)
      (fun l u hal hlu hub hfar =>
        exists_hasCauchyPVAt_exp_mul_eq_of_forall_le h_imm hab hT hm_pos hal hlu hub hfar) ?_
      (T.sort (· ≤ ·)) (Finset.sortedLT_sort T) a le_rfl hab
      (fun t ht => by linarith [(h_endpts t ((Finset.mem_sort _).mp ht)).1])
      (fun t ht => by linarith [(h_endpts t ((Finset.mem_sort _).mp ht)).2])
      (fun t ht t' ht' hne => (h_pair t ((Finset.mem_sort _).mp ht) t'
        ((Finset.mem_sort _).mp ht') hne).le)
      ?_
      (fun u hu h_avoid => hm u hu fun t ht => h_avoid t ((Finset.mem_sort _).mpr ht))
    · rintro l u₀ u - - ⟨v₁, h₁, e₁⟩ ⟨v₂, h₂, e₂⟩
      refine ⟨v₁ + v₂, h₁.concat h₂, ?_⟩
      rw [Complex.exp_add, mul_comm (Complex.exp v₁), mul_assoc, e₁, e₂]
    · intro t₀ ht₀' _
      have ht₀ : t₀ ∈ T := (Finset.mem_sort _).mp ht₀'
      exact exists_hasCauchyPVAt_exp_mul_eq_of_crossing_window h_imm hab hT ht₀ hρ_pos
        (hρ_le_R t₀ ht₀) (by linarith [(h_endpts t₀ ht₀).1]) (by linarith [(h_endpts t₀ ht₀).2])
        (h_unique t₀ ht₀) (hL_R t₀ ht₀) (hL_L t₀ ht₀) (h_tend_R t₀ ht₀) (h_tend_L t₀ ht₀)
        (h_spec t₀ ht₀) rfl
  obtain ⟨v, hv, he⟩ := hQ
  have hΦa : Φ a = γ a - s := by
    simp only [hΦ, Finset.filter_false_of_mem fun t ht => not_lt.mpr (h_Ioo t ht).1.le,
      Finset.prod_empty, mul_one]
  have hΦb : Φ b = (γ a - s) * ∏ t ∈ T, cf t := by
    simp only [hΦ, ← hclosed, Finset.filter_true_of_mem fun t ht => (h_Ioo t ht).2]
  rw [windingNumber_eq_of_hasCauchyPVAt hv, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  rw [hΦa, hΦb] at he
  have hprod : Complex.exp v = ∏ t ∈ T, cf t :=
    mul_right_cancel₀ (sub_ne_zero.mpr hbase) (by rw [he]; ring)
  rw [hprod, hcf, ← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]

/-- *Hungerbühler–Wasem Proposition 2.2, modulo the integer.* For a closed piecewise-$`C^1`
immersion {lean}`γ` on $`[a, b]` whose basepoint avoids {lean}`s`, and a finset {lean}`T` listing
exactly the parameters where {lean}`γ` meets {lean}`s`, the generalized winding number is an integer
plus the crossing angles over $`2\pi`:

$`n_s(\gamma) = k + (\sum_{t \in T} \operatorname{crossingAngle}(\gamma, t)) / 2\pi`.

In HW's decomposition $`\Lambda = \tilde{\Lambda} + \Gamma_1 + \cdots + \Gamma_n` the integer is
$`n_s(\tilde{\Lambda})`, the winding number of the curve obtained by excising the crossings and
capping them off; that surgery is not performed here, so $`k` is produced abstractly. Everything
else is: the crossings' contribution is exactly their model-sector value
$`\alpha_{\mathcal{l}} / 2\pi`.

With no crossings this is {name}`AbsolutelyContinuousOnInterval.exists_int_windingNumber`, and with
a single smooth crossing it gives the half-integral winding number of the half-residue regime
({forward (full := TauCeti.Contour.IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_card_div_two)}`exists_int_windingNumber_eq_add_card_div_two`).
-/
theorem IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_sum_crossingAngle
    {γ : ℝ → ℂ} {a b : ℝ} {s : ℂ} {T : Finset ℝ}
    (h_imm : IsPwC1ImmersionOn γ a b) (hab : a ≤ b) (hclosed : γ a = γ b) (hbase : γ a ≠ s)
    (hT : ∀ t, t ∈ T ↔ t ∈ Icc a b ∧ γ t = s) :
    ∃ k : ℤ, windingNumber γ a b s
      = k + ((∑ t ∈ T, crossingAngle γ t : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (h_imm.exp_two_pi_I_mul_windingNumber_eq_exp_sum_crossingAngle hab hclosed hbase hT)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨k, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  rw [hk]
  field_simp
  ring

/-- *Hungerbühler–Wasem Proposition 2.2 against the canonical crossing set.* The form of
{name (full := TauCeti.Contour.IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_sum_crossingAngle)}`exists_int_windingNumber_eq_add_sum_crossingAngle`
that takes its crossing finset from the finiteness of the crossing set of an immersion
({name}`TauCeti.Contour.IsPwC1ImmersionOn.finite_crossings`) rather than from the caller. -/
theorem IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_sum_crossingAngle_toFinset
    {γ : ℝ → ℂ} {a b : ℝ} {s : ℂ}
    (h_imm : IsPwC1ImmersionOn γ a b) (hab : a ≤ b) (hclosed : γ a = γ b) (hbase : γ a ≠ s) :
    ∃ k : ℤ, windingNumber γ a b s
      = k + ((∑ t ∈ (h_imm.finite_crossings (z₀ := s)).toFinset, crossingAngle γ t : ℝ) : ℂ)
          / (2 * (Real.pi : ℂ)) :=
  h_imm.exists_int_windingNumber_eq_add_sum_crossingAngle hab hclosed hbase fun t => by
    rw [h_imm.mem_toFinset_finite_crossings_of_le hab]

/-- *Every smooth crossing contributes $`\frac{1}{2}`.* A crossing where the two one-sided tangents
agree has angle $`\pi` ({name}`TauCeti.Contour.crossingAngle_eq_pi`), hence winding weight
$`\pi / 2\pi = \frac{1}{2}`. So a closed immersion running smoothly through {lean}`s` exactly $`n`
times has winding number $`n / 2` modulo an integer — in particular a single smooth crossing gives
the $`\frac{1}{2}` of the half-residue regime and of the valence formula's elliptic point $`i`. -/
theorem IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_card_div_two
    {γ : ℝ → ℂ} {a b : ℝ} {s : ℂ} {T : Finset ℝ}
    (h_imm : IsPwC1ImmersionOn γ a b) (hab : a ≤ b) (hclosed : γ a = γ b) (hbase : γ a ≠ s)
    (hT : ∀ t, t ∈ T ↔ t ∈ Icc a b ∧ γ t = s)
    (hsmooth : ∀ t ∈ T, crossingAngle γ t = Real.pi) :
    ∃ k : ℤ, windingNumber γ a b s = k + (T.card : ℂ) / 2 := by
  obtain ⟨k, hk⟩ := h_imm.exists_int_windingNumber_eq_add_sum_crossingAngle hab hclosed hbase hT
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨k, ?_⟩
  rw [hk, Finset.sum_congr rfl hsmooth, Finset.sum_const, nsmul_eq_mul]
  push_cast
  field_simp


end TauCeti.Contour

end
