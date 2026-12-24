/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient fields read through the $`W^{1,p}` transfer far out on an end

Let $`\Phi` be a conformal band chart of a domain $`U \subseteq \mathbb{R} \times \mathbb{R}`, with
chart $`\varphi` and conformal scale $`r`, and let $`\rho` be a weight on $`U`. A coefficient field
$`M` on $`U` is read on the cylinder along $`\varphi` through a jet coefficient of the transfer:
through the jet coefficient {name}`TauCeti.ConformalBandChart.transferCoeff` of the $`W^{1,2}`
transfer, or through the $`W^{1,p}` jet coefficient
{name}`TauCeti.ConformalBandChart.areaTransferCoeff`, which is $`a = (r \sqrt{\rho})^{2 / p - 1}`
times the first. Linear gluing on $`W^{1,p}`
({name (scope := "TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing")}`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`)
compares coefficient fields read through the $`W^{1,p}` jet coefficient, while the coefficient
fields of linearized operators along pre-glued maps are usually compared through the jet coefficient
of the $`W^{1,2}` transfer. This file converts the second kind of comparison into the first when the
conformal factor $`r \sqrt{\rho}` read in the chart tends to a positive constant $`c` far out on the
end, as it does on the cylindrical ends of punctured spheres.

* *Pointwise.* $`A \circ (a T) - k Y = a (A \circ T - Y) + (a - k) Y`, so
  $`\|A \circ (a T) - k Y\| \le |a| \|A \circ T - Y\| + |a - k| \|Y\|`
  ({forward}`TauCeti.ConformalBandChart.norm_comp_areaTransferCoeff_sub_smul_le`).
* *Far out on the end.* For every bound $`K` on $`Y` and every $`\delta > 0` there are $`\eta > 0`
  and a height $`S` beyond which $`\|A \circ T - Y\| \le \eta` implies
  $`\|A \circ (a T) - c^e Y\| \le \delta`, with $`e = 2 / p - 1`
  ({forward}`TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`).
* *Limits.* If $`M` read through $`T` tends to a bounded $`G(t)` as $`s \to \infty`, uniformly in
  $`t`, then read through the $`W^{1,p}` jet coefficient it tends to $`c^e G(t)`
  ({forward}`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`).
-/

public section

open Set Filter Topology
open scoped ENNReal

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- *Reading through the $`W^{1,p}` jet coefficient instead of the $`W^{1,2}` one, at a point.* The
$`W^{1,p}` jet coefficient of the transfer is $`a = (r \sqrt{\rho})^{2 / p - 1}` times that of the
$`W^{1,2}` transfer, so an operator {lean}`A` read through it differs from {lean}`k • Y` by at most
$`|a|` times the distance of {lean}`A` read through the $`W^{1,2}` jet coefficient from {lean}`Y`,
plus $`|a - k| \|Y\|`. -/
theorem norm_comp_areaTransferCoeff_sub_smul_le (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ)
    (A Y : V × V × V →L[ℝ] W) (k : ℝ) :
    ‖A.comp (Φ.areaTransferCoeff p ρ β ζ) - k • Y‖ ≤
      |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)| *
          ‖A.comp (Φ.transferCoeff ρ β ζ) - Y‖ +
        |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) - k| * ‖Y‖ := by
  set a := (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)
  have hsplit : A.comp (Φ.areaTransferCoeff p ρ β ζ) - k • Y =
      a • (A.comp (Φ.transferCoeff ρ β ζ) - Y) + (a - k) • Y := by
    rw [areaTransferCoeff_def, ContinuousLinearMap.comp_smul]
    module
  rw [hsplit, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← norm_smul, ← norm_smul]
  exact norm_add_le _ _

/-- *Reading through the $`W^{1,p}` jet coefficient far out on the end.* Suppose that the conformal
factor $`r \sqrt{\rho}` read in the chart tends to $`c > 0` as the height $`s` of the chart tends to
$`\infty`. Then for every bound {lean}`K` and every $`\delta > 0` there are $`\eta > 0` and a height
$`S` such that, beyond $`S`, an operator $`A` which read through the jet coefficient of the
$`W^{1,2}` transfer is within $`\eta` of an operator $`Y` of norm at most {lean}`K` is, read through
the $`W^{1,p}` jet coefficient, within {lean}`δ` of $`c^{2 / p - 1} Y`. -/
theorem exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) (comap Prod.fst atTop) (𝓝 c))
    (β : ℝ × ℝ → ℝ) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ S, ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → ∀ A Y : V × V × V →L[ℝ] W, ‖Y‖ ≤ K →
      ‖A.comp (Φ.transferCoeff ρ β ζ) - Y‖ ≤ η →
        ‖A.comp (Φ.areaTransferCoeff p ρ β ζ) - c ^ (2 / p.toReal - 1) • Y‖ ≤ δ := by
  set l := c ^ (2 / p.toReal - 1)
  set K' := max K 0
  -- Far out, the factor `a = (r √ρ) ^ (2 / p - 1)` is within `ε ≤ 1` of `l`, so `|a| ≤ l + 1`.
  set ε := min 1 (δ / (2 * (K' + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have h := Metric.tendsto_nhds.1 (hlim.rpow_const (p := 2 / p.toReal - 1) (Or.inl hc.ne')) ε hε
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨S, hS⟩ := h
  have hl : 0 < l := Real.rpow_pos_of_pos hc _
  refine ⟨δ / (2 * (l + 1)), by positivity, S, fun ζ hζ A Y hY hAY ↦ ?_⟩
  have haε : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) - l| ≤ ε := by
    simpa only [Real.dist_eq] using (hS ζ.1 hζ ζ rfl).le
  have ha : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)| ≤ l + 1 := by
    have := abs_sub_abs_le_abs_sub ((Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)) l
    rw [abs_of_pos hl] at this
    linarith [min_le_left 1 (δ / (2 * (K' + 1)))]
  have hYK : ‖Y‖ ≤ K' := hY.trans (le_max_left K 0)
  refine (Φ.norm_comp_areaTransferCoeff_sub_smul_le β ζ A Y l).trans ?_
  -- `|a| η ≤ δ / 2` and `|a - l| ‖Y‖ ≤ ε K' ≤ δ / 2`.
  have h₁ : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)| *
      ‖A.comp (Φ.transferCoeff ρ β ζ) - Y‖ ≤ δ / 2 := by
    calc _ ≤ (l + 1) * (δ / (2 * (l + 1))) :=
          mul_le_mul ha hAY (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp
  have h₂ : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) - l| * ‖Y‖ ≤ δ / 2 := by
    calc _ ≤ δ / (2 * (K' + 1)) * K' :=
          mul_le_mul (haε.trans (min_le_right _ _)) hYK (norm_nonneg _) (by positivity)
      _ ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [le_max_right K 0]
  linarith

/-- *Limits read through the $`W^{1,p}` jet coefficient.* Suppose that the conformal factor
$`r \sqrt{\rho}` read in the chart tends to $`c > 0` as the height $`s` of the chart tends to
$`\infty`. If a coefficient field {lean}`M` on {lean}`U`, read along the chart through the jet
coefficient of the $`W^{1,2}` transfer, converges to $`G(t)` as $`s \to \infty`, uniformly for
$`t \in [0, 1]`, and {lean}`G` is bounded there, then read through the $`W^{1,p}` jet coefficient it
converges to $`c^{2 / p - 1} G(t)`. -/
theorem tendstoUniformlyOn_comp_areaTransferCoeff {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) (comap Prod.fst atTop) (𝓝 c))
    {β : ℝ × ℝ → ℝ} {M : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W} {K : ℝ}
    (hGK : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ K)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Φ.transferCoeff ρ β (s, t)))
      G atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Φ.areaTransferCoeff p ρ β (s, t)))
      (fun t ↦ c ^ (2 / p.toReal - 1) • G t) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hMG ⊢
  intro ε hε
  obtain ⟨η, hη, S, hS⟩ :=
    Φ.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le (p := p) (V := V) (W := W)
      hc hlim β K (half_pos hε)
  filter_upwards [hMG η hη, eventually_ge_atTop S] with s hs hsS t ht
  have h := hs t ht
  rw [dist_comm, dist_eq_norm] at h ⊢
  exact (hS (s, t) hsS _ _ (hGK t ht) h.le).trans_lt (half_lt_self hε)

end ConformalBandChart

end TauCeti
