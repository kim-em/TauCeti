/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.FreeEnergy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Artanh
import scripts.DocRoles

set_option doc.verso true

/-!
# The mean-field equation of the Curie–Weiss model

This file solves the mean-field equation $`\operatorname{tanh}(\beta(m)) = m` of the Curie–Weiss
model and finds the minimisers of the mean-field free energy
{forward_lean}`TauCeti.CurieWeiss.freeEnergy β` on $`[-1, 1]`, on both sides of the phase transition
at $`\beta = 1`.

* For every real $`\beta` the real solutions of $`\operatorname{tanh}(\beta(m)) = m` are exactly
  $`-m\cdot(\beta)`, $`0` and $`m\cdot(\beta)`, where $`m\cdot(\beta)` is the spontaneous
  magnetisation ({forward}`TauCeti.CurieWeiss.setOf_tanh_mul_eq_self`). The free energy decreases on
  $`[0, m\cdot(\beta)]` and increases on $`[m\cdot(\beta), 1]`, so its minimisers on $`[-1, 1]` are
  exactly $`\pm m\cdot(\beta)` ({forward}`TauCeti.CurieWeiss.setOf_isMinOn_freeEnergy`). Hence the
  pressure at zero field is $`-f_{\beta}(m\cdot(\beta))`
  ({forward}`TauCeti.CurieWeiss.pressure_zero_right_eq_neg_freeEnergy`), and the rate function at
  zero field is $`f_{\beta}(m) - f_{\beta}(m\cdot(\beta))`
  ({forward}`TauCeti.CurieWeiss.rateFunction_zero_middle`), vanishing on $`[-1, 1]` exactly at
  $`\pm m\cdot(\beta)` ({forward}`TauCeti.CurieWeiss.rateFunction_zero_middle_eq_zero_iff`).
* _High temperature._ For $`\beta \le 1`, $`m\cdot(\beta) = 0`: the only solution is $`0`, which is
  the only minimiser of the free energy
  ({forward}`TauCeti.CurieWeiss.setOf_tanh_mul_eq_self_of_le_one`,
  {forward}`TauCeti.CurieWeiss.isMinOn_freeEnergy_iff_of_le_one`). The critical case $`\beta = 1` is
  included.
* _Low temperature._ For $`\beta > 1`, $`0 < m\cdot(\beta) < 1`, so there are exactly three
  solutions and two minimisers ({forward}`TauCeti.CurieWeiss.spontaneousMagnetization_pos`), and
  $`m\cdot(\beta)^2 \le 3(\beta - 1)`
  ({forward}`TauCeti.CurieWeiss.spontaneousMagnetization_sq_le`), so the spontaneous magnetisation
  vanishes continuously as $`\beta` decreases to $`1`. The bounds, solutions and minimisers are
  collected in {forward}`TauCeti.CurieWeiss.spontaneousMagnetization_spec`.

The argument works with {name}`Real.artanh`: for $`m \in (-1, 1)`,
$`\operatorname{tanh}(\beta(m)) = m` exactly when $`\operatorname{artanh}(m) = \beta(m)`, and
$`\operatorname{artanh}(m) - \beta(m)` is the derivative of the free energy
({name}`TauCeti.CurieWeiss.hasDerivAt_freeEnergy`). Since {name}`Real.artanh` is strictly convex on
$`[0, 1)`, the slope $`\operatorname{artanh}(m) / m` is strictly increasing on $`(0, 1)`
({name}`Real.strictMonoOn_artanh_div`), so the equation $`\operatorname{artanh}(m) / m = \beta` has
at most one solution there: this replaces the reading of a figure. The slope tends to $`1` at $`0`
and to $`\infty` at $`1`, so for $`\beta > 1` there is a solution, found by the intermediate value
theorem between a point where $`\operatorname{artanh}(m) \le m / (1 - m^2) < \beta(m)` and the point
$`\operatorname{tanh}(\beta)`. The bound on $`m\cdot(\beta)` comes from
$`\operatorname{artanh}(m) \ge m + m^3 / 3`.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, proof of Theorem 2.2, where the solutions are
  counted from a figure, and Remark 2.6, (2.13), for the behaviour of $`m\cdot(\beta)` as $`\beta`
  decreases to $`1`.
-/

public section

open Real Set

namespace TauCeti.CurieWeiss

variable {β : ℝ}

/-! ### The solutions of the mean-field equation -/

/-- A solution $`m \in (0, 1)` of the mean-field equation satisfies
$`\operatorname{artanh}(m) = \beta(m)`. -/
private theorem artanh_eq_mul_of_tanh_mul_eq_self {m : ℝ} (hm : m ∈ Ioo 0 1)
    (h : tanh (β * m) = m) : artanh m = β * m :=
  ((tanh_eq_iff_eq_artanh ⟨by linarith [hm.1], hm.2⟩).1 h).symm

/-- A solution $`m \in (0, 1)` of the mean-field equation satisfies {lean}`artanh m / m = β`. -/
private theorem artanh_div_eq_of_tanh_mul_eq_self {m : ℝ} (hm : m ∈ Ioo 0 1)
    (h : tanh (β * m) = m) : artanh m / m = β := by
  rw [div_eq_iff hm.1.ne', artanh_eq_mul_of_tanh_mul_eq_self hm h]

/-- A positive spontaneous magnetisation lies in $`(0, 1)`. -/
private theorem spontaneousMagnetization_mem_Ioo (h : 0 < spontaneousMagnetization β) :
    spontaneousMagnetization β ∈ Ioo 0 1 :=
  ⟨h, spontaneousMagnetization_lt_one β⟩

/-- A positive spontaneous magnetisation satisfies {forward_lean}`artanh m*(β) / m*(β) = β`. -/
private theorem artanh_div_spontaneousMagnetization (h : 0 < spontaneousMagnetization β) :
    artanh (spontaneousMagnetization β) / spontaneousMagnetization β = β :=
  artanh_div_eq_of_tanh_mul_eq_self (spontaneousMagnetization_mem_Ioo h)
    (tanh_mul_spontaneousMagnetization β)

/-- A positive spontaneous magnetisation satisfies
$`\operatorname{artanh}(m)\cdot(\beta) = \beta(m)\cdot(\beta)`. -/
private theorem artanh_spontaneousMagnetization (h : 0 < spontaneousMagnetization β) :
    artanh (spontaneousMagnetization β) = β * spontaneousMagnetization β :=
  artanh_eq_mul_of_tanh_mul_eq_self (spontaneousMagnetization_mem_Ioo h)
    (tanh_mul_spontaneousMagnetization β)

/-- For $`\beta \le 1` and $`m \in (0, 1)`, $`\beta(m) \le m < \operatorname{artanh}(m)`. -/
private theorem mul_lt_artanh_of_le_one (hβ : β ≤ 1) {m : ℝ} (hm : m ∈ Ioo 0 1) :
    β * m < artanh m :=
  calc β * m ≤ m := by simpa using mul_le_mul_of_nonneg_right hβ hm.1.le
    _ < artanh m := self_lt_artanh hm.1 hm.2

/-- The mean-field equation has at most one positive solution, so a positive solution is the
spontaneous magnetisation. -/
theorem eq_spontaneousMagnetization_of_tanh_mul_eq_self {m : ℝ} (hm : 0 < m)
    (h : tanh (β * m) = m) : m = spontaneousMagnetization β := by
  have hm₁ : m < 1 := h ▸ tanh_lt_one _
  have hs : 0 < spontaneousMagnetization β := hm.trans_le (le_spontaneousMagnetization hm.le h)
  refine strictMonoOn_artanh_div.injOn ⟨hm, hm₁⟩ (spontaneousMagnetization_mem_Ioo hs) ?_
  rw [artanh_div_spontaneousMagnetization hs, artanh_div_eq_of_tanh_mul_eq_self ⟨hm, hm₁⟩ h]

/-- *The solutions of the mean-field equation.* For every real {lean}`β`, the real solutions of
$`\operatorname{tanh}(\beta(m)) = m` are exactly $`-m\cdot(\beta)`, $`0` and $`m\cdot(\beta)`. -/
theorem setOf_tanh_mul_eq_self (β : ℝ) :
    {m : ℝ | tanh (β * m) = m} =
      {-spontaneousMagnetization β, 0, spontaneousMagnetization β} := by
  ext m
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    rcases lt_trichotomy m 0 with hm | hm | hm
    · left
      rw [← eq_spontaneousMagnetization_of_tanh_mul_eq_self (neg_pos.2 hm)
        (by rw [mul_neg, tanh_neg, h]), neg_neg]
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (eq_spontaneousMagnetization_of_tanh_mul_eq_self hm h))
  · rintro (rfl | rfl | rfl)
    · rw [mul_neg, tanh_neg, tanh_mul_spontaneousMagnetization]
    · simp
    · exact tanh_mul_spontaneousMagnetization β

/-! ### High temperature -/

/-- *No spontaneous magnetisation at high temperature.* For $`\beta \le 1`, $`m\cdot(\beta) = 0`: a
positive solution $`m` would give
$`\operatorname{artanh}(m) = \beta(m) \le m < \operatorname{artanh}(m)`. -/
theorem spontaneousMagnetization_eq_zero_of_le_one (hβ : β ≤ 1) :
    spontaneousMagnetization β = 0 := by
  refine (spontaneousMagnetization_nonneg β).eq_or_lt'.resolve_right fun hs ↦ ?_
  exact (mul_lt_artanh_of_le_one hβ (spontaneousMagnetization_mem_Ioo hs)).ne
    (artanh_spontaneousMagnetization hs).symm

/-- *Uniqueness of the solution of the mean-field equation at high temperature.* For $`\beta \le 1`
the only real solution of $`\operatorname{tanh}(\beta(m)) = m` is $`m = 0`. -/
theorem setOf_tanh_mul_eq_self_of_le_one (hβ : β ≤ 1) : {m : ℝ | tanh (β * m) = m} = {0} := by
  rw [setOf_tanh_mul_eq_self, spontaneousMagnetization_eq_zero_of_le_one hβ, neg_zero,
    insert_eq_of_mem (mem_insert _ _), pair_eq_singleton]

/-! ### Low temperature -/

/-- For $`\beta > 1` the mean-field equation has a solution in $`(0, 1)`. It lies between
$`a = (1 - 1 / \beta) / 2`, where $`\operatorname{artanh}(a) \le a / (1 - a^2) < \beta(a)`, and
{lean}`tanh β`, where
$`\operatorname{artanh}(\operatorname{tanh}(\beta)) = \beta > \beta \operatorname{tanh}(\beta)`. -/
private theorem exists_tanh_mul_eq_self_of_one_lt (hβ : 1 < β) :
    ∃ m ∈ Ioo (0 : ℝ) 1, tanh (β * m) = m := by
  have hβ₀ : 0 < β := by linarith
  set a := (1 - 1 / β) / 2 with ha
  have h1β : 1 / β < 1 := (div_lt_one hβ₀).2 hβ
  have ha₀ : 0 < a := by rw [ha]; linarith [one_div_pos.2 hβ₀]
  have ha₁ : a < 1 := by rw [ha]; linarith [one_div_pos.2 hβ₀]
  have h2a : 2 * β * a = β - 1 := by rw [ha]; field_simp
  set b := tanh β
  have hb₀ : 0 < b := by simpa only [tanh_zero] using tanh_strictMono hβ₀
  have hb₁ : b < 1 := tanh_lt_one β
  -- `φ m = artanh m - β m` is negative at `a` and positive at `b`.
  have hφa : artanh a - β * a < 0 := by
    have hden : 0 < 1 - a ^ 2 := by nlinarith
    have hlt : a / (1 - a ^ 2) < β * a := by
      rw [div_lt_iff₀ hden, ← sub_pos]
      have hkey : β * a * (1 - a ^ 2) - a = β * a ^ 2 * (2 - a) := by
        linear_combination (-a) * h2a
      rw [hkey]
      have : (0 : ℝ) < 2 - a := by linarith
      positivity
    linarith [artanh_le_self_div_one_sub_sq ha₀.le ha₁]
  have hφb : 0 < artanh b - β * b := by
    rw [artanh_tanh]
    nlinarith
  have hsub : uIcc a b ⊆ Ioo 0 1 := ordConnected_Ioo.uIcc_subset ⟨ha₀, ha₁⟩ ⟨hb₀, hb₁⟩
  have hcont : ContinuousOn (fun m ↦ artanh m - β * m) (uIcc a b) :=
    (continuousOn_artanh.mono fun x hx ↦ ⟨by linarith [(hsub hx).1], (hsub hx).2⟩).sub
      (continuous_const.mul continuous_id).continuousOn
  obtain ⟨m, hm, hm₀⟩ := intermediate_value_uIcc hcont (mem_uIcc.2 (Or.inl ⟨hφa.le, hφb.le⟩))
  have hm' := hsub hm
  refine ⟨m, hm', (tanh_eq_iff_eq_artanh ⟨by linarith [hm'.1], hm'.2⟩).2 ?_⟩
  beta_reduce at hm₀
  linarith

/-- *Spontaneous magnetisation at low temperature.* For $`\beta > 1`, $`m\cdot(\beta) > 0`, so
$`-m\cdot(\beta)`, $`0` and $`m\cdot(\beta)` are three distinct solutions of the mean-field
equation. -/
theorem spontaneousMagnetization_pos (hβ : 1 < β) : 0 < spontaneousMagnetization β := by
  obtain ⟨m, hm, h⟩ := exists_tanh_mul_eq_self_of_one_lt hβ
  exact hm.1.trans_le (le_spontaneousMagnetization hm.1.le h)

/-- The spontaneous magnetisation is positive exactly above the critical point $`\beta = 1`. -/
theorem spontaneousMagnetization_pos_iff : 0 < spontaneousMagnetization β ↔ 1 < β := by
  refine ⟨fun h ↦ ?_, spontaneousMagnetization_pos⟩
  by_contra hβ
  exact h.ne' (spontaneousMagnetization_eq_zero_of_le_one (not_lt.1 hβ))

/-- *The spontaneous magnetisation near the critical point.* For $`\beta \ge 1`,
$`m\cdot(\beta)^2 \le 3(\beta - 1)`, from
$`\beta \, m\cdot(\beta) = \operatorname{artanh}(m\cdot(\beta)) \ge m\cdot(\beta) + m\cdot(\beta)^3 / 3`.
-/
theorem spontaneousMagnetization_sq_le (hβ : 1 ≤ β) :
    spontaneousMagnetization β ^ 2 ≤ 3 * (β - 1) := by
  rcases (spontaneousMagnetization_nonneg β).eq_or_lt' with h | h
  · rw [h]
    linarith
  have hart := artanh_spontaneousMagnetization h
  have hcub := add_pow_three_div_three_le_artanh h.le (spontaneousMagnetization_lt_one β)
  nlinarith

/-! ### The minimisers of the free energy -/

/-- On $`(m\cdot(\beta), 1)` the derivative $`\operatorname{artanh}(m) - \beta(m)` of the free
energy is positive. -/
private theorem mul_lt_artanh {m : ℝ} (hm : m ∈ Ioo (spontaneousMagnetization β) 1) :
    β * m < artanh m := by
  have hm₀ : 0 < m := (spontaneousMagnetization_nonneg β).trans_lt hm.1
  rcases le_or_gt β 1 with hβ | hβ
  · exact mul_lt_artanh_of_le_one hβ ⟨hm₀, hm.2⟩
  · have hs := spontaneousMagnetization_pos hβ
    have hlt := strictMonoOn_artanh_div (spontaneousMagnetization_mem_Ioo hs) ⟨hm₀, hm.2⟩ hm.1
    beta_reduce at hlt
    rw [artanh_div_spontaneousMagnetization hs, lt_div_iff₀ hm₀] at hlt
    exact hlt

/-- On $`(0, m\cdot(\beta))` the derivative $`\operatorname{artanh}(m) - \beta(m)` of the free
energy is negative. -/
private theorem artanh_lt_mul {m : ℝ} (hm : m ∈ Ioo 0 (spontaneousMagnetization β)) :
    artanh m < β * m := by
  have hs : 0 < spontaneousMagnetization β := hm.1.trans hm.2
  have hlt := strictMonoOn_artanh_div ⟨hm.1, hm.2.trans (spontaneousMagnetization_lt_one β)⟩
    (spontaneousMagnetization_mem_Ioo hs) hm.2
  beta_reduce at hlt
  rw [artanh_div_spontaneousMagnetization hs, div_lt_iff₀ hm.1] at hlt
  exact hlt

/-- The free energy is strictly decreasing on $`[0, m\cdot(\beta)]`. -/
theorem strictAntiOn_freeEnergy :
    StrictAntiOn (freeEnergy β) (Icc 0 (spontaneousMagnetization β)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_freeEnergy β).continuousOn
    fun m hm ↦ ?_
  rw [interior_Icc] at hm
  rw [deriv_freeEnergy β ⟨by linarith [hm.1],
    hm.2.trans (spontaneousMagnetization_lt_one β)⟩, sub_neg]
  exact artanh_lt_mul hm

/-- The free energy is strictly increasing on $`[m\cdot(\beta), 1]`. -/
theorem strictMonoOn_freeEnergy :
    StrictMonoOn (freeEnergy β) (Icc (spontaneousMagnetization β) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_freeEnergy β).continuousOn
    fun m hm ↦ ?_
  rw [interior_Icc] at hm
  rw [deriv_freeEnergy β ⟨by linarith [(spontaneousMagnetization_nonneg β).trans_lt hm.1], hm.2⟩,
    sub_pos]
  exact mul_lt_artanh hm

/-- Away from $`\pm m\cdot(\beta)` the free energy on $`[-1, 1]` exceeds its value at
$`m\cdot(\beta)`. -/
theorem freeEnergy_spontaneousMagnetization_lt {m : ℝ} (hm : m ∈ Icc (-1) 1)
    (h : |m| ≠ spontaneousMagnetization β) :
    freeEnergy β (spontaneousMagnetization β) < freeEnergy β m := by
  have hs := spontaneousMagnetization_mem_Icc β
  rw [← freeEnergy_abs β m]
  rcases h.lt_or_gt with h | h
  · exact strictAntiOn_freeEnergy ⟨abs_nonneg m, h.le⟩ ⟨hs.1, le_rfl⟩ h
  · exact strictMonoOn_freeEnergy ⟨le_rfl, hs.2⟩ ⟨h.le, abs_le.2 hm⟩ h

/-- *The minimisers of the free energy.* For every real {lean}`β`, the minimisers of the free energy
on $`[-1, 1]` are exactly $`m\cdot(\beta)` and $`-m\cdot(\beta)`. -/
theorem isMinOn_freeEnergy_iff {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    IsMinOn (freeEnergy β) (Icc (-1) 1) m ↔
      m = spontaneousMagnetization β ∨ m = -spontaneousMagnetization β := by
  have hs := spontaneousMagnetization_mem_Icc β
  rw [← abs_eq hs.1]
  constructor
  · intro hmin
    by_contra h
    exact (hmin ⟨by linarith [hs.1], hs.2⟩).not_gt (freeEnergy_spontaneousMagnetization_lt hm h)
  · intro h x hx
    rw [mem_ofPred_eq, ← freeEnergy_abs, h]
    by_cases hx' : |x| = spontaneousMagnetization β
    · rw [← hx', freeEnergy_abs]
    · exact (freeEnergy_spontaneousMagnetization_lt hx hx').le

/-- *The minimiser of the free energy at high temperature.* For $`\beta \le 1`, $`0` is the only
minimiser of the free energy on $`[-1, 1]`. -/
theorem isMinOn_freeEnergy_iff_of_le_one (hβ : β ≤ 1) {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    IsMinOn (freeEnergy β) (Icc (-1) 1) m ↔ m = 0 := by
  rw [isMinOn_freeEnergy_iff hm, spontaneousMagnetization_eq_zero_of_le_one hβ, neg_zero, or_self]

/-- For every real {lean}`β`, the minimisers of {lean}`freeEnergy β` on $`[-1, 1]` are exactly
{lean}`-spontaneousMagnetization β` and {lean}`spontaneousMagnetization β`. -/
theorem setOf_isMinOn_freeEnergy (β : ℝ) :
    {m ∈ Icc (-1 : ℝ) 1 | IsMinOn (freeEnergy β) (Icc (-1) 1) m} =
      {-spontaneousMagnetization β, spontaneousMagnetization β} := by
  ext m
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmin⟩
    exact ((isMinOn_freeEnergy_iff hm).1 hmin).symm
  · intro hm
    have hs := spontaneousMagnetization_mem_Icc β
    have hmem : m ∈ Icc (-1 : ℝ) 1 := by
      rcases hm with rfl | rfl <;> exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    exact ⟨hmem, (isMinOn_freeEnergy_iff hmem).2 hm.symm⟩

/-- For $`\beta > 1`, the spontaneous magnetisation $`m\cdot(\beta)` lies in $`(0, 1)` and satisfies
$`m\cdot(\beta)^2 \le 3(\beta - 1)`. The mean-field equation has exactly the solutions
$`-m\cdot(\beta)`, $`0` and $`m\cdot(\beta)`; only $`\pm m\cdot(\beta)` minimise the free energy on
$`[-1, 1]` (Friedli–Velenik, proof of Theorem 2.2 and Remark 2.6). -/
theorem spontaneousMagnetization_spec (hβ : 1 < β) :
    0 < spontaneousMagnetization β ∧ spontaneousMagnetization β < 1 ∧
      {m : ℝ | tanh (β * m) = m} =
        {-spontaneousMagnetization β, 0, spontaneousMagnetization β} ∧
      {m ∈ Icc (-1 : ℝ) 1 | IsMinOn (freeEnergy β) (Icc (-1) 1) m} =
        {-spontaneousMagnetization β, spontaneousMagnetization β} ∧
      spontaneousMagnetization β ^ 2 ≤ 3 * (β - 1) := by
  exact ⟨spontaneousMagnetization_pos hβ, spontaneousMagnetization_lt_one β,
    setOf_tanh_mul_eq_self β, setOf_isMinOn_freeEnergy β, spontaneousMagnetization_sq_le hβ.le⟩

/-! ### The pressure and the rate function at zero field -/

/-- *The pressure at zero field* is minus the free energy at the spontaneous magnetisation,
for every real {lean}`β`. -/
theorem pressure_zero_right_eq_neg_freeEnergy (β : ℝ) :
    pressure β 0 = -freeEnergy β (spontaneousMagnetization β) := by
  have hs : spontaneousMagnetization β ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [spontaneousMagnetization_nonneg β], (spontaneousMagnetization_mem_Icc β).2⟩
  have hmin := (isMinOn_freeEnergy_iff hs).2 (Or.inl rfl)
  rw [pressure_zero_right, IsLeast.csInf_eq ⟨mem_image_of_mem _ hs, ?_⟩]
  rintro _ ⟨m, hm, rfl⟩
  exact hmin hm

/-- At zero field the rate function is the excess of the free energy over its minimum
$`f_{\beta}(m\cdot(\beta))`. -/
theorem rateFunction_zero_middle (β m : ℝ) :
    rateFunction β 0 m = freeEnergy β m - freeEnergy β (spontaneousMagnetization β) := by
  rw [rateFunction_def, pressure_zero_right_eq_neg_freeEnergy, zero_mul, sub_zero,
    sub_eq_add_neg]

/-- At zero field the rate function vanishes on $`[-1, 1]` exactly at $`\pm m\cdot(\beta)`. -/
theorem rateFunction_zero_middle_eq_zero_iff {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    rateFunction β 0 m = 0 ↔
      m = spontaneousMagnetization β ∨ m = -spontaneousMagnetization β := by
  rw [← isMinOn_freeEnergy_iff hm, rateFunction_eq_zero_iff β 0 hm]
  simp only [zero_mul, zero_sub, isMaxOn_iff, isMinOn_iff, neg_le_neg_iff]

end TauCeti.CurieWeiss
