/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath
public import TauCeti.Analysis.RoughPath.Sewing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Controlled paths and the rough integral

A path $`Y : \mathbb{R} \to W` is _controlled_ by a path $`X : \mathbb{R} \to \mathbb{R}^d` on
$`[0, T]`, with *Gubinelli derivative* $`Y'`, a map from $`\mathbb{R}` to continuous
$`\mathbb{R}`-linear maps from $`\mathbb{R}^d` to $`W`, when $`Y'` is $`\alpha`-Hölder and $`Y`
looks like $`Y'` applied to the increments of $`X` up to a remainder of order $`2\alpha`:
$`\|Y t - Y s - Y' s (X t - X s)\| \le C |t - s|^{2\alpha}`. Controlled paths are the integrands of
rough integration.

For an $`\alpha`-Hölder rough path $`(X, XX)` with $`\alpha > 1/3`, an operator-valued integrand
$`Y`, a map from $`\mathbb{R}` to continuous $`\mathbb{R}`-linear maps from $`\mathbb{R}^d` to $`W`,
controlled by $`X` with derivative $`Y'`, the _rough integral_ $`\int_s^t Y \, dX` is the sewing of
the compensated increments $`Y(u)(X(v) - X(u)) + Y'(u)(XX(u, v))`, where the bilinear map $`Y'(u)`
acts on the second-level tensor $`XX(u, v)` by the contraction
{name (full := TauCeti.RoughPath.contract2)}`RoughPath.contract2`. By Chen's relation the defect of
these increments is a remainder of $`Y` times an increment of $`X` plus an increment of $`Y'` times
the second level, of order $`3\alpha > 1`, so the sewing lemma applies. The integral is additive,
lies within $`O((t - s)^{3\alpha})` of the compensated increment, and is again controlled by $`X`,
with Gubinelli derivative $`Y`.

## Main declarations

* {forward}`TauCeti.IsControlled` α T X Y Y': $`(Y, Y')` is controlled by $`X` on $`[0, T]`.
* {forward}`TauCeti.IsControlled.of_remainder_le`: the remainder bound needs checking only for
  $`s \le t`.
* {forward}`TauCeti.IsControlled.exists_norm_sub_le`: a path controlled by an $`\alpha`-Hölder path
  is $`\alpha`-Hölder.
* {forward}`TauCeti.roughIncrement` of $`X`, $`XX`, $`Y`, $`Y'`: the compensated increments
  $`Y(u)(X(v) - X(u)) + \operatorname{contract2}(Y'(u))(XX(u, v))`.
* {forward}`TauCeti.roughIntegral` of $`X`, $`XX`, $`Y`, $`Y'`: the rough integral, the sewing of
  $`\operatorname{roughIncrement}(X, XX, Y, Y')`.
* {forward}`TauCeti.roughIncrement_defect_eq` and {forward}`TauCeti.norm_roughIncrement_defect_le`:
  the defect of the compensated increments, and its bound by
  $`(K_x K_r + d^2 K_{xx} K_d)(t - s)^{3\alpha}`.
* {forward}`TauCeti.roughIntegral_spec`: *Gubinelli's theorem*: additivity, the local bound
  $`\left\|\int_s^t Y \, dX - Y(s)(X(t) - X(s)) - Y'(s)(XX(s, t))\right\| \le C (K_x K_r + K_{xx} K_d)(t - s)^{3\alpha}`
  with $`C` depending only on $`\alpha` and $`d`, and controlledness of
  $`t \mapsto \int_0^t Y \, dX`.
* {forward}`TauCeti.IsControlled.roughIntegral`: the rough integral of a controlled integrand is
  controlled.

## References

* M. Gubinelli, _Controlling rough paths_, J. Funct. Anal. 216 (2004), 86–140.
* P. K. Friz and M. Hairer, _A Course on Rough Paths_, 2nd ed., Springer, 2020, Definition 4.6,
  p. 70 (controlled paths), Theorem 4.10 and (4.22), p. 71 (the rough integral).
-/

public section

noncomputable section

open Set

namespace TauCeti

open RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Controlled

/-- $`(Y, Y')` is controlled by {lean}`X` on $`[0, T]`: the Gubinelli derivative {lean}`Y'` is
{lean}`α`-Hölder and the remainder $`Y(t) - Y(s) - Y'(s)(X(t) - X(s))` is bounded by
$`C |t - s|^{2\alpha}`. -/
structure IsControlled (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W) :
    Prop where
  /-- The {lean}`α`-Hölder bound of the Gubinelli derivative. -/
  deriv_holder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α
  /-- The $`2\alpha`-Hölder bound of the remainder. -/
  remainder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * |t - s| ^ (2 * α)

/-- A path is controlled by itself, with Gubinelli derivative the identity and remainder $`0`. -/
theorem isControlled_self (α T : ℝ) (X : ℝ → Vec d) :
    IsControlled α T X X fun _ ↦ ContinuousLinearMap.id ℝ (Vec d) :=
  ⟨⟨0, fun _ _ _ _ ↦ by simp⟩, ⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- If {lean}`X` and {lean}`Y'` are {lean}`α`-Hölder on $`[0, T]`, then $`(Y, Y')` is controlled by
{lean}`X` as soon as the remainder bound $`\|Y t - Y s - Y' s (X t - X s)\| \le C (t - s)^{2\alpha}`
holds for ordered times $`0 \le s \le t \le T`. -/
theorem IsControlled.of_remainder_le {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W}
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    (hY' : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α)
    (hR : ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * (t - s) ^ (2 * α)) :
    IsControlled α T X Y Y' := by
  obtain ⟨Cx, hCx⟩ := hX
  obtain ⟨Cd, hCd⟩ := hY'
  obtain ⟨Cr, hCr⟩ := hR
  refine ⟨⟨Cd, hCd⟩, |Cr| + |Cd| * |Cx|, fun s hs t ht ↦ ?_⟩
  have hC : Cr ≤ |Cr| + |Cd| * |Cx| := le_add_of_le_of_nonneg (le_abs_self Cr) (by positivity)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact (hCr s t hs.1 hst ht.2).trans (by gcongr)
  rcases eq_or_lt_of_le hts with rfl | hts
  · simp only [sub_self, map_zero, norm_zero]
    positivity
  have hr : 0 < s - t := sub_pos.2 hts
  have hrem : Y t - Y s - Y' s (X t - X s) =
      -(Y s - Y t - Y' t (X s - X t)) + (Y' s - Y' t) (X s - X t) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hrem, abs_sub_comm, abs_of_pos hr, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (hCr t s ht.1 hts.le hs.2).trans (by gcongr; exact le_abs_self Cr)
  · have hd := hCd t ht s hs
    have hx := hCx t ht s hs
    rw [abs_of_pos hr] at hd hx
    calc ‖(Y' s - Y' t) (X s - X t)‖ ≤ ‖Y' s - Y' t‖ * ‖X s - X t‖ := (Y' s - Y' t).le_opNorm _
      _ ≤ (|Cd| * (s - t) ^ α) * (|Cx| * (s - t) ^ α) := by
          gcongr
          · exact hd.trans (by gcongr; exact le_abs_self Cd)
          · exact hx.trans (by gcongr; exact le_abs_self Cx)
      _ = |Cd| * |Cx| * (s - t) ^ (2 * α) := by rw [two_mul, Real.rpow_add hr]; ring

/-- A path controlled by an {lean}`α`-Hölder path on $`[0, T]`, $`\alpha \ge 0`, is itself
{lean}`α`-Hölder there. -/
theorem IsControlled.exists_norm_sub_le {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hα : 0 ≤ α) (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s‖ ≤ C * |t - s| ^ α := by
  obtain ⟨Cx, hCx⟩ := hX
  obtain ⟨Cd, hCd⟩ := hY.deriv_holder
  obtain ⟨Cr, hCr⟩ := hY.remainder
  set M := ‖Y' 0‖ + |Cd| * T ^ α
  refine ⟨M * |Cx| + |Cr| * T ^ α, fun s hs t ht ↦ ?_⟩
  have hM : ‖Y' s‖ ≤ M := norm_le_norm_zero_add_mul_rpow_of_holder hα hCd hs
  have hsplit : Y t - Y s = Y' s (X t - X s) + (Y t - Y s - Y' s (X t - X s)) := by abel
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖Y' s (X t - X s)‖ ≤ ‖Y' s‖ * ‖X t - X s‖ := (Y' s).le_opNorm _
      _ ≤ M * (|Cx| * |t - s| ^ α) :=
          mul_le_mul hM ((hCx s hs t ht).trans (by gcongr; exact le_abs_self Cx))
            (norm_nonneg _) ((norm_nonneg _).trans hM)
      _ = M * |Cx| * |t - s| ^ α := by ring
  · calc ‖Y t - Y s - Y' s (X t - X s)‖ ≤ |Cr| * |t - s| ^ (2 * α) :=
          (hCr s hs t ht).trans (by gcongr; exact le_abs_self Cr)
      _ ≤ |Cr| * (T ^ α * |t - s| ^ α) := by
          rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hα hα]
          gcongr
          rw [abs_sub_le_iff]
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      _ = |Cr| * T ^ α * |t - s| ^ α := by ring

end Controlled

section RoughIntegral

variable {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {Y : ℝ → Vec d →L[ℝ] W}
  {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}

/-- The compensated increment {lean}`Y u (X v - X u) + contract2 (Y' u) (XX u v)` of the integrand
$`Y`, a map from $`\mathbb{R}` to continuous $`\mathbb{R}`-linear maps from $`\mathbb{R}^d` to $`W`,
with Gubinelli derivative {lean}`Y'` against the rough path {lean}`(X, XX)`: the germ whose sewing
is the rough integral. -/
def roughIncrement (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (u v : ℝ) : W :=
  Y u (X v - X u) + contract2 (Y' u) (XX u v)

theorem roughIncrement_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (u v : ℝ) :
    roughIncrement X XX Y Y' u v = Y u (X v - X u) + contract2 (Y' u) (XX u v) :=
  (rfl)

/-- The rough integral $`\int_s^t Y \, dX` of $`Y`, a map from $`\mathbb{R}` to continuous
$`\mathbb{R}`-linear maps from $`\mathbb{R}^d` to $`W`, with Gubinelli derivative {lean}`Y'` against
the rough path {lean}`(X, XX)`: the sewing of the compensated increments
{lean}`roughIncrement X XX Y Y'`. It is a junk value when the dyadic sums of the increments diverge.
-/
def roughIntegral (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) : W :=
  sewing (roughIncrement X XX Y Y') s t

theorem roughIntegral_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) :
    roughIntegral X XX Y Y' s t = sewing (roughIncrement X XX Y Y') s t :=
  (rfl)

/-- The Hölder constants of the rough integral's hypotheses are nonnegative as soon as $`[0, T]`
contains two distinct times. -/
private theorem holder_constants_nonneg {α T Kx Kxx Kd Kr : ℝ}
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t) :
    0 ≤ Kx ∧ 0 ≤ Kxx ∧ 0 ≤ Kd ∧ 0 ≤ Kr := by
  have hr : 0 < |t - s| := abs_pos.2 (sub_pos.2 hst).ne'
  exact ⟨nonneg_of_mul_nonneg_left ((norm_nonneg (X t - X s)).trans (hX s hs t ht))
      (Real.rpow_pos_of_pos hr _),
    nonneg_of_mul_nonneg_left ((norm_nonneg (XX s t)).trans (hXX s hs t ht))
      (Real.rpow_pos_of_pos hr _),
    nonneg_of_mul_nonneg_left ((norm_nonneg (Y' t - Y' s)).trans (hY' s hs t ht))
      (Real.rpow_pos_of_pos hr _),
    nonneg_of_mul_nonneg_left ((norm_nonneg (Y t - Y s - Y' s (X t - X s))).trans (hR s hs t ht))
      (Real.rpow_pos_of_pos hr _)⟩

/-- The defect of the compensated increments over $`s, u, t`: when Chen's relation holds at
$`(s, u, t)`, it is
{lean}`-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)`, a product of
the remainder of {lean}`Y` with an increment of {lean}`X` plus a product of an increment of
{lean}`Y'` with the second level. -/
theorem roughIncrement_defect_eq {s u t : ℝ}
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    roughIncrement X XX Y Y' s t - roughIncrement X XX Y Y' s u -
        roughIncrement X XX Y Y' u t =
      -(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t) := by
  rw [roughIncrement_def, roughIncrement_def, roughIncrement_def, hchen, contract2_add_right,
    contract2_add_right, contract2_outer, contract2_sub_left]
  simp only [sub_apply, map_sub]
  abel

/-- The defect of the compensated increments over $`0 \le s \le u \le t \le T` is at most
$`(K_x K_r + d^2 K_{xx} K_d)(t - s)^{3\alpha}` when {lean}`X`, {lean}`XX`, {lean}`Y'` and the
remainder of {lean}`Y` satisfy Hölder bounds with constants {lean}`Kx`, {lean}`Kxx`, {lean}`Kd`,
{lean}`Kr` and Chen's relation holds at $`(s, u, t)`. -/
theorem norm_roughIncrement_defect_le {α T Kx Kxx Kd Kr : ℝ} (hα : 0 < α)
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T)
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    ‖roughIncrement X XX Y Y' s t - roughIncrement X XX Y Y' s u -
        roughIncrement X XX Y Y' u t‖ ≤
      (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := by
  rw [roughIncrement_defect_eq hchen]
  rcases eq_or_lt_of_le (hsu.trans hut) with rfl | hst
  · obtain rfl : u = s := le_antisymm hut hsu
    simp [Real.zero_rpow (mul_pos three_pos hα).ne']
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have huI : u ∈ Icc 0 T := ⟨hs.trans hsu, hut.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  obtain ⟨hKx, hKxx, hKd, hKr⟩ := holder_constants_nonneg hX hXX hY' hR hsI htI hst
  -- Each Hölder bound on a subinterval of `[s, t]` is a bound by a power of `t - s`.
  have hmono : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ t → ∀ γ : ℝ, 0 ≤ γ →
      |b - a| ^ γ ≤ (t - s) ^ γ :=
    fun hsa hab hbt γ hγ ↦ by
      rw [abs_of_nonneg (sub_nonneg.2 hab)]
      exact Real.rpow_le_rpow (sub_nonneg.2 hab) (by linarith) hγ
  have hRsu := (hR s hsI u huI).trans (mul_le_mul_of_nonneg_left
    (hmono le_rfl hsu hut _ (by positivity)) hKr)
  have hXut := (hX u huI t htI).trans (mul_le_mul_of_nonneg_left
    (hmono hsu hut le_rfl _ hα.le) hKx)
  have hY'su := (hY' s hsI u huI).trans (mul_le_mul_of_nonneg_left
    (hmono le_rfl hsu hut _ hα.le) hKd)
  have hXXut := (hXX u huI t htI).trans (mul_le_mul_of_nonneg_left
    (hmono hsu hut le_rfl _ (by positivity)) hKxx)
  calc ‖-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)‖
      ≤ ‖Y u - Y s - Y' s (X u - X s)‖ * ‖X t - X u‖ + d ^ 2 * ‖Y' u - Y' s‖ * ‖XX u t‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_contract2_le _ _))
        rw [norm_neg]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Kr * (t - s) ^ (2 * α)) * (Kx * (t - s) ^ α) +
          d ^ 2 * (Kd * (t - s) ^ α) * (Kxx * (t - s) ^ (2 * α)) := by
        gcongr
    _ = (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := by
        rw [show 3 * α = 2 * α + α by ring, Real.rpow_add (sub_pos.2 hst)]
        ring

/-- If the rough integral is additive on $`[0, T]` and within $`K (t - s)^{3\alpha}` of the
compensated increment, then $`t \mapsto \int_0^t Y \, dX` is controlled by {lean}`X` with Gubinelli
derivative {lean}`Y`. -/
private theorem isControlled_roughIntegral_of_norm_sub_le {α T Kx Kxx Kd Kr K : ℝ} (hα : 0 < α)
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    (hadd : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t)
    (hI : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
        K * (t - s) ^ (3 * α)) :
    IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  obtain ⟨CY, hCY⟩ := IsControlled.exists_norm_sub_le hα.le ⟨⟨Kd, hY'⟩, ⟨Kr, hR⟩⟩ ⟨Kx, hX⟩
  set M := ‖Y' 0‖ + |Kd| * T ^ α
  refine IsControlled.of_remainder_le ⟨Kx, hX⟩ ⟨CY, hCY⟩
    ⟨|K| * T ^ α + d ^ 2 * M * |Kxx|, fun s t hs hst ht ↦ ?_⟩
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  rw [hadd 0 s t le_rfl hs hst ht, add_sub_cancel_left, ← sub_add_cancel
    (roughIntegral X XX Y Y' s t - Y s (X t - X s)) (contract2 (Y' s) (XX s t)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ K * (t - s) ^ (3 * α) := hI s t hs hst ht
      _ ≤ |K| * (T ^ α * (t - s) ^ (2 * α)) := by
          rw [show 3 * α = α + 2 * α by ring, Real.rpow_add' hts (by positivity)]
          gcongr
          · exact le_abs_self K
          · linarith [hsI.1]
      _ = |K| * T ^ α * (t - s) ^ (2 * α) := by ring
  · have hXXst : ‖XX s t‖ ≤ |Kxx| * (t - s) ^ (2 * α) := by
      refine (hXX s hsI t htI).trans ?_
      rw [abs_of_nonneg hts]
      gcongr
      exact le_abs_self Kxx
    have hM : ‖Y' s‖ ≤ M := norm_le_norm_zero_add_mul_rpow_of_holder (f := Y') hα.le hY' hsI
    calc _ ≤ d ^ 2 * ‖Y' s‖ * ‖XX s t‖ := norm_contract2_le _ _
      _ ≤ d ^ 2 * M * (|Kxx| * (t - s) ^ (2 * α)) :=
          mul_le_mul (by gcongr) hXXst (norm_nonneg _)
            (mul_nonneg (by positivity) ((norm_nonneg (Y' s)).trans hM))
      _ = d ^ 2 * M * |Kxx| * (t - s) ^ (2 * α) := by ring

/-- *Gubinelli's theorem*: for $`\alpha > 1/3` there is a constant $`C`, depending only on {lean}`α`
and {lean}`d`, such that for every {lean}`α`-Hölder rough path $`(X, XX)` on $`[0, T]` and every
integrand $`Y` with Gubinelli derivative $`Y'`, where $`X`, $`XX`, $`Y'` and the remainder of $`Y`
satisfy Hölder bounds with constants $`K_x`, $`K_{xx}`, $`K_d`, $`K_r`, the rough integral is
additive on $`[0, T]`,
$`\left\|\int_s^t Y \, dX - Y(s)(X(t) - X(s)) - \operatorname{contract2}(Y'(s))(XX(s, t))\right\| \le C (K_x K_r + K_{xx} K_d)(t - s)^{3\alpha}`,
and $`t \mapsto \int_0^t Y \, dX` is controlled by $`X` with Gubinelli derivative $`Y`. -/
theorem roughIntegral_spec [CompleteSpace W] {α : ℝ} (hα : 1 / 3 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Kx Kxx Kd Kr : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
      {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W},
      IsHolderRoughPath α T X XX →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α)) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α)) →
      (∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
        roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
          C * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α)) ∧
      IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  have hγ : 1 < 3 * α := by linarith
  have hα0 : 0 < α := by linarith
  have hr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set C := max 1 ((d : ℝ) ^ 2) / (1 - 2 ^ (1 - 3 * α))
  refine ⟨C, div_pos (lt_max_of_lt_left one_pos) hr, ?_⟩
  intro T Kx Kxx Kd Kr X XX Y Y' hXX hX hXX₂ hY' hR
  have hδ := fun (s u t : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) ↦
    norm_roughIncrement_defect_le hα0 hX hXX₂ hY' hR hs hsu hut ht
      (hXX.chen s ⟨hs, (hsu.trans hut).trans ht⟩ u ⟨hs.trans hsu, hut.trans ht⟩ t
        ⟨(hs.trans hsu).trans hut, ht⟩)
  have hadd : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t :=
    fun s u t hs hsu hut ht ↦ (sewing_add_adjacent hγ hδ hs hsu hut ht).symm
  have hbound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
        C * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α) := by
    intro s t hs hst ht
    have h := norm_sewing_sub_le hγ hδ hs hst ht
    rw [← roughIntegral_def, roughIncrement_def, ← sub_sub] at h
    rcases eq_or_lt_of_le hst with rfl | hst
    · simpa [Real.zero_rpow (mul_pos three_pos hα0).ne'] using h
    have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
    have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
    obtain ⟨hKx, hKxx, hKd, hKr⟩ := holder_constants_nonneg hX hXX₂ hY' hR hsI htI hst
    have hC : Kx * Kr + d ^ 2 * Kxx * Kd ≤ max 1 ((d : ℝ) ^ 2) * (Kx * Kr + Kxx * Kd) := by
      rw [mul_add, mul_assoc _ Kxx]
      exact add_le_add (le_mul_of_one_le_left (mul_nonneg hKx hKr) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hKxx hKd))
    refine h.trans ?_
    calc _ ≤ max 1 ((d : ℝ) ^ 2) * (Kx * Kr + Kxx * Kd) / (1 - 2 ^ (1 - 3 * α)) *
          (t - s) ^ (3 * α) := by gcongr
      _ = _ := by ring
  exact ⟨hadd, hbound, isControlled_roughIntegral_of_norm_sub_le hα0 hX hXX₂ hY' hR hadd hbound⟩

/-- The rough integral of a controlled integrand against an {lean}`α`-Hölder rough path,
$`\alpha > 1/3`, is controlled: $`t \mapsto \int_0^t Y \, dX` is controlled by {lean}`X` with
Gubinelli derivative {lean}`Y`. -/
theorem IsControlled.roughIntegral [CompleteSpace W] {α T : ℝ} (hα : 1 / 3 < α)
    (hXX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Y') :
    IsControlled α T X (fun t ↦ TauCeti.roughIntegral X XX Y Y' 0 t) Y := by
  obtain ⟨C, -, h⟩ := roughIntegral_spec (d := d) (W := W) hα
  obtain ⟨Kx, hX⟩ := hXX.holder
  obtain ⟨Kxx, hXX₂⟩ := hXX.holder₂
  obtain ⟨Kd, hY'⟩ := hY.deriv_holder
  obtain ⟨Kr, hR⟩ := hY.remainder
  exact (h hXX hX hXX₂ hY' hR).2.2

end RoughIntegral

end TauCeti
