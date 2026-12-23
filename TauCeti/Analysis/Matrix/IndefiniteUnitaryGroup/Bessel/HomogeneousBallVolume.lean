/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousBall
import Mathlib.Analysis.Complex.ExponentialBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume of the homogeneous balls of $`U^0`

Let $`U^0` = {forward_lean (ns := TauCeti)}`besselU0 ϱ (middleGram (κ := κ) N)`, for $`N \ne 0`, be
the group of complex isometries of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` that are
block unitriangular for the levels and fix the frame, with the measure $`\mu^0` =
{forward_lean (ns := TauCeti)}`besselU0Volume ϱ κ N` carried to Lebesgue measure by the free
entries. The homogeneous ball $`B(\rho)` = {forward_lean (ns := TauCeti)}`homogeneousBall ϱ κ N ρ`
consists of the $`u \in U^0` whose coordinates satisfy $`\|\omega(u)\| \le \rho` and
$`\|\mu(u)\| \le \rho^2` in the $`\mathcal{l}^2` operator norm. This file proves, with $`k` =
{name}`Fintype.card` $`\kappa`,

$`\mu^0(B(\rho)) = \rho^{2\varrho(k + \varrho)} \mu^0(B(1))` for $`\rho > 0`,

and that $`\mu^0(B(\rho))` is positive for $`\rho > 0` and finite for every $`\rho`.

In the free coordinates, $`\mu^0` is Lebesgue measure and $`B(\rho)` is the set of $`c` with
$`\|\omega(c)\| \le \rho` and $`\|\mu(c)\| \le \rho^2`. The linear map multiplying the $`\varrho k`
complex coordinates $`u (e_a, x_i)` by $`\rho`, and the $`\varrho(\varrho - 1)/2` complex
coordinates $`u(e_a, e^*_b)` ($`a < b`) and the $`\varrho` real coordinates
$`\operatorname{Im} u(e_a, e^*_a)` by $`\rho^2`, multiplies $`\omega` by $`\rho` and $`\mu` by
$`\rho^2`. So it carries $`B(1)` onto $`B(\rho)`, and its determinant is
$`\rho^{2\varrho k} (\rho^2)^{\varrho^2} = \rho^{2\varrho(k + \varrho)}`.

## Main results

* {forward}`TauCeti.besselU0Volume_homogeneousBall_eq_volume`: $`\mu^0(B(\rho))` is the Lebesgue
  volume of the free coordinates of $`B(\rho)`.
* {forward}`TauCeti.besselU0Volume_homogeneousBall`:
  $`\mu^0(B(\rho)) = \rho^{2\varrho(k + \varrho)} \mu^0(B(1))` for $`\rho > 0`.
* {forward}`TauCeti.besselU0Volume_homogeneousBall_pos`,
  {forward}`TauCeti.besselU0Volume_homogeneousBall_lt_top`: $`0 < \mu^0(B(\rho))` for $`\rho > 0`,
  and $`\mu^0(B(\rho)) < \infty`.
* {forward}`TauCeti.besselU0Volume_homogeneousBall_add_le`:
  $`\mu^0(B(r^2 t + t)) \le 3 \mu^0(B(r^2 t))`, where $`r` is the size of the basis, since
  $`(1 + 1/r^2)^{2\varrho(k + \varrho)} \le e`.

## References

* The scaling of the volume follows the Lean project grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean),
  declarations for the volume of the homogeneous ball, its nonvanishing and its bound for a sum of
  radii. There the dilation acts on a parametrisation of $`U^0` by a complex matrix and a real
  matrix; here it acts on the free coordinates.
* H. Xue, _Bessel models for real unitary groups: the tempered case_, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*}

variable [Fintype κ]

/-- The dilation of the free coordinates by {lean}`ρ`, of weight one on the coordinates
$`u (e_a, x_i)` and of weight two on the others, has determinant $`\rho^{2\varrho(k + \varrho)}`. -/
private theorem det_prodMap_smul_id_besselFreeCoords (ρ : ℝ) :
    LinearMap.det (((ρ • LinearMap.id).prodMap (ρ ^ 2 • LinearMap.id)) :
        BesselFreeCoords ϱ κ →ₗ[ℝ] BesselFreeCoords ϱ κ) =
      ρ ^ (2 * ϱ * (Fintype.card κ + ϱ)) := by
  -- there are `ϱ(ϱ - 1)/2 · 2 + ϱ = ϱ²` real coordinates of weight two
  have h : ((ϱ.choose 2 * 2 + ϱ : ℕ) : ℚ) = ((ϱ * ϱ : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]
    ring
  simp only [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Fintype.card_subtype, Fintype.card_product_filter_lt, ← pow_mul, ← pow_add]
  congr 1
  linear_combination 2 * (Nat.cast_injective h : ϱ.choose 2 * 2 + ϱ = ϱ * ϱ)

/-- The set of free coordinates $`c` with $`\|\omega(c)\| \le \rho` and $`\|\mu(c)\| \le \rho^2` is
closed. -/
private theorem isClosed_setOf_norm_besselOmegaOfFreeCoords_le (ρ : ℝ) :
    IsClosed {c : BesselFreeCoords ϱ κ |
      ‖besselOmegaOfFreeCoords c‖ ≤ ρ ∧ ‖besselMuOfFreeCoords c‖ ≤ ρ ^ 2} :=
  (isClosed_le continuous_besselOmegaOfFreeCoords.norm continuous_const).inter
    (isClosed_le continuous_besselMuOfFreeCoords.norm continuous_const)

variable [DecidableEq κ]

variable {N : ℂ} [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]

/-- *The volume of a homogeneous ball in free coordinates.* For $`N \ne 0`, $`\mu^0(B(\rho))` is the
Lebesgue volume of the set of free coordinates $`c` with $`\|\omega(c)\| \le \rho` and
$`\|\mu(c)\| \le \rho^2`. -/
theorem besselU0Volume_homogeneousBall_eq_volume (hN : N ≠ 0) (ρ : ℝ) :
    besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N ρ) =
      volume {c : BesselFreeCoords ϱ κ |
        ‖besselOmegaOfFreeCoords c‖ ≤ ρ ∧ ‖besselMuOfFreeCoords c‖ ≤ ρ ^ 2} := by
  rw [← (measurePreserving_besselU0FreeEntriesHomeomorph hN).measure_preimage
    (isClosed_setOf_norm_besselOmegaOfFreeCoords_le ρ).nullMeasurableSet]
  congr 1
  ext u
  simp [u.property]

/-- *The volume of the homogeneous balls*: for $`N \ne 0` and $`\rho > 0`,
$`\mu^0(B(\rho)) = \rho^{2\varrho(k + \varrho)} \mu^0(B(1))`, where $`k` is the cardinality of
{lean}`κ`. -/
theorem besselU0Volume_homogeneousBall (hN : N ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N ρ) =
      ENNReal.ofReal (ρ ^ (2 * ϱ * (Fintype.card κ + ϱ))) *
        besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N 1) := by
  let D : BesselFreeCoords ϱ κ →ₗ[ℝ] BesselFreeCoords ϱ κ :=
    (ρ • LinearMap.id).prodMap (ρ ^ 2 • LinearMap.id)
  have h_det : LinearMap.det D = ρ ^ (2 * ϱ * (Fintype.card κ + ϱ)) :=
    det_prodMap_smul_id_besselFreeCoords ρ
  -- `D` multiplies `ω` by `ρ` and `μ` by `ρ²`, so it carries the ball of radius `1` onto that of
  -- radius `ρ`
  have h_ball : D ⁻¹' {c | ‖besselOmegaOfFreeCoords c‖ ≤ ρ ∧ ‖besselMuOfFreeCoords c‖ ≤ ρ ^ 2} =
      {c | ‖besselOmegaOfFreeCoords c‖ ≤ 1 ∧ ‖besselMuOfFreeCoords c‖ ≤ 1 ^ 2} := by
    ext c
    simp [D, besselOmegaOfFreeCoords_dilate, besselMuOfFreeCoords_dilate, norm_smul,
      abs_of_pos hρ, mul_le_iff_le_one_right hρ, mul_le_iff_le_one_right (pow_pos hρ 2)]
  have h_surj : Function.Surjective D :=
    (LinearMap.equivOfDetNeZero D (h_det.trans_ne (pow_pos hρ _).ne')).surjective
  have key := Measure.addHaar_image_linearMap volume D
    (D ⁻¹' {c | ‖besselOmegaOfFreeCoords c‖ ≤ ρ ∧ ‖besselMuOfFreeCoords c‖ ≤ ρ ^ 2})
  rw [Set.image_preimage_eq _ h_surj, h_det, abs_of_pos (pow_pos hρ _), h_ball] at key
  rw [besselU0Volume_homogeneousBall_eq_volume hN, besselU0Volume_homogeneousBall_eq_volume hN, key]

/-- The homogeneous balls of positive radius have positive volume, for $`N \ne 0`. -/
theorem besselU0Volume_homogeneousBall_pos (hN : N ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N ρ) := by
  rw [besselU0Volume_homogeneousBall_eq_volume hN]
  -- the set is a neighbourhood of the free coordinates `0`, where `ω` and `μ` vanish
  refine Measure.measure_pos_of_mem_nhds _ (x := (0 : BesselFreeCoords ϱ κ)) (Eventually.and ?_ ?_)
  · exact (continuous_besselOmegaOfFreeCoords.norm.tendsto' 0 0 (by simp)).eventually_le_const hρ
  · exact (continuous_besselMuOfFreeCoords.norm.tendsto' 0 0 (by simp)).eventually_le_const
      (pow_pos hρ 2)

/-- The homogeneous balls have finite volume, for $`N \ne 0`. -/
theorem besselU0Volume_homogeneousBall_lt_top (hN : N ≠ 0) (ρ : ℝ) :
    besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N ρ) < ⊤ := by
  have := FiniteDimensional.proper_rclike ℂ (Matrix κ (Fin ϱ) ℂ)
  have := FiniteDimensional.proper_rclike ℂ (Matrix (Fin ϱ) (Fin ϱ) ℂ)
  rw [besselU0Volume_homogeneousBall_eq_volume hN]
  -- the free coordinates `c` are those of the Eichler matrix of `(ω(c), μ(c))`, which lies in a
  -- product of closed balls
  let g (p : Matrix κ (Fin ϱ) ℂ × Matrix (Fin ϱ) (Fin ϱ) ℂ) : BesselFreeCoords ϱ κ :=
    besselFreeEntries (besselEichler p.1 p.2)
  have hg : Continuous g :=
    continuous_besselFreeEntries.comp (continuous_fst.matrix_besselEichler continuous_snd)
  have hK : IsCompact (Metric.closedBall (0 : Matrix κ (Fin ϱ) ℂ) ρ ×ˢ
      Metric.closedBall (0 : Matrix (Fin ϱ) (Fin ϱ) ℂ) (ρ ^ 2)) :=
    (isCompact_closedBall 0 ρ).prod (isCompact_closedBall 0 (ρ ^ 2))
  refine lt_of_le_of_lt (measure_mono ?_) (hK.image hg).measure_lt_top
  rintro c ⟨hω, hμ⟩
  exact ⟨(besselOmegaOfFreeCoords c, besselMuOfFreeCoords c),
    ⟨mem_closedBall_zero_iff.2 hω, mem_closedBall_zero_iff.2 hμ⟩,
    besselFreeEntries_besselEichler_besselOmegaOfFreeCoords_besselMuOfFreeCoords c⟩

/-- *Enlarging a homogeneous ball.* For $`N \ne 0`, enlarging the radius from $`r^2 t` to
$`r^2 t + t`, where $`r` is the size of the basis, at most triples the volume. -/
theorem besselU0Volume_homogeneousBall_add_le (hN : N ≠ 0) (t : ℝ) :
    besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N
        ((Fintype.card (BesselIndex ϱ κ) : ℝ) ^ 2 * t + t)) ≤
      3 * besselU0Volume ϱ κ N (Subtype.val ⁻¹' homogeneousBall ϱ κ N
        ((Fintype.card (BesselIndex ϱ κ) : ℝ) ^ 2 * t)) := by
  set r : ℝ := (Fintype.card (BesselIndex ϱ κ) : ℝ) with hr_def
  have hr_eq : r = ϱ + (Fintype.card κ + 1 + ϱ) := by simp [hr_def]
  have hr : 0 < r := by rw [hr_eq]; positivity
  -- for `t ≤ 0` the larger radius is the smaller one
  rcases le_or_gt t 0 with ht | ht
  · exact (measure_mono (Set.preimage_mono (homogeneousBall_mono (by linarith)))).trans
      (le_mul_of_one_le_left zero_le (by norm_num))
  -- for `t > 0` the radius grows by `1 + 1/r²`, and the exponent `d` of the volume formula is at
  -- most `r²`
  set d : ℕ := 2 * ϱ * (Fintype.card κ + ϱ) with hd_def
  have hd : (d : ℝ) ≤ r ^ 2 := by
    rw [hr_eq, hd_def]
    push_cast
    nlinarith [(Fintype.card κ).cast_nonneg (α := ℝ), ϱ.cast_nonneg (α := ℝ)]
  have h_factor : ((r ^ 2)⁻¹ + 1) ^ d ≤ (3 : ℝ) :=
    calc ((r ^ 2)⁻¹ + 1) ^ d ≤ Real.exp ((r ^ 2)⁻¹) ^ d := by
          gcongr
          exact Real.add_one_le_exp _
      _ = Real.exp (d * (r ^ 2)⁻¹) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (mul_inv_le_one_of_le₀ hd (by positivity))
      _ ≤ 3 := Real.exp_one_lt_three.le
  rw [besselU0Volume_homogeneousBall hN (by positivity),
    besselU0Volume_homogeneousBall hN (ρ := r ^ 2 * t) (by positivity), ← mul_assoc]
  gcongr
  rw [show r ^ 2 * t + t = ((r ^ 2)⁻¹ + 1) * (r ^ 2 * t) by field_simp; ring, mul_pow,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat]
  gcongr

end TauCeti
