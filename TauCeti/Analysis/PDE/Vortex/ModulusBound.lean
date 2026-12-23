/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.AmplitudeForm
public import TauCeti.Analysis.PDE.Vortex.Decay
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# A lower bound for the modulus of a plane vortex in terms of its zeros

Let $`x` be a smooth plane vortex with the degree-$`m` end framing and zero divisor $`D`, a multiset
of $`m` points of $`\mathbb{C}`, and write $`\alpha` for its section. This file proves the explicit
lower bound

$`|\alpha(z)|^2 \ge \prod_{a \in D} \frac{\|z - a\|^2}{\|z - a\|^2 + C}`  for every $`C > 16 m`

({forward}`TauCeti.Vortex.prod_div_le_normSq`). It depends on the vortex only through the distances
to its zeros, so it is uniform over all vortices and all divisors of degree $`m`: the modulus is
close to one at a definite distance from the divisor, with constants depending only on $`m`. Three
consequences are drawn.

* *Polynomial decay.* $`1 - |\alpha(z)|^2 \le \sum_{a \in D} \frac{C}{\|z - a\|^2 + C}`
  ({forward}`TauCeti.Vortex.one_sub_normSq_le_sum`), by $`1 - \prod (1 - t_a) \le \sum t_a`.
* *Zero localization.* A point where $`|\alpha|^2 \le \theta < 1` lies near the divisor:
  $`(1 - \theta) \|z - a\|^2 < m C` for some $`a \in D`
  ({forward}`TauCeti.Vortex.exists_mem_mul_norm_sub_sq_lt`). Equivalently,
  $`|\alpha(z)|^2 > 1 - \delta` at every point at distance at least $`\sqrt{m C / \delta}` from
  every zero, uniformly over all divisors of degree $`m`
  ({forward}`TauCeti.Vortex.one_sub_lt_normSq_of_forall_le_norm_sub`). In particular, when the zeros
  lie in the closed disc of radius $`R_0`, the region where $`|\alpha|^2 \le \theta` lies in a disc
  whose radius depends only on $`m`, $`R_0` and $`\theta`
  ({forward}`TauCeti.Vortex.exists_forall_lt_normSq_of_forall_mem_norm_le`).
* *Uniform exponential decay away from the zeros.* For every rate $`0 \le c < 1 / 2` there is one
  constant $`K`, depending only on $`m` and $`c`, with $`1 - |\alpha(z)|^2 \le K \exp(-c \rho)` for
  every such vortex and every point $`z` at distance at least $`\rho` from all of its zeros
  ({forward}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`), and likewise
  for the curvature
  ({forward}`TauCeti.Vortex.exists_abs_curvature_le_mul_exp_of_forall_le_norm_sub`). The constant
  does not depend on the position of the zeros, so this holds uniformly over the noncompact space of
  all divisors of degree $`m`, for instance for clusters of zeros moving apart. By zero
  localization, $`|\alpha|^2 \ge 4 b^2` for a rate $`c < b < 1 / 2` on the disc about $`z` of radius
  $`\rho` minus a constant depending only on $`m` and $`c`, and the interior estimate
  {name}`TauCeti.Vortex.one_sub_normSq_le_mul_exp_of_forall_le_normSq` bounds the defect at its
  centre. In particular, for every radius $`R_0` and rate $`c < 1 / 2`,
  $`1 - |\alpha(z)|^2 \le K \exp(-c |z|)` for every such vortex whose zeros lie in the closed disc
  of radius $`R_0`, with $`K` depending only on $`m`, $`R_0` and $`c`
  ({forward}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_mem_norm_le`). For a single
  vortex this is {name}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp`; the point is that the
  constant is uniform over a compact window of divisors.

## The comparison argument

By {name}`TauCeti.Vortex.exists_framedGaugeGroup_smul_amplitudeField_eq` the vortex is gauge
equivalent to an amplitude field with section $`\exp(u) f`, $`f(z) = \prod_{a \in D} (z - a)`, where
$`u` solves the regularized scalar equation $`\Delta u = (\exp(2u) |f|^2 - 1) / 8` and
$`u + m \log |z| \to 0`. The lower bound says $`u \ge v` for the comparison function

$`v(z) = -\frac{1}{2} \sum_{a \in D} \log(\|z - a\|^2 + C)`,

since $`\exp(2v) |f|^2 = \prod \frac{\|z - a\|^2}{\|z - a\|^2 + C}`
({forward}`TauCeti.Vortex.prod_div_le_exp_two_mul_mul_norm_prod_sq`). Both $`v + m \log |z|` and
$`u + m \log |z|` tend to zero, so $`v - u` tends to zero at infinity, and by the whole-plane
maximum principle {name}`TauCeti.nonpos_of_tendsto_cocompact_of_laplacian_nonneg` it suffices that
$`\Delta u < \Delta v` wherever $`u < v`. With $`t_a = \frac{C}{\|z - a\|^2 + C} \in (0, 1]`,

$`\Delta v = -\frac{2}{C} \sum t_a^2`,    $`\Delta u \le (\prod (1 - t_a) - 1) / 8`

at such a point. Each $`t_a` is at most $`1 - \prod (1 - t_b)`, so
$`\sum t_a^2 \le m (1 - \prod (1 - t_a))`, and $`C > 16 m` turns these into $`\Delta u < \Delta v`.
(Where $`f` vanishes $`\Delta u = -1 / 8`, while $`\Delta v \ge -2 m / C > -1 / 8`.)

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter Metric Topology InnerProductSpace Laplacian
open scoped ContDiff

/-! ### The comparison function -/

/-- The function $`z \mapsto \sum_{a \in D} \log(\|z - a\|^2 + C)` is $`C^2`, with Laplacian
$`\sum_{a \in D} \frac{4 C}{(\|z - a\|^2 + C)^2}`. -/
private theorem contDiff_sum_log_and_laplacian {C : ℝ} (hC : 0 < C) (D : Multiset ℂ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ (D.map fun a ↦ Real.log (‖w - a‖ ^ 2 + C)).sum) ∧
      ∀ z, Δ (fun w : ℂ ↦ (D.map fun a ↦ Real.log (‖w - a‖ ^ 2 + C)).sum) z =
        (D.map fun a ↦ 4 * C / (‖z - a‖ ^ 2 + C) ^ 2).sum := by
  induction D using Multiset.induction_on with
  | empty => simp [contDiff_const]
  | cons b D ih =>
    have hb : ContDiff ℝ 2 (fun w : ℂ ↦ Real.log (‖w - b‖ ^ 2 + C)) :=
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).log fun w ↦ by positivity
    have heq : (fun w : ℂ ↦ ((b ::ₘ D).map fun a ↦ Real.log (‖w - a‖ ^ 2 + C)).sum) =
        (fun w : ℂ ↦ Real.log (‖w - b‖ ^ 2 + C)) +
          fun w : ℂ ↦ (D.map fun a ↦ Real.log (‖w - a‖ ^ 2 + C)).sum := by
      funext w
      simp
    refine ⟨heq ▸ hb.add ih.1, fun z ↦ ?_⟩
    rw [heq, hb.contDiffAt.laplacian_add ih.1.contDiffAt, laplacian_log_norm_sub_sq_add hC,
      ih.2, Multiset.map_cons, Multiset.sum_cons]

/-- The comparison function:
$`\exp(-\sum \log(\|z - a\|^2 + C)) |\prod (z - a)|^2 = \prod \frac{\|z - a\|^2}{\|z - a\|^2 + C}`.
-/
private theorem exp_neg_sum_log_mul_norm_prod_sq {C : ℝ} (hC : 0 < C) (D : Multiset ℂ) (z : ℂ) :
    Real.exp (-(D.map fun a ↦ Real.log (‖z - a‖ ^ 2 + C)).sum) *
        ‖(D.map fun a ↦ z - a).prod‖ ^ 2 =
      (D.map fun a ↦ ‖z - a‖ ^ 2 / (‖z - a‖ ^ 2 + C)).prod := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons b D ih =>
    have hb : 0 < ‖z - b‖ ^ 2 + C := by positivity
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, ← ih, neg_add,
      Real.exp_add, Real.exp_neg, Real.exp_log hb, norm_mul, mul_pow]
    field_simp

/-- The comparison function has the same growth as the amplitude:
$`-\frac{1}{2} \sum_{a \in D} \log(\|z - a\|^2 + C) + m \log \|z\| \to 0`, where $`m` is the
cardinality of {lean}`D`.
-/
private theorem tendsto_neg_half_mul_sum_log_add_card_mul_log {C : ℝ} (hC : 0 < C)
    (D : Multiset ℂ) :
    Tendsto (fun z : ℂ ↦ -(1 / 2 : ℝ) * (D.map fun a ↦ Real.log (‖z - a‖ ^ 2 + C)).sum +
      Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0) := by
  have hsum : Tendsto (fun z : ℂ ↦
      (D.map fun a ↦ Real.log (‖z - a‖ ^ 2 + C) - 2 * Real.log ‖z‖).sum) (cocompact ℂ) (𝓝 0) := by
    induction D using Multiset.induction_on with
    | empty => simp
    | cons b D ih =>
      simpa using (tendsto_log_norm_sub_sq_add_sub hC b).add ih
  have h := hsum.const_mul (-(1 / 2 : ℝ))
  rw [mul_zero] at h
  refine h.congr fun z ↦ ?_
  rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul]
  ring

/-! ### The weights $`\frac{C}{\|z - a\|^2 + C}` -/

/-- The weights $`\frac{C}{\|z - a\|^2 + C}` lie in $`[0, 1]`. -/
private theorem mem_Icc_of_mem_map_div_norm_sub_sq_add {C : ℝ} (hC : 0 < C) (D : Multiset ℂ)
    (z : ℂ) : ∀ s ∈ D.map fun a ↦ C / (‖z - a‖ ^ 2 + C), s ∈ Set.Icc 0 1 := by
  intro s hs
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hs
  exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith [sq_nonneg ‖z - a‖]) (by positivity)⟩

/-- $`\prod (1 - \frac{C}{\|z - a\|^2 + C}) = \prod \frac{\|z - a\|^2}{\|z - a\|^2 + C}`. -/
private theorem prod_map_one_sub_div_norm_sub_sq_add {C : ℝ} (hC : 0 < C) (D : Multiset ℂ)
    (z : ℂ) :
    ((D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).map fun t ↦ 1 - t).prod =
      (D.map fun a ↦ ‖z - a‖ ^ 2 / (‖z - a‖ ^ 2 + C)).prod := by
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  have : 0 < ‖z - a‖ ^ 2 + C := by positivity
  simp only [Function.comp_apply]
  field_simp
  ring

/-! ### The comparison theorem for the scalar equation -/

/-- *The comparison step at one point.* Let $`C > 16 m`, where $`m` is the cardinality of {lean}`D`.
If {lean}`U` lies below the comparison value $`-\frac{1}{2} \sum_{a \in D} \log(\|z - a\|^2 + C)`,
then the right-hand side of the scalar equation at {lean}`U` is smaller than the Laplacian
$`-\frac{1}{2} \sum_{a \in D} \frac{4 C}{(\|z - a\|^2 + C)^2}` of the comparison function. -/
private theorem rhs_lt_neg_half_mul_sum {D : Multiset ℂ} {C : ℝ}
    (hC : 16 * (Multiset.card D : ℝ) < C) {z : ℂ} {U : ℝ}
    (hU : U < -(1 / 2) * (D.map fun a ↦ Real.log (‖z - a‖ ^ 2 + C)).sum) :
    (Real.exp (2 * U) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8 <
      -(1 / 2) * (D.map fun a ↦ 4 * C / (‖z - a‖ ^ 2 + C) ^ 2).sum := by
  have hC₀ : 0 < C := lt_of_le_of_lt (by positivity) hC
  -- The weights `tₐ = C / (‖z - a‖² + C) ∈ [0, 1]`.
  have h01 := mem_Icc_of_mem_map_div_norm_sub_sq_add hC₀ D z
  have hP₀ := Multiset.prod_map_nonneg (f := fun t : ℝ ↦ 1 - t) fun t ht ↦
    sub_nonneg.2 (h01 t ht).2
  have hP₁ : ((D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).map fun t ↦ 1 - t).prod ≤ 1 :=
    Multiset.prod_map_le_one₀ (fun t ht ↦ sub_nonneg.2 (h01 t ht).2)
      fun t ht ↦ sub_le_self _ (h01 t ht).1
  have hS := Multiset.sum_map_sq_le_card_mul_one_sub_prod_map_one_sub (fun t ht ↦ (h01 t ht).1)
    fun t ht ↦ (h01 t ht).2
  rw [Multiset.card_map] at hS
  -- In these weights the Laplacian is `-(2 / C) ∑ tₐ²` and `exp (2 v) |f|² = ∏ (1 - tₐ)`.
  have hsum : (D.map fun a ↦ 4 * C / (‖z - a‖ ^ 2 + C) ^ 2).sum =
      4 / C * ((D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).map fun t ↦ t ^ 2).sum := by
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp only [Function.comp_apply]
    field_simp
  have hprod : Real.exp (2 * (-(1 / 2) * (D.map fun a ↦ Real.log (‖z - a‖ ^ 2 + C)).sum)) *
      ‖(D.map fun a ↦ z - a).prod‖ ^ 2 =
        ((D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).map fun t ↦ 1 - t).prod := by
    rw [show ∀ y : ℝ, 2 * (-(1 / 2) * y) = -y from fun y ↦ by ring,
      exp_neg_sum_log_mul_norm_prod_sq hC₀ D z, prod_map_one_sub_div_norm_sub_sq_add hC₀ D z]
  rw [hsum]
  set P := ((D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).map fun t ↦ 1 - t).prod
  set S := ((D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).map fun t ↦ t ^ 2).sum
  rcases eq_or_ne ‖(D.map fun a ↦ z - a).prod‖ 0 with h0 | h0
  · -- Where `f` vanishes the left side is `-1 / 8`, while `-(2 / C) ∑ tₐ² ≥ -2 m / C > -1 / 8`.
    rw [h0]
    have : 4 / C * S ≤ 4 / C * Multiset.card D := by gcongr; nlinarith
    have h16 : 4 / C * Multiset.card D < 1 / 4 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC₀]; linarith
    norm_num
    linarith
  · -- Elsewhere the left side is below `(∏ (1 - tₐ) - 1) / 8 ≤ -(2 / C) ∑ tₐ²`.
    have hexp : Real.exp (2 * U) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 < P := by
      rw [← hprod]
      exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith))
        (pow_pos (lt_of_le_of_ne (norm_nonneg _) h0.symm) 2)
    have : 4 / C * S ≤ (1 - P) / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hC₀]; nlinarith
    linarith

/-- *Lower bound for solutions of the regularized scalar equation.* Let {lean}`D` be a multiset of
$`m` points, $`f(z) = \prod_{a \in D} (z - a)`, and let {lean}`u` be a $`C^2` solution of
$`\Delta u = (\exp(2u) |f|^2 - 1) / 8` with $`u + m \log |z| \to 0` at infinity. Then for every
$`C > 16 m`,

$`\prod_{a \in D} \frac{\|z - a\|^2}{\|z - a\|^2 + C} \le \exp(2u(z)) |f(z)|^2`. -/
theorem prod_div_le_exp_two_mul_mul_norm_prod_sq {D : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ z, Δ u z = (Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    {C : ℝ} (hC : 16 * (Multiset.card D : ℝ) < C) (z : ℂ) :
    (D.map fun a ↦ ‖z - a‖ ^ 2 / (‖z - a‖ ^ 2 + C)).prod ≤
      Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 := by
  have hC₀ : 0 < C := lt_of_le_of_lt (by positivity) hC
  set F : ℂ → ℝ := fun w ↦ (D.map fun a ↦ Real.log (‖w - a‖ ^ 2 + C)).sum with hF
  obtain ⟨hFd, hFΔ⟩ := contDiff_sum_log_and_laplacian hC₀ D
  set v : ℂ → ℝ := (-(1 / 2) : ℝ) • F with hv
  have hvz (w : ℂ) : v w = -(1 / 2) * F w := by simp only [hv, Pi.smul_apply, smul_eq_mul]
  -- It suffices to show that the comparison function `v` lies below `u`.
  suffices hle : ∀ w, v w ≤ u w by
    calc _ = Real.exp (2 * v z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 := by
          rw [hvz, show 2 * (-(1 / 2) * F z) = -F z by ring]
          exact (exp_neg_sum_log_mul_norm_prod_sq hC₀ D z).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hle z])) (sq_nonneg _)
  have hvd : ContDiff ℝ 2 v := hFd.const_smul (-(1 / 2) : ℝ)
  -- `v - u` tends to zero at infinity and is subharmonic where positive, so it is nonpositive.
  have hglim : Tendsto (v - u) (cocompact ℂ) (𝓝 0) := by
    have h := (tendsto_neg_half_mul_sum_log_add_card_mul_log hC₀ D).sub hbc
    rw [sub_zero] at h
    refine h.congr fun w ↦ ?_
    simp only [Pi.sub_apply, hvz, hF]
    ring
  refine fun w ↦ sub_nonpos.1 <| nonpos_of_tendsto_cocompact_of_laplacian_nonneg (f := v - u)
    (hvd.sub hu) (fun y hy ↦ ?_) hglim w
  -- Where `u < v`, the comparison step gives `Δu < Δv`.
  rw [hvd.contDiffAt.laplacian_sub hu.contDiffAt, hv, laplacian_smul _ hFd.contDiffAt,
    smul_eq_mul, hFΔ, hΔ]
  have := rhs_lt_neg_half_mul_sum hC (z := y) ((sub_pos.1 hy).trans_eq (hvz y))
  linarith

/-! ### Plane vortices -/

/-- *Lower bound for the modulus of a plane vortex.* Let {lean}`x` be a smooth plane vortex with the
degree-{lean}`m` end framing and zero divisor {lean}`D`. Then for every $`C > 16 m` and every
{lean}`z`,

$`\prod_{a \in D} \frac{\|z - a\|^2}{\|z - a\|^2 + C} \le |\alpha(z)|^2`. -/
theorem prod_div_le_normSq {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z)
    {C : ℝ} (hC : 16 * (m : ℝ) < C) (z : ℂ) :
    (D.map fun a ↦ ‖z - a‖ ^ 2 / (‖z - a‖ ^ 2 + C)).prod ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
  obtain ⟨u, hu, hΔ, hbc, g, hg⟩ := exists_framedGaugeGroup_smul_amplitudeField_eq hx hsol hframe hD
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  subst hm
  rw [← sq_norm_sectionValue, ← exp_mul_norm_eq_norm_sectionValue hg z, mul_pow, sq (Real.exp _),
    ← Real.exp_add, ← two_mul]
  exact prod_div_le_exp_two_mul_mul_norm_prod_sq (hu.of_le (by simp)) hΔ hbc hC z

/-- *Polynomial decay of the modulus defect.* For a smooth plane vortex with the degree-{lean}`m`
end framing and zero divisor {lean}`D`, and every $`C > 16 m`,

$`1 - |\alpha(z)|^2 \le \sum_{a \in D} \frac{C}{\|z - a\|^2 + C}`. -/
theorem one_sub_normSq_le_sum {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z)
    {C : ℝ} (hC : 16 * (m : ℝ) < C) (z : ℂ) :
    1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ (D.map fun a ↦ C / (‖z - a‖ ^ 2 + C)).sum := by
  have hC₀ : 0 < C := lt_of_le_of_lt (by positivity) hC
  have hlow := prod_div_le_normSq hx hsol hframe hD hC z
  have h01 := mem_Icc_of_mem_map_div_norm_sub_sq_add hC₀ D z
  have h := Multiset.one_sub_prod_map_one_sub_le_sum (fun t ht ↦ (h01 t ht).1)
    fun t ht ↦ (h01 t ht).2
  rw [prod_map_one_sub_div_norm_sub_sq_add hC₀ D z] at h
  linarith

/-- *Localization of small moduli near the zeros.* For a smooth plane vortex with the
degree-{lean}`m` end framing and zero divisor {lean}`D`, every $`C > 16 m` and every $`\theta < 1`,
a point where $`|\alpha(z)|^2 \le \theta` lies near a zero: $`(1 - \theta) \|z - a\|^2 < m C` for
some $`a \in D`. -/
theorem exists_mem_mul_norm_sub_sq_lt {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z)
    {C : ℝ} (hC : 16 * (m : ℝ) < C) {θ : ℝ} (hθ : θ < 1) {z : ℂ}
    (hz : 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ θ) :
    ∃ a ∈ D, (1 - θ) * ‖z - a‖ ^ 2 < m * C := by
  have hC₀ : 0 < C := lt_of_le_of_lt (by positivity) hC
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  have h := one_sub_normSq_le_sum hx hsol hframe hD hC z
  by_contra! hfar
  -- Every term of the sum is at most `(1 - θ) C / (m C + (1 - θ) C)`.
  have hterm : ∀ a ∈ D, C / (‖z - a‖ ^ 2 + C) ≤ (1 - θ) * C / (m * C + (1 - θ) * C) := by
    intro a ha
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hfar a ha]
  have hsum := Multiset.sum_map_le_sum_map _ _ hterm
  rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hm] at hsum
  have : (m : ℝ) * ((1 - θ) * C / (m * C + (1 - θ) * C)) < 1 - θ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.2 hθ) hC₀]
  linarith

/-! ### Uniform exponential decay -/

/-- *The modulus near one away from the zeros.* Let $`0 < \delta` and $`C > 16 m`. For a smooth
plane vortex with the degree-{lean}`m` end framing and zero divisor {lean}`D`,
$`|\alpha(z)|^2 > 1 - \delta` at every point {lean}`z` at distance at least $`\sqrt{m C / \delta}`
from every zero. The distance depends only on {lean}`m`, {lean}`C` and {lean}`δ`, so the bound is
uniform over all vortices and all divisors of degree {lean}`m`. -/
theorem one_sub_lt_normSq_of_forall_le_norm_sub {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z) {C δ : ℝ}
    (hC : 16 * (m : ℝ) < C) (hδ : 0 < δ) {z : ℂ}
    (hz : ∀ a ∈ D, Real.sqrt (m * C / δ) ≤ ‖z - a‖) :
    1 - δ < 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
  have hC₀ : 0 < C := lt_of_le_of_lt (by positivity) hC
  have hL : Real.sqrt (m * C / δ) ^ 2 = m * C / δ := Real.sq_sqrt (by positivity)
  -- Otherwise the localization lemma puts a zero within distance `√(m C / δ)` of `z`.
  by_contra! h
  obtain ⟨a, ha, hlt⟩ := exists_mem_mul_norm_sub_sq_lt hx hsol hframe hD hC
    (by linarith : 1 - δ < 1) h
  have hsq : m * C / δ ≤ ‖z - a‖ ^ 2 := hL ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz a ha) 2
  have hcancel : δ * (m * C / δ) = m * C := by field_simp
  rw [sub_sub_cancel] at hlt
  nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]

/-- *Uniform exponential decay of plane vortices away from their zeros.* For every degree {lean}`m`
and rate $`0 \le c < 1 / 2` there is a constant $`K \ge 0` such that every smooth plane vortex with
the degree-{lean}`m` end framing and zero divisor $`D` satisfies

$`1 - |\alpha(z)|^2 \le K \exp(-c \rho)`

at every point $`z` whose distance to every zero is at least $`\rho`. The constant depends only on
{lean}`m` and {lean}`c`, not on the vortex or on the position of its zeros. -/
theorem exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub (m : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, 0 ≤ K ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ z ρ, (∀ a ∈ D, ρ ≤ ‖z - a‖) →
        1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ K * Real.exp (-(c * ρ)) := by
  -- At distance `L` from the zeros, `|α|² ≥ 4 b²` for the intermediate rate `b`, `c < b < 1 / 2`.
  set b : ℝ := (2 * c + 1) / 4
  have hcb : c < b := by simp only [b]; linarith
  have hb4 : 4 * b ^ 2 < 1 := by simp only [b]; nlinarith
  set C : ℝ := 16 * m + 1
  set L : ℝ := Real.sqrt (m * C / (1 - 4 * b ^ 2))
  set A : ℝ := 2 * b / (b ^ 2 - c ^ 2)
  have hA : 0 ≤ A :=
    div_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hc₀ hcb.le 2))
  set M : ℝ := 2 * -Real.log (4 * b ^ 2)
  refine ⟨max 1 M * Real.exp (c * (L + A)), by positivity,
    fun x D hx hsol hframe hD z ρ hρ ↦ ?_⟩
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hp : ContDiff ℝ 2 fun w ↦ x w 2 := (hxi 2).of_le (by simp)
  have hq : ContDiff ℝ 2 fun w ↦ x w 3 := (hxi 3).of_le (by simp)
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  rw [mul_assoc, ← exp_neg_mul_sub, ← sub_sub]
  by_cases hρL : ρ ≤ L
  · -- Near the zeros, `1 - |α|² ≤ 1 ≤ exp (-c (ρ - L - A))`.
    have hexp : 1 ≤ Real.exp (-(c * (ρ - L - A))) := Real.one_le_exp (by nlinarith)
    calc 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ 1 := by nlinarith
      _ ≤ max 1 M * Real.exp (-(c * (ρ - L - A))) :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) hexp
  · -- Otherwise the closed disc of radius `ρ - L` about `z` stays at distance `L` from the zeros,
    -- so `|α|² ≥ 4 b²` there, and the interior decay estimate applies.
    rw [not_le] at hρL
    have hball : ∀ w ∈ closedBall z (ρ - L), 4 * b ^ 2 ≤ 4 * (x w 2 ^ 2 + x w 3 ^ 2) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have := one_sub_lt_normSq_of_forall_le_norm_sub hx hsol hframe hD (C := C)
        (lt_add_one _) (sub_pos.2 hb4) (z := w) fun a ha ↦ by
          have := norm_sub_le_norm_sub_add_norm_sub z w a
          rw [norm_sub_rev z w] at this
          linarith [hρ a ha]
      linarith
    have h := one_sub_normSq_le_mul_exp_of_forall_le_normSq hp hq hsol hlim hc₀ hcb
      (sub_nonneg.2 hρL.le) hball
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (Real.exp_pos _).le)

/-- *Uniform exponential decay of the curvature of plane vortices away from their zeros.* For every
degree {lean}`m` and rate $`0 \le c < 1 / 2` there is a constant $`K \ge 0` such that every smooth
plane vortex with the degree-{lean}`m` end framing and zero divisor $`D` has curvature coefficient
$`\partial_1 b_2 - \partial_2 b_1` at most $`K \exp(-c \rho)` in absolute value at every point whose
distance to every zero is at least $`\rho`. -/
theorem exists_abs_curvature_le_mul_exp_of_forall_le_norm_sub (m : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, 0 ≤ K ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ z ρ, (∀ a ∈ D, ρ ≤ ‖z - a‖) →
        |fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I| ≤
          K * Real.exp (-(c * ρ)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m hc₀ hc
  refine ⟨K / 8, by positivity, fun x D hx hsol hframe hD z ρ hρ ↦ ?_⟩
  have h₁ :=
    normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe z
  rw [curvature_eq_of_equation_eq_zero (hsol z), abs_neg, abs_of_nonneg (by linarith)]
  linarith [hK x D hx hsol hframe hD z ρ hρ]

/-- *Uniform exponential decay of plane vortices over a compact window of divisors.* For every
degree {lean}`m`, radius {lean}`R₀` and rate $`c < 1 / 2` there is a constant $`K` such that every
smooth plane vortex with the degree-{lean}`m` end framing whose zeros lie in the closed disc of
radius {lean}`R₀` satisfies $`1 - |\alpha(z)|^2 \le K \exp(-c |z|)` for every $`z`. -/
theorem exists_one_sub_normSq_le_mul_exp_of_forall_mem_norm_le (m : ℕ) (R₀ : ℝ) {c : ℝ}
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ a ∈ D, ‖a‖ ≤ R₀) →
      ∀ z, 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ K * Real.exp (-(c * ‖z‖)) := by
  -- Every zero is at distance at least `‖z‖ - R₀` from `z`.
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (le_max_right c 0) (max_lt hc (by norm_num))
  refine ⟨K * Real.exp (max c 0 * R₀), fun x D hx hsol hframe hD hD₀ z ↦ ?_⟩
  refine (hK x D hx hsol hframe hD z (‖z‖ - R₀) fun a ha ↦ by
    linarith [norm_sub_norm_le z a, hD₀ a ha]).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK₀
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg z)]

/-- *A common vacuum radius over a window of divisors.* For every degree {lean}`m`, radius
{lean}`R₀` and threshold $`\theta < 1` there is a radius $`R` such that every smooth plane vortex
with the degree-{lean}`m` end framing whose zeros lie in the closed disc of radius {lean}`R₀`
satisfies $`\theta < |\alpha(z)|^2` for every $`z` with $`\|z\| > R`. -/
theorem exists_forall_lt_normSq_of_forall_mem_norm_le (m : ℕ) (R₀ : ℝ) {θ : ℝ} (hθ : θ < 1) :
    ∃ R, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ a ∈ D, ‖a‖ ≤ R₀) →
      ∀ z, R < ‖z‖ → θ < 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
  -- Every zero is at distance more than `R - R₀` from `z`.
  refine ⟨R₀ + √(m * (16 * m + 1) / (1 - θ)), fun x D hx hsol hframe hD hD₀ z hz ↦ ?_⟩
  have h := one_sub_lt_normSq_of_forall_le_norm_sub hx hsol hframe hD
    (by linarith : 16 * (m : ℝ) < 16 * m + 1) (sub_pos.2 hθ) (z := z) fun a ha ↦ by
      linarith [norm_sub_norm_le z a, hD₀ a ha]
  rwa [sub_sub_cancel] at h

end TauCeti.Vortex
