/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.RadialCoefficient
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.Sobolev.Wkp.NormRpow
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.Average
import scripts.DocRoles

set_option doc.verso true

/-!
# $`W^{2,p}` regularity fails for a discontinuous coefficient

For $`b \ge 0` let {forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b` be the coefficient field on
$`\mathbb{R}^n`

$`a(x) = I + b \hat{x} \hat{x}^T`, where $`\hat{x} = x / \|x\|`,

whose eigenvalue in the radial direction $`\hat{x}` is $`1 + b` and in the directions orthogonal to
$`x` is $`1`. It is measurable, symmetric and uniformly elliptic with constants $`1` and $`1 + b`
({name}`TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`), and for $`n \ge 2` and $`b \ne 0` it
has no limit at the origin ({name}`TauCeti.PDE.not_exists_tendsto_radialCoefficient`). Its diagonal
entries do not even have vanishing mean oscillation
({forward}`TauCeti.PDE.not_memVMO_radialCoefficient_apply_self`): every ball $`B(0, r)` contains a
ball of radius $`r / 8` on which the entry stays $`|b| / 10` away from its average over $`B(0, r)`,
so the mean oscillation over $`B(0, r)` is at least $`|b| / (10 \cdot 8^n)`, however small $`r` is.
In the plane it is $`1 + b` times Meyers' coefficient field $`\operatorname{meyersCoefficient}(\mu)`
with $`\mu^2 = 1 / (1 + b)`, the corresponding counterexample for divergence-form equations. Away
from the origin the power $`u(x) = \|x\|^{\gamma}` satisfies

$`\sum_{i,j} a_{ij} \partial_i \partial_j u = \gamma (n + \gamma - 2 + b (\gamma - 1)) \|x\|^{\gamma - 2}`,

because the Hessian of $`u` is $`\gamma \|x\|^{\gamma - 2}` on the directions orthogonal to $`x` and
$`\gamma (\gamma - 1) \|x\|^{\gamma - 2}` on $`x`. For $`n \ge 2`, $`0 < \gamma < 1` and
$`b = (n + \gamma - 2) / (1 - \gamma) > 0` the right side vanishes, so $`u` solves the homogeneous
non-divergence equation almost everywhere, with its weak Hessian. On a bounded open set containing
the origin, $`u` lies in $`W^{2,p}` exactly for $`p < n / (2 - \gamma)`, an exponent strictly
between $`n / 2` and $`n` ({name}`TauCeti.exists_wkp_two_value_ae_eq_norm_rpow_iff`), so $`u` is a
$`W^{2,p}` strong solution exactly for these $`p`
({forward}`TauCeti.PDE.exists_wkp_two_value_ae_eq_norm_rpow_and_sum_radialCoefficient_eq_zero_iff`).

So for coefficients that are bounded, measurable and uniformly elliptic but discontinuous, a
$`W^{2,p_0}` strong solution of $`\sum_{i,j} a_{ij} \partial_i \partial_j u = 0` with $`p_0 < n`
need not lie in $`W^{2,p}` for any $`p > p_0` with $`p > n / 2`, not even for $`p = n`: the interior
$`W^{2,p}` regularity of strong solutions needs a regularity hypothesis on the coefficients, such as
continuity, under which the interior estimate of
{module -checked}`TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Basic` holds, or
vanishing mean oscillation. The ellipticity ratio $`1 + b` of the counterexample tends to infinity
as $`n / (2 - \gamma)` approaches $`n`.

The counterexample refutes regularity, not the a priori estimate
$`\|D^2u\|_{L^p} \le C_0 \left(\left\|\sum_{i,j} a_{ij} \partial_i \partial_j u\right\|_{L^p} + \cdots\right)`
for functions already in $`W^{2,p}`. Its smooth approximants
$`u_{\varepsilon}(x) = (\|x\|^2 + \varepsilon^2)^{\gamma / 2}`, $`\varepsilon > 0`, satisfy

$`\sum_{i,j} a_{ij} \partial_i \partial_j u_{\varepsilon} = \gamma (n + b) \varepsilon^2 (\|x\|^2 + \varepsilon^2)^{\gamma / 2 - 2}`

away from the origin
({forward}`TauCeti.PDE.sum_radialCoefficient_mul_iteratedFDeriv_two_norm_sq_add_sq_rpow`), which
tends to $`0` pointwise as $`\varepsilon \to 0`. Yet for $`p > n / (2 - \gamma)` the $`L^p` norms on
$`B(0, r)` of this function and of $`D^2u_{\varepsilon}` are both comparable to
$`\varepsilon^{\gamma - 2 + n / p}` for $`0 < \varepsilon \le r`, with constants independent of
$`\varepsilon` and $`r`
({forward}`TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_and_eLpNorm_sum_radialCoefficient_mem_Icc`):
the two sides of the estimate blow up together. The reason is scaling:
$`u_{\varepsilon}(x) = \varepsilon^{\gamma} u_1(\varepsilon^{-1} x)`, and the coefficient field is
invariant under dilations, so both functions are $`\varepsilon^{\gamma - 2}` times a dilate by
$`\varepsilon` of a fixed profile, which lies in $`L^p(\mathbb{R}^n)` since $`(2 - \gamma) p > n`.

## Main declarations

* {forward}`TauCeti.PDE.not_memVMO_radialCoefficient_apply_self`: for $`n \ge 2` and $`b \ne 0`, the
  diagonal entries of the radial coefficient are not in VMO.
* {forward}`TauCeti.PDE.ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq`: the non-divergence
  operator applied to an element of $`W^{2,p}` equal to $`\|x\|^{\gamma}`, with its weak Hessian.
* {forward}`TauCeti.PDE.ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_zero`: for
  $`b = (n + \gamma - 2) / (1 - \gamma)` it vanishes.
* {forward}`TauCeti.PDE.exists_exponent_neg_lt_sub_two_mul_of_lt`: for $`p < n` there is
  $`0 < \gamma < 1` with $`p < n / (2 - \gamma)`, so that $`\|x\|^{\gamma}` lies in $`W^{2,p}` on
  bounded sets.
* {forward}`TauCeti.PDE.exists_radialCoefficient_not_exists_wkp`: for $`1 \le p_0 < p < \infty` with
  $`p_0 < n` and $`n / 2 < p`, some such coefficient field has a $`W^{2,p_0}` strong solution of the
  homogeneous equation on every bounded open set containing the origin that is not in $`W^{2,p}`
  there.
* {forward}`TauCeti.PDE.exists_wkp_two_value_ae_eq_norm_rpow_and_sum_radialCoefficient_eq_zero_iff`:
  for $`\gamma \ne 0` with $`2 - n < \gamma < 1` and $`b = (n + \gamma - 2) / (1 - \gamma)`, the
  function $`\|x\|^{\gamma}` is a $`W^{2,p}` strong solution exactly for $`p < n / (2 - \gamma)`.
* {forward}`TauCeti.PDE.sum_radialCoefficient_mul_iteratedFDeriv_two_norm_sq_add_sq_rpow`: the
  non-divergence operator of the radial coefficient on the smooth approximants
  $`(\|x\|^2 + \varepsilon^2)^{\gamma / 2}`.
* {forward}`TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_and_eLpNorm_sum_radialCoefficient_mem_Icc`:
  on the smooth approximants, the $`L^p` norms of the Hessian and of the operator are both
  comparable to $`\varepsilon^{\gamma - 2 + n / p}` for $`p > n / (2 - \gamma)`.

## References

* D. Gilbarg and J. Serrin, *On isolated singularities of solutions of second order elliptic
  differential equations*, J. Analyse Math. 4 (1955/56), 309–340, for the coefficient field
  $`\delta_{ij} + b x_i x_j / \|x\|^2` and its power solutions.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Chapter 9, for the $`W^{2,p}` theory of strong solutions.
* F. Chiarenza, M. Frasca, P. Longo, *Interior $`W^{2,p}` estimates for non divergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. 40 (1991), 149–168, for the theory
  with coefficients of vanishing mean oscillation.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Module
open scoped InnerProductSpace ENNReal Topology Matrix

namespace TauCeti

namespace PDE

variable {n : ℕ} {b γ : ℝ}

/-! ### The coefficient does not have vanishing mean oscillation -/

/-- For every constant {lean}`m` and $`r > 0`, the ball $`B(0, r)` in dimension $`n \ge 2` contains
a ball of radius $`r / 8` on which $`x_i^2 / \|x\|^2` stays at distance at least $`1 / 10` from
{lean}`m`: around $`(r / 2) e_i` it is at least $`9 / 25`, and around $`(r / 2) e_j`, $`j \ne i`, at
most $`1 / 9`. -/
private theorem exists_ball_le_abs_sq_div_norm_sq_sub (hn : 2 ≤ n) (i : Fin n) (m : ℝ) {r : ℝ}
    (hr : 0 < r) : ∃ z : EuclideanSpace ℝ (Fin n), ball z (r / 8) ⊆ ball 0 r ∧
      ∀ y ∈ ball z (r / 8), 1 / 10 ≤ |y i ^ 2 / ‖y‖ ^ 2 - m| := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hji⟩ := exists_ne i
  set c : Fin n → EuclideanSpace ℝ (Fin n) := fun k => (r / 2) • EuclideanSpace.single k 1
  have hc : ∀ k, ‖c k‖ = r / 2 := fun k => by
    simp [c, norm_smul, abs_of_pos hr]
  have hnorm : ∀ k, ∀ y ∈ ball (c k) (r / 8), 3 * r / 8 < ‖y‖ ∧ ‖y‖ < 5 * r / 8 :=
    fun k y hy => by
      have hy' := mem_ball_iff_norm.1 hy
      constructor
      · linarith [norm_sub_norm_le (c k) y, norm_sub_rev (c k) y, hc k]
      · linarith [norm_le_insert' y (c k), hc k]
  have hcoord : ∀ k, ∀ y ∈ ball (c k) (r / 8), |y i - (if i = k then r / 2 else 0)| < r / 8 :=
    fun k y hy => by
      have := (PiLp.norm_apply_le (y - c k) i).trans_lt (mem_ball_iff_norm.1 hy)
      simpa [c, PiLp.single_apply, Real.norm_eq_abs, apply_ite] using this
  have hsub : ∀ k, ball (c k) (r / 8) ⊆ ball 0 r :=
    fun k y hy => mem_ball_zero_iff.2 (by linarith [(hnorm k y hy).2])
  rcases le_or_gt m (1 / 4) with hm | hm
  · refine ⟨c i, hsub i, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hnorm i y hy
    have hyi := (abs_lt.1 (hcoord i y hy)).1
    simp only [↓reduceIte] at hyi
    have hq : 9 / 25 ≤ y i ^ 2 / ‖y‖ ^ 2 := by
      rw [le_div_iff₀ (by nlinarith)]
      nlinarith [mul_self_lt_mul_self (norm_nonneg y) h2,
        mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 3 * r / 8) (by linarith : 3 * r / 8 < y i)]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · refine ⟨c j, hsub j, fun y hy => ?_⟩
    have h1 := (hnorm j y hy).1
    have hyi := abs_lt.1 (hcoord j y hy)
    simp only [hji.symm, ↓reduceIte, sub_zero] at hyi
    have hq : y i ^ 2 / ‖y‖ ^ 2 ≤ 1 / 9 := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [sq_lt_sq' hyi.1 hyi.2,
        mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 3 * r / 8) h1]
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- *The radial coefficient is not in VMO.* For $`n \ge 2` and $`b \ne 0`, each diagonal entry
$`\alpha + b x_i^2 / \|x\|^2` of {lean}`TauCeti.PDE.radialCoefficient α b` does not have vanishing
mean oscillation: its mean oscillation over every ball $`B(0, r)` is at least
$`|b| / (10 \cdot 8^n)`. -/
theorem not_memVMO_radialCoefficient_apply_self {α : ℝ} (hn : 2 ≤ n) (hb : b ≠ 0) (i : Fin n) :
    ¬ MemVMO (fun x : EuclideanSpace ℝ (Fin n) => radialCoefficient α b x i i) volume := by
  intro h
  set δ := ENNReal.ofReal (|b| / 10 * (1 / 8) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)))
  have hδ : δ ≠ 0 := by
    simp only [δ, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := abs_pos.2 hb
    positivity
  obtain ⟨r, hr, hle⟩ := (memVMO_iff.1 h).2 (δ / 2) (ENNReal.half_pos hδ)
  set a := ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) r, radialCoefficient α b z i i
  obtain ⟨z, hsub, hz⟩ := exists_ball_le_abs_sq_div_norm_sq_sub hn i ((a - α) / b) hr
  -- On the small ball, `|a(y)ᵢᵢ - a| = |b| |yᵢ² / ‖y‖² - (a - α) / b| ≥ |b| / 10`.
  have hfar : ∀ y ∈ ball z (r / 8),
      ENNReal.ofReal (|b| / 10) ≤ ‖radialCoefficient α b y i i - a‖ₑ := fun y hy => by
    have heq : radialCoefficient α b y i i - a = b * (y i ^ 2 / ‖y‖ ^ 2 - (a - α) / b) := by
      rw [mul_sub, mul_div_cancel₀ _ hb]
      simp only [radialCoefficient_apply_apply, ↓reduceIte]
      ring
    rw [Real.eNorm_eq_ofReal_abs, heq, abs_mul]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hz y hy, abs_nonneg b])
  have hlow := mul_ofReal_div_pow_le_setLAverage_ball (μ := volume)
    (by positivity : (0 : ℝ) < r / 8) hsub hfar
  rw [← ENNReal.ofReal_mul (by positivity), show r / 8 / r = 1 / 8 by field_simp] at hlow
  exact (ENNReal.half_lt_self hδ ENNReal.ofReal_ne_top).not_ge
    (hlow.trans ((setLAverage_enorm_sub_setAverage_le_vmoModulus _ volume 0 le_rfl).trans hle))

/-! ### The norm power as a strong solution -/

/-- The double sum of the radial coefficient against a matrix of the form
$`A \delta_{ij} + B x_i x_j`. -/
private theorem sum_radialCoefficient_mul (x : EuclideanSpace ℝ (Fin n)) (A B : ℝ) :
    ∑ i, ∑ j, radialCoefficient 1 b x i j * (A * (if i = j then 1 else 0) + B * (x i * x j)) =
      n * A + (B + b / ‖x‖ ^ 2 * A) * ‖x‖ ^ 2 + b / ‖x‖ ^ 2 * B * (‖x‖ ^ 2) ^ 2 := by
  have hsq : ∑ i, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm
  simp only [radialCoefficient_apply_apply, add_mul, mul_add, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ i, b / ‖x‖ ^ 2 * (x i * x i) * A = b / ‖x‖ ^ 2 * A * ‖x‖ ^ 2 := by
    rw [← hsq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, B * (x i * x i) = B * ‖x‖ ^ 2 := by rw [← hsq, Finset.mul_sum]
  have h3 : ∑ i, ∑ j, b / ‖x‖ ^ 2 * (x i * x j) * (B * (x i * x j)) =
      b / ‖x‖ ^ 2 * B * (‖x‖ ^ 2) ^ 2 := by
    rw [← hsq, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]
  ring

/-- *The non-divergence operator of the radial coefficient on a norm power.* Let $`\gamma > 2 - n`
and let $`W \in W^{2,p}(\Omega)` be equal to $`\|x\|^{\gamma}`. Then, with its weak Hessian $`D^2W`,

$`\sum_{i,j} a_{ij}(x) \langle D^2W e_i, e_j \rangle = \gamma (n + \gamma - 2 + b (\gamma - 1)) \|x\|^{\gamma - 2}`

almost everywhere on {lean}`Ω`, for the radial coefficient
{forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b`. -/
theorem ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq (hγ : 2 - (n : ℝ) < γ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (W : Wkp volume Ω p 2)
    (hW : Wkp.value 2 W =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => ‖x‖ ^ γ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∑ i, ∑ j, radialCoefficient 1 b x i j *
        ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        γ * (n + γ - 2 + b * (γ - 1)) * ‖x‖ ^ (γ - 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- In dimension zero both sides vanish, since `γ > 2`.
    refine Eventually.of_forall fun x => ?_
    have hγ2 : γ - 2 ≠ 0 := by
      simp only [CharP.cast_eq_zero, sub_zero] at hγ
      linarith
    simp [Subsingleton.elim x 0, Real.zero_rpow hγ2]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hH := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_norm_rpow
    (by simpa only [finrank_euclideanSpace_fin] using hγ) W hW
  filter_upwards [hH, ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)))]
    with x hx hx0
  have : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx0)
  have h42 : ‖x‖ ^ (γ - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (γ - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 hx0)]
    congr 1
    ring
  -- The entries of `w ↦ A w + B ⟪x, w⟫ x` are `A δᵢⱼ + B xᵢ xⱼ`.
  have hentry : ∀ (A B : ℝ) (i j : Fin n),
      ⟪(A • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + B • (innerSL ℝ x).smulRight x)
        (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        A * (if i = j then 1 else 0) + B * (x i * x j) := by
    intro A B i j
    by_cases h : i = j
    · subst h
      simp [inner_add_left, EuclideanSpace.inner_single_right]
    · simp [inner_add_left, EuclideanSpace.inner_single_right, h, Ne.symm h]
  rw [hx]
  calc _ = ∑ i, ∑ j, radialCoefficient 1 b x i j * (γ * ‖x‖ ^ (γ - 2) * (if i = j then 1 else 0) +
        γ * (γ - 2) * ‖x‖ ^ (γ - 4) * (x i * x j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hentry]
    _ = _ := by
        rw [sum_radialCoefficient_mul, ← h42]
        field_simp
        ring

/-- For $`1 \le p_0 < p < \infty` with $`p_0 < n` and $`n / 2 < p` there is $`0 < \gamma < 1` with
$`p_0 < n / (2 - \gamma) \le p`, stated as $`(\gamma - 2) p_0 > -n \ge (\gamma - 2) p`. -/
private theorem exists_exponent_lt_of_lt {p₀ p : ℝ≥0∞} (hp : p ≠ ∞) (hp₀n : p₀ < n)
    (hpn : (n : ℝ≥0∞) / 2 < p) (hp₀p : p₀ < p) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ -(n : ℝ) < (γ - 2) * p₀.toReal ∧ (γ - 2) * p.toReal ≤ -n := by
  have hp₀top : p₀ ≠ ∞ := hp₀n.ne_top
  have hP₀n : p₀.toReal < n := by
    simpa using (ENNReal.toReal_lt_toReal hp₀top (ENNReal.natCast_ne_top n)).2 hp₀n
  have hn0 : (0 : ℝ) < n := ENNReal.toReal_nonneg.trans_lt hP₀n
  have hPn : (n : ℝ) / 2 < p.toReal := by
    simpa [ENNReal.toReal_div] using
      (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top n) two_ne_zero)
        hp).2 hpn
  have hP₀P : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀top hp).2 hp₀p
  -- The critical exponent `t = n / (2 - γ)` lies strictly between `max p₀ (n / 2)` and
  -- `min p n`.
  have hlt : max p₀.toReal (n / 2) < min p.toReal n :=
    max_lt (lt_min hP₀P hP₀n) (lt_min hPn (by linarith))
  set t : ℝ := (max p₀.toReal (n / 2) + min p.toReal n) / 2
  have ht₁ : max p₀.toReal (n / 2) < t := by simp only [t]; linarith
  have ht₂ : t < min p.toReal n := by simp only [t]; linarith
  have htn : n / 2 < t := (le_max_right _ _).trans_lt ht₁
  have htp₀ : p₀.toReal < t := (le_max_left _ _).trans_lt ht₁
  have htp : t < p.toReal := ht₂.trans_le (min_le_left _ _)
  have htn' : t < n := ht₂.trans_le (min_le_right _ _)
  have ht0 : 0 < t := by linarith
  have hγt : ∀ q : ℝ, (2 - n / t - 2) * q = -(n * (q / t)) := fun q => by
    field_simp
    ring
  refine ⟨2 - n / t, ?_, ?_, ?_, ?_⟩
  · have : (n : ℝ) / t < 2 := by rw [div_lt_iff₀ ht0]; linarith
    linarith
  · have : 1 < (n : ℝ) / t := by rw [lt_div_iff₀ ht0]; linarith
    linarith
  · rw [hγt, neg_lt_neg_iff]
    have : p₀.toReal / t < 1 := (div_lt_one ht0).2 htp₀
    nlinarith
  · rw [hγt, neg_le_neg_iff]
    have : 1 ≤ p.toReal / t := (one_le_div ht0).2 htp.le
    nlinarith

/-- For $`p < n` there is $`0 < \gamma < 1` with $`p < n / (2 - \gamma)`, stated as
$`-n < (\gamma - 2) p`: the condition under which $`\|x\|^{\gamma}` lies in $`W^{2,p}` on bounded
sets ({name}`TauCeti.exists_wkp_two_value_ae_eq_norm_rpow`). -/
theorem exists_exponent_neg_lt_sub_two_mul_of_lt {p : ℝ≥0∞} (hpn : p < n) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ -(n : ℝ) < (γ - 2) * p.toReal :=
  -- Take the upper exponent of `exists_exponent_lt_of_lt` to be `n` itself.
  (exists_exponent_lt_of_lt (ENNReal.natCast_ne_top n) hpn
    (ENNReal.half_lt_self (pos_of_gt hpn).ne' (ENNReal.natCast_ne_top n)) hpn).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- For $`2 - n < \gamma < 1` and $`b = (n + \gamma - 2) / (1 - \gamma)`, an element of $`W^{2,p}`
equal to $`\|x\|^{\gamma}` solves $`\sum_{i,j} a_{ij} \partial_i \partial_j u = 0` almost everywhere
with its weak Hessian, for {forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b`. -/
theorem ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_zero (hγ1 : γ < 1)
    (hγ : 2 - (n : ℝ) < γ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (W : Wkp volume Ω p 2)
    (hW : Wkp.value 2 W =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => ‖x‖ ^ γ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∑ i, ∑ j, radialCoefficient 1 ((n + γ - 2) / (1 - γ)) x i j *
        ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        0 := by
  filter_upwards [ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq hγ W hW] with x hx
  rw [hx]
  have : (1 : ℝ) - γ ≠ 0 := by linarith
  field_simp
  ring

/-- *$`W^{2,p}` regularity fails for discontinuous coefficients.* Let $`n \ge 2` and
$`1 \le p_0 < p < \infty` with $`p_0 < n` and $`n / 2 < p`. Then there are $`b > 0` and
$`0 < \gamma < 1` such that, for the coefficient field
{forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b`, uniformly elliptic with constants $`1` and
$`1 + b` ({name}`TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`) but discontinuous at the origin
({name}`TauCeti.PDE.not_exists_tendsto_radialCoefficient`), and for every bounded open
$`\Omega \subseteq \mathbb{R}^n` containing the origin, the function $`\|x\|^{\gamma}` lies in
$`W^{2,p_0}(\Omega)` and solves $`\sum_{i,j} a_{ij} \partial_i \partial_j u = 0` almost everywhere
on $`\Omega` with its weak Hessian, but does not lie in $`W^{2,p}(\Omega)`. -/
theorem exists_radialCoefficient_not_exists_wkp (hn : 2 ≤ n) {p₀ p : ℝ≥0∞} [Fact (1 ≤ p₀)]
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hp₀n : p₀ < n) (hpn : (n : ℝ≥0∞) / 2 < p) (hp₀p : p₀ < p) :
    ∃ b γ : ℝ, 0 < b ∧ 0 < γ ∧ γ < 1 ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))},
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
      (∃ W : Wkp volume Ω p₀ 2,
        Wkp.value 2 W =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          (fun x => ‖x‖ ^ γ) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ∑ i, ∑ j, radialCoefficient 1 b x i j * ⟪Wkp.iteratedGradient 1 W x
            (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) ∧
      ¬ ∃ W : Wkp volume Ω p 2,
        Wkp.value 2 W =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x => ‖x‖ ^ γ := by
  have hp₀top : p₀ ≠ ∞ := hp₀n.ne_top
  obtain ⟨γ, hγ0, hγ1, hγp₀, hγp⟩ := exists_exponent_lt_of_lt hp hp₀n hpn hp₀p
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(n + γ - 2) / (1 - γ), γ, div_pos (by linarith) (by linarith), hγ0, hγ1,
    fun {Ω} hb h0 => ⟨?_, ?_⟩⟩
  · obtain ⟨W, hW⟩ := exists_wkp_two_value_ae_eq_norm_rpow (μ := volume) (s := γ) hb hp₀top
      (by rwa [finrank_euclideanSpace_fin])
    exact ⟨W, hW,
      ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_zero hγ1 (by linarith) W hW⟩
  · rw [exists_wkp_two_value_ae_eq_norm_rpow_iff hb hp h0 hγ0.ne' (by
      rw [finrank_euclideanSpace_fin]
      linarith), finrank_euclideanSpace_fin, not_lt]
    exact hγp

/-- *The VMO hypothesis is load-bearing for $`W^{2,p}` regularity.* Let $`\gamma \ne 0` with
$`2 - n < \gamma < 1` (so $`n \ge 2`), and let {forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b`
with $`b = (n + \gamma - 2) / (1 - \gamma) > 0`: a symmetric, measurable coefficient field,
uniformly elliptic with constants $`1` and $`1 + b`
({name}`TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`) and not in VMO
({name}`TauCeti.PDE.not_memVMO_radialCoefficient_apply_self`). On a bounded open set {lean}`Ω`
containing the origin and for $`1 \le p < \infty`, the function $`\|x\|^{\gamma}` is a
$`W^{2,p}(\Omega)` strong solution of $`a^{ij} \partial_i \partial_j u = 0` exactly when
$`p < n / (2 - \gamma)`. For $`0 < \gamma`, since $`n / 2 < n / (2 - \gamma) < n`, it is a
continuous $`W^{2,p}` solution for some $`p > n / 2`, but not a $`W^{2,n}` solution. -/
theorem exists_wkp_two_value_ae_eq_norm_rpow_and_sum_radialCoefficient_eq_zero_iff
    (hγ0 : γ ≠ 0) (hγn : 2 - (n : ℝ) < γ) (hγ1 : γ < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (∃ W : Wkp volume Ω p 2,
      Wkp.value 2 W =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x => ‖x‖ ^ γ) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∑ i, ∑ j, radialCoefficient 1 ((n + γ - 2) / (1 - γ)) x i j *
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
            0) ↔
      p < ENNReal.ofReal (n / (2 - γ)) := by
  have key := exists_wkp_two_value_ae_eq_norm_rpow_iff (μ := volume) hb hp h0 hγ0
    (by rwa [finrank_euclideanSpace_fin])
  rw [finrank_euclideanSpace_fin] at key
  rw [ENNReal.lt_ofReal_iff_toReal_lt hp, lt_div_iff₀ (by linarith), ← neg_lt_neg_iff,
    show -(p.toReal * (2 - γ)) = (γ - 2) * p.toReal by ring, ← key]
  exact exists_congr fun W => and_iff_left_of_imp
    (ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_zero hγ1 hγn W)


/-! ### Smooth approximants -/

/-- An exponent with $`n < (2 - \gamma) p` is nonzero. -/
private theorem ne_zero_of_natCast_lt_mul_toReal {p : ℝ≥0∞} (hpγ : (n : ℝ) < (2 - γ) * p.toReal) :
    p ≠ 0 := by
  rintro rfl
  simp only [ENNReal.toReal_zero, mul_zero] at hpγ
  exact (Nat.cast_nonneg n).not_gt hpγ

/-- The function $`y \mapsto \gamma (K \|y\|^2 + n + b) (1 + \|y\|^2)^{\gamma / 2 - 2}`, with
$`K = n + \gamma - 2 + b (\gamma - 1)`, of which
$`\sum_{i,j} a_{ij} \partial_i \partial_j u_{\varepsilon}` is a dilate away from the origin.
-/
private def radialOperatorProfile (n : ℕ) (b γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  γ * ((n + γ - 2 + b * (γ - 1)) * ‖y‖ ^ 2 + (n + b)) * (1 + ‖y‖ ^ 2) ^ (γ / 2 - 2)

/-- Away from the origin,
$`\sum_{i,j} a_{ij}(x) \partial_i \partial_j u_{\varepsilon}(x) = \varepsilon^{\gamma - 2} F(\varepsilon^{-1} x)`
for the radial coefficient $`a` and $`F = \operatorname{radialOperatorProfile}(n, b, \gamma)`. -/
private theorem sum_radialCoefficient_mul_iteratedFDeriv_two_eq_smul {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, ∑ j, radialCoefficient 1 b x i j *
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (γ / 2)) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      ε ^ (γ - 2) * radialOperatorProfile n b γ (ε⁻¹ • x) := by
  have hρ : 0 < 1 + ‖ε⁻¹ • x‖ ^ 2 := by positivity
  have hsx : ‖ε⁻¹ • x‖ ^ 2 = ε⁻¹ ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow]
  -- The entries of the Hessian have the form `A δᵢⱼ + B xᵢ xⱼ`.
  have hentry : ∀ i j : Fin n,
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (γ / 2)) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        ε ^ (γ - 2) * γ * (1 + ‖ε⁻¹ • x‖ ^ 2) ^ (γ / 2 - 1) * (if i = j then 1 else 0) +
          ε ^ (γ - 2) * γ * (γ - 2) * (1 + ‖ε⁻¹ • x‖ ^ 2) ^ (γ / 2 - 2) * ε⁻¹ ^ 2 *
            (x i * x j) := by
    intro i j
    rw [iteratedFDeriv_norm_sq_add_sq_rpow_half hε, Nat.cast_ofNat, Pi.smul_apply, smul_apply,
      iteratedFDeriv_two_one_add_norm_sq_rpow_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.inner_single_right,
      inner_smul_left, PiLp.single_apply, one_mul, smul_eq_mul, RCLike.conj_to_real,
      @eq_comm _ j i]
    ring
  have : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hρ1 : (1 + ‖ε⁻¹ • x‖ ^ 2) ^ (γ / 2 - 1) =
      (1 + ‖ε⁻¹ • x‖ ^ 2) ^ (γ / 2 - 2) * (1 + ‖ε⁻¹ • x‖ ^ 2) := by
    rw [← Real.rpow_add_one hρ.ne']
    congr 1
    ring
  simp_rw [hentry]
  rw [sum_radialCoefficient_mul, radialOperatorProfile, hρ1, hsx]
  field_simp
  ring

/-- *The radial operator on the smooth approximants.* Let $`\varepsilon > 0` and
$`u_{\varepsilon}(x) = (\|x\|^2 + \varepsilon^2)^{\gamma / 2}`. Away from the origin, for the radial
coefficient {forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b`,

$`\sum_{i,j} a_{ij} \partial_i \partial_j u_{\varepsilon} = \gamma (K \|x\|^2 + (n + b) \varepsilon^2) (\|x\|^2 + \varepsilon^2)^{\gamma / 2 - 2}`,

where $`K = n + \gamma - 2 + b (\gamma - 1)`.

For $`b = (n + \gamma - 2) / (1 - \gamma)` the coefficient of $`\|x\|^2` vanishes, and the right
side is $`\gamma (n + b) \varepsilon^2 (\|x\|^2 + \varepsilon^2)^{\gamma / 2 - 2}`, which tends to
$`0` as $`\varepsilon \to 0` at every $`x \ne 0`. -/
theorem sum_radialCoefficient_mul_iteratedFDeriv_two_norm_sq_add_sq_rpow {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, ∑ j, radialCoefficient 1 b x i j *
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (γ / 2)) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      γ * ((n + γ - 2 + b * (γ - 1)) * ‖x‖ ^ 2 + (n + b) * ε ^ 2) *
        (‖x‖ ^ 2 + ε ^ 2) ^ (γ / 2 - 2) := by
  have hεpow : ε ^ (γ - 2) = ε ^ (2 * (γ / 2 - 2)) * ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hε]
    congr 1
    push_cast
    ring
  rw [sum_radialCoefficient_mul_iteratedFDeriv_two_eq_smul hε hx, radialOperatorProfile,
    norm_sq_add_sq_rpow_eq_rpow_mul_one_add_norm_smul_sq_rpow hε, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hε.le), hεpow]
  field_simp

/-- {lean}`radialOperatorProfile n b γ` is continuous, does not vanish at the origin for
$`\gamma \ne 0` and $`n + b \ne 0`, and lies in $`L^p(\mathbb{R}^n)` when $`n < (2 - \gamma) p`. -/
private theorem continuous_radialOperatorProfile_and_memLp
    [Nontrivial (EuclideanSpace ℝ (Fin n))] (hγ : γ ≠ 0) (hb : (n : ℝ) + b ≠ 0) {p : ℝ≥0∞}
    (hpγ : (n : ℝ) < (2 - γ) * p.toReal) :
    Continuous (radialOperatorProfile n b γ) ∧ radialOperatorProfile n b γ 0 ≠ 0 ∧
      MemLp (radialOperatorProfile n b γ) p volume := by
  set K := (n : ℝ) + γ - 2 + b * (γ - 1)
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) => 1 + ‖y‖ ^ 2 := by fun_prop
  have hF : Continuous (radialOperatorProfile n b γ) :=
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      γ * (K * ‖y‖ ^ 2 + (n + b))).mul (hc.rpow_const fun y => Or.inl (by positivity))
  refine ⟨hF, by simp [radialOperatorProfile, hγ, hb],
    memLp_of_norm_le_mul_rpow_neg_one_add_norm_sq (s := 2 - γ)
      (by rw [finrank_euclideanSpace_fin, mul_comm]; exact hpγ) hF.aestronglyMeasurable
      (C := |γ| * (|K| + |n + b|)) fun y => ?_⟩
  have hy : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hK : |K * ‖y‖ ^ 2 + (n + b)| ≤ (|K| + |n + b|) * (1 + ‖y‖ ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
    nlinarith [abs_nonneg K, abs_nonneg ((n : ℝ) + b), sq_nonneg ‖y‖]
  rw [radialOperatorProfile, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hy _), show -(2 - γ) / 2 = γ / 2 - 2 + 1 by ring,
    Real.rpow_add_one hy.ne']
  calc _ ≤ |γ| * ((|K| + |n + b|) * (1 + ‖y‖ ^ 2)) * (1 + ‖y‖ ^ 2) ^ (γ / 2 - 2) := by gcongr
    _ = _ := by ring

/-- *The $`W^{2,p}` estimate is not refuted by smooth approximants.* Let $`n \ge 1`,
$`\gamma \ne 0`, $`n + b \ne 0` and $`n < (2 - \gamma) p` (which forces $`0 < p < \infty`), and let
$`u_{\varepsilon}(x) = (\|x\|^2 + \varepsilon^2)^{\gamma / 2}` for $`\varepsilon > 0`. For the
radial coefficient {forward_lean}`a = TauCeti.PDE.radialCoefficient 1 b`, both
$`\|D^2u_{\varepsilon}\|_{L^p(B(0, r))}` and
$`\left\|\sum_{i,j} a_{ij} \partial_i \partial_j u_{\varepsilon}\right\|_{L^p(B(0, r))}` lie between
$`c \varepsilon^{\gamma - 2 + n / p}` and $`C \varepsilon^{\gamma - 2 + n / p}` for all
$`0 < \varepsilon \le r`, with constants $`c \ne 0` and $`C \ne \infty` independent of
$`\varepsilon` and $`r`.

For $`n \ge 2`, $`0 < \gamma < 1` and $`b = (n + \gamma - 2) / (1 - \gamma)`, so that
$`n + b = (n - 1) (2 - \gamma) / (1 - \gamma)` is positive, $`\|x\|^{\gamma}` solves
$`\sum_{i,j} a_{ij} \partial_i \partial_j u = 0` and is a $`W^{2,p}` strong solution only for
$`p < n / (2 - \gamma)`
({name}`TauCeti.PDE.exists_wkp_two_value_ae_eq_norm_rpow_and_sum_radialCoefficient_eq_zero_iff`).
Its smooth approximants $`u_{\varepsilon}` do not refute an a priori estimate
$`\|D^2u\|_{L^p(B(0, r))} \le C_0 \left(\left\|\sum_{i,j} a_{ij} \partial_i \partial_j u\right\|_{L^p(B(0, r))} + \cdots\right)`
for $`p > n / (2 - \gamma)`: although
$`\sum_{i,j} a_{ij} \partial_i \partial_j u_{\varepsilon} = \gamma (n + b) \varepsilon^2 (\|x\|^2 + \varepsilon^2)^{\gamma / 2 - 2}`
tends to $`0` at every $`x \ne 0`
({name}`TauCeti.PDE.sum_radialCoefficient_mul_iteratedFDeriv_two_norm_sq_add_sq_rpow`), its $`L^p`
norm and that of $`D^2u_{\varepsilon}` both grow like $`\varepsilon^{\gamma - 2 + n / p}` as
$`\varepsilon \to 0`. -/
theorem exists_eLpNorm_iteratedFDeriv_two_and_eLpNorm_sum_radialCoefficient_mem_Icc
    (hn : 1 ≤ n) (hγ : γ ≠ 0) (hb : (n : ℝ) + b ≠ 0) {p : ℝ≥0∞}
    (hpγ : (n : ℝ) < (2 - γ) * p.toReal) :
    ∃ c C : ℝ≥0∞, c ≠ 0 ∧ C ≠ ∞ ∧ ∀ ⦃ε r : ℝ⦄, 0 < ε → ε ≤ r →
      eLpNorm (iteratedFDeriv ℝ 2 fun y : EuclideanSpace ℝ (Fin n) =>
          (‖y‖ ^ 2 + ε ^ 2) ^ (γ / 2)) p (volume.restrict (ball 0 r)) ∈
        Icc (c * ENNReal.ofReal (ε ^ (γ - 2 + n / p.toReal)))
          (C * ENNReal.ofReal (ε ^ (γ - 2 + n / p.toReal))) ∧
      eLpNorm (fun x => ∑ i, ∑ j, radialCoefficient 1 b x i j *
          iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (γ / 2)) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
          p (volume.restrict (ball 0 r)) ∈
        Icc (c * ENNReal.ofReal (ε ^ (γ - 2 + n / p.toReal)))
          (C * ENNReal.ofReal (ε ^ (γ - 2 + n / p.toReal))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hp0 := ne_zero_of_natCast_lt_mul_toReal hpγ
  -- Both functions are dilates `ε ^ (γ - 2) G(ε⁻¹ ·)` of fixed profiles `G`: the Hessian of
  -- `u_1`, and `radialOperatorProfile n b γ`.
  have hH0 : iteratedFDeriv ℝ 2
      (fun y : EuclideanSpace ℝ (Fin n) => (1 + ‖y‖ ^ 2) ^ (γ / 2)) 0 ≠ 0 :=
    iteratedFDeriv_two_one_add_norm_sq_rpow_zero_ne_zero (div_ne_zero hγ two_ne_zero)
  have hpk : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < p.toReal * ((2 : ℕ) - 2 * (γ / 2)) := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, mul_comm]
    exact hpγ
  have hHp : MemLp (iteratedFDeriv ℝ 2
      fun y : EuclideanSpace ℝ (Fin n) => (1 + ‖y‖ ^ 2) ^ (γ / 2)) p volume :=
    memLp_iteratedFDeriv_one_add_norm_sq_rpow volume (γ / 2) 2 hpk
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ :=
    Measure.exists_eLpNorm_rpow_smul_comp_inv_smul_restrict_ball_mem_Icc
      ((contDiff_one_add_norm_sq_rpow (γ / 2) (n := 2)).continuous_iteratedFDeriv le_rfl) hH0
      hp0 hHp (γ - 2)
  obtain ⟨hF, hF0, hFp⟩ := continuous_radialOperatorProfile_and_memLp hγ hb hpγ
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ :=
    Measure.exists_eLpNorm_rpow_smul_comp_inv_smul_restrict_ball_mem_Icc hF hF0 hp0 hFp (γ - 2)
  simp only [finrank_euclideanSpace_fin] at h₁ h₂
  refine ⟨min c₁ c₂, max C₁ C₂, (lt_min hc₁.bot_lt hc₂.bot_lt).ne',
    (max_lt hC₁.lt_top hC₂.lt_top).ne, fun ε r hε hεr => ⟨?_, ?_⟩⟩
  · rw [iteratedFDeriv_norm_sq_add_sq_rpow_half hε, Nat.cast_ofNat]
    exact Icc_subset_Icc (by gcongr; exact min_le_left _ _) (by gcongr; exact le_max_left _ _)
      (h₁ hε hεr)
  · rw [eLpNorm_congr_ae (g := ε ^ (γ - 2) • fun x => radialOperatorProfile n b γ (ε⁻¹ • x))]
    · exact Icc_subset_Icc (by gcongr; exact min_le_right _ _)
        (by gcongr; exact le_max_right _ _) (h₂ hε hεr)
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)))]
        with x hx
      rw [sum_radialCoefficient_mul_iteratedFDeriv_two_eq_smul hε hx, Pi.smul_apply, smul_eq_mul]

end PDE

end TauCeti
