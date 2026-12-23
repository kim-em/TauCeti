/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The Aleksandrov–Bakelman–Pucci maximum principle

Let $`\Omega` be a bounded open subset of
$`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)`, $`n \ge 1`, and let $`u` be
continuous on $`\operatorname{closure}(\Omega)` and $`C^2` in $`\Omega`. Let $`a` be a field of
matrices and $`f` a function such that, on the upper contact set $`\Gamma^+` =
{name}`TauCeti.PDE.upperContactSet` of $`u` and $`\Omega`, the matrices $`a` are positive definite
and

$`f \le \sum_{ij} a^{ij} \partial_i \partial_j u`,

and let $`m` bound $`u` on $`\operatorname{frontier}(\Omega)`. Write $`D^* = (\det a)^{1/n}`,
$`f^- = \max (-f) 0` and $`\omega_n` for the volume of the unit ball, and suppose that $`f^- / D^*`
lies in $`L^n(\Gamma^+)`. The Aleksandrov–Bakelman–Pucci estimate bounds $`u` on $`\Omega` by

$`u \le m + \operatorname{diam} \Omega / (n \omega_n^{1/n}) \|f^- / D^*\|_{L^n(\Gamma^+)}`

(Gilbarg–Trudinger, Lemma 9.3 and Theorem 9.1, for operators without drift). Nothing is assumed of
$`a` and $`f` off the contact set, and the coefficients need no regularity. The measure form
{forward}`TauCeti.PDE.volume_ball_le_setLIntegral_upperContactSet` needs no measurability of $`a` or
$`f` at all; the $`L^n` form needs only the integrability of $`f^- / D^*` on $`\Gamma^+` stated
above.

The proof combines the Aleksandrov measure estimate
{name}`TauCeti.PDE.addHaar_ball_le_lintegral_abs_det_hessianOperator` with a pointwise bound on the
contact set. There the negated Hessian matrix $`M` is positive semidefinite, so the
determinant–trace inequality $`\det a \det M \le (tr (a M) / n)^n` and $`tr(a(M)) \le f^-` give
$`|\det D^2u| \le (f^- / n)^n / \det a`. The pointwise bound
({forward}`TauCeti.PDE.abs_det_le_negPart_div_card_pow_div_det`) is stated for any operator $`T`
with $`-T` positive in place of $`D^2u`, so that it applies equally to the weak Hessian of a
$`W^{2,n}` function
({module -checked}`TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev`).

## Main declarations

* {forward}`TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet`: on the contact set,
  the principal part $`\sum_{ij} A_{ij} \partial_i \partial_j u` is nonpositive for every $`A` with
  nonnegative quadratic form.
* {forward}`TauCeti.PDE.abs_det_le_negPart_div_card_pow_div_det`: for $`-T` positive, $`A` positive
  definite and $`c \le \sum_{ij} A_{ij} (T e_j)_i`, the bound $`|\det T| \le (c^- / n)^n / \det A`.
* {forward}`TauCeti.PDE.abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet`: the pointwise
  bound $`|\det D^2u| \det A \le (-\sum_{ij} A_{ij} \partial_i \partial_j u / n)^n` on the contact
  set, for positive semidefinite $`A`.
* {forward}`TauCeti.PDE.volume_ball_le_setLIntegral_upperContactSet`: the
  Aleksandrov–Bakelman–Pucci estimate in measure form,
  $`|B(0, (u x - m) / \operatorname{diam} \Omega)| \le \int_{\Gamma^+} (f^- / n)^n / \det a`.
* {forward}`TauCeti.PDE.setLIntegral_ofReal_negPart_div_card_pow_div_det_eq`: the right-hand side of
  the measure form is $`n^{-n} \|f^- / (\det a)^{1/n}\|^n_{L^n(\Gamma)}`.
* {forward}`TauCeti.PDE.aestronglyMeasurable_sum_mul_apply_single`,
  {forward}`TauCeti.PDE.aestronglyMeasurable_negPart_div_det_rpow`: for measurable coefficients, the
  principal part $`\sum_{ij} a^{ij} (T e_j)_i` of a measurable operator field and the quotient
  $`F^- / (\det a)^{1/n}` are measurable.
* {forward}`TauCeti.PDE.negPart_div_det_rpow_le`: under $`\sum_{ij} |a^{ij}| \le K (\det a)^{1/n}`,
  perturbing the Hessian by $`T - S` changes
  $`(\sum_{ij} a^{ij} \partial_i \partial_j u)^- / (\det a)^{1/n}` by at most $`K \|T - S\|`.
* {forward}`TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow_of_volume_ball_le`: the $`L^n` form
  follows from the measure form; it is shared with the estimate for strong solutions in
  {module -checked}`TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev`.
* {forward}`TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow`: *the Aleksandrov–Bakelman–Pucci
  estimate*
  $`u \le m + \operatorname{diam} \Omega / (n \omega_n^{1/n}) \|f^- / (\det a)^{1/n}\|_{L^n(\Gamma^+)}`,
  for $`f^- / (\det a)^{1/n} \in L^n(\Gamma^+)`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 9.1 (Lemmas 9.2 and 9.3, Theorem 9.1).
* A. D. Aleksandrov, *Uniqueness conditions and estimates for the solution of the Dirichlet
  problem*, Vestnik Leningrad. Univ. 18 (1963), 5–29.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix Metric MeasureTheory Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)}
  {u f : EuclideanSpace ℝ ι → ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {m : ℝ}
  {x y : EuclideanSpace ℝ ι}

/-- *The principal part on the upper contact set.* If the matrix {lean}`A` has nonnegative quadratic
form and {lean}`u` is $`C^2` on an open set {lean}`Ω`, then
$`\sum_{ij} A_{ij} \partial_i \partial_j u(y) \le 0` at every point {lean}`y` of the upper contact
set. -/
theorem sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hy : y ∈ upperContactSet u Ω) {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) ≤ 0 :=
  sum_mul_fderiv_fderiv_nonpos hA (hu.contDiffAt (hΩ.mem_nhds (upperContactSet_subset hy)))
    (fderiv_fderiv_self_nonpos_of_mem_upperContactSet hΩ hu hy)

/-- *The pointwise bound by the elliptic operator.* If $`-T` is a positive operator on
$`\mathbb{R}^n`, {lean}`A` is positive definite and $`c \le \sum_{ij} A_{ij} (T e_j)_i`, then
$`|\det T| \le (c^- / n)^n / \det A`. Applied to the Hessian $`T = D^2u` on the upper contact set,
with $`c = f`, it bounds the integrand of the Aleksandrov measure estimate by that of the
Aleksandrov–Bakelman–Pucci estimate. -/
theorem abs_det_le_negPart_div_card_pow_div_det
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} (hT : (-T).IsPositive) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c : ℝ} (hc : c ≤ ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i) :
    |LinearMap.det T| ≤ (c⁻ / Fintype.card ι) ^ Fintype.card ι / A.det := by
  have hentry : ∑ i, ∑ j, A i j * (-T) (EuclideanSpace.single j 1) i =
      -∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i := by
    simp [Finset.sum_neg_distrib]
  have hS := hT.sum_mul_apply_nonneg hA.posSemidef
  have hD := hT.det_mul_det_le_sum_mul_apply_div_card_pow hA.posSemidef
  rw [hentry] at hS hD
  rw [← hT.abs_det_neg, neg_neg] at hD
  refine (le_div_iff₀ hA.det_pos).2 (hD.trans (pow_le_pow_left₀
    (div_nonneg hS (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) _))
  exact (neg_le_neg hc).trans (neg_le_negPart _)

/-- *The determinant bound on the upper contact set.* If {lean}`u` is $`C^2` on an open set
{lean}`Ω` and {lean}`A` is positive semidefinite, then at every point {lean}`y` of the upper contact
set, $`|\det D^2u(y)| \det A \le (-\sum_{ij} A_{ij} \partial_i \partial_j u(y) / n)^n`, where $`n`
is the dimension. -/
theorem abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hy : y ∈ upperContactSet u Ω) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    |(hessianOperator u y).det| * A.det ≤
      ((-∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) / Fintype.card ι) ^ Fintype.card ι := by
  have hT := (isPositive_neg_hessianOperator_of_mem_upperContactSet hΩ hu hy).toLinearMap
  have h := hT.det_mul_det_le_sum_mul_apply_div_card_pow hA
  rw [hT.abs_det_neg.symm, ContinuousLinearMap.toLinearMap_neg, neg_neg] at h
  simpa only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, PiLp.neg_apply,
    hessianOperator_single_apply (hu.contDiffAt (hΩ.mem_nhds (upperContactSet_subset hy))),
    mul_neg, Finset.sum_neg_distrib] using h

/-- *The Aleksandrov–Bakelman–Pucci estimate, measure form* (Gilbarg–Trudinger, Lemma 9.3 without
drift). Let {lean}`Ω` be bounded and open, let {lean}`u` be continuous on {lean}`closure Ω` and
$`C^2` in {lean}`Ω`, and let {lean}`m` bound {lean}`u` on {lean}`frontier Ω`. If on the upper
contact set $`\Gamma^+` the matrices $`a(y)` are positive definite and
$`f(y) \le \sum_{ij} a^{ij}(y) \partial_i \partial_j u(y)`, then for $`x \in \Omega`,
$`|B(0, (u x - m) / \operatorname{diam} \Omega)| \le \int_{\Gamma^+} (f^- / n)^n / \det a`. -/
theorem volume_ball_le_setLIntegral_upperContactSet
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : ∀ y ∈ upperContactSet u Ω, (a y).PosDef)
    (hf : ∀ y ∈ upperContactSet u Ω, f y ≤ ∑ i, ∑ j, a y i j *
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m) (hx : x ∈ Ω) :
    volume (ball (0 : EuclideanSpace ℝ ι) ((u x - m) / diam Ω)) ≤
      ∫⁻ y in upperContactSet u Ω,
        ENNReal.ofReal (((f y)⁻ / Fintype.card ι) ^ Fintype.card ι / (a y).det) := by
  refine (addHaar_ball_le_lintegral_abs_det_hessianOperator volume hΩb hΩ hcont hu hm hx).trans
    (setLIntegral_mono' (measurableSet_upperContactSet hΩ (hu.of_le (by norm_num)))
      fun y hy => ENNReal.ofReal_le_ofReal ?_)
  refine abs_det_le_negPart_div_card_pow_div_det
    (isPositive_neg_hessianOperator_of_mem_upperContactSet hΩ hu hy).toLinearMap (ha y hy) ?_
  simpa only [ContinuousLinearMap.coe_coe, hessianOperator_single_apply
    (hu.contDiffAt (hΩ.mem_nhds (upperContactSet_subset hy)))] using hf y hy

/-- The right-hand side of the measure form is $`n^{-n} \|f^- / (\det a)^{1/n}\|_{L^n(\Gamma)}^n`,
for any set {lean}`Γ` on which {lean}`a` is almost everywhere positive definite. -/
theorem setLIntegral_ofReal_negPart_div_card_pow_div_det_eq [Nonempty ι]
    {Γ : Set (EuclideanSpace ℝ ι)}
    (ha : ∀ᵐ y ∂(volume.restrict Γ), (a y).PosDef)
    (hg : AEStronglyMeasurable (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (volume.restrict Γ)) :
    ∫⁻ y in Γ, ENNReal.ofReal (((f y)⁻ / Fintype.card ι) ^ Fintype.card ι / (a y).det) =
      ENNReal.ofReal (((Fintype.card ι : ℝ) ^ Fintype.card ι)⁻¹) *
        eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict Γ) ^ Fintype.card ι := by
  set n := Fintype.card ι
  set g := fun y => (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹
  have hn : n ≠ 0 := Fintype.card_ne_zero
  rw [← lintegral_enorm_pow_eq_eLpNorm_pow hn hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with y hy
  have hdet := hy.det_pos
  have hgy : 0 ≤ g y := div_nonneg (negPart_nonneg _) (Real.rpow_nonneg hdet.le _)
  rw [Real.eNorm_eq_ofReal hgy, ← ENNReal.ofReal_pow hgy,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [g, div_pow, Real.rpow_inv_natCast_pow hdet.le hn]
  field_simp

/-- For a measurable coefficient field {lean}`a` and a measurable field {lean}`T` of operators, the
principal part $`y \mapsto \sum_{ij} a^{ij}(y) (T(y) e_j)_i` is measurable. -/
theorem aestronglyMeasurable_sum_mul_apply_single {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → Matrix ι ι ℝ}
    {T : X → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (ha : AEStronglyMeasurable a μ) (hT : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun y => ∑ i, ∑ j, a y i j * T y (EuclideanSpace.single j 1) i) μ := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  refine ((continuous_apply j).comp_aestronglyMeasurable
    ((continuous_apply i).comp_aestronglyMeasurable ha)).mul ?_
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace.single j (1 : ℝ))).continuous).comp_aestronglyMeasurable hT

/-- For measurable {lean}`a` and {lean}`F`, the quotient $`F^- / (\det a)^{1/n}` is measurable. -/
theorem aestronglyMeasurable_negPart_div_det_rpow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → Matrix ι ι ℝ} {F : X → ℝ}
    (ha : AEStronglyMeasurable a μ) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun y => (F y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) μ := by
  refine (continuous_negPart.comp_aestronglyMeasurable hF).aemeasurable.div ?_
    |>.aestronglyMeasurable
  exact ((Real.continuous_rpow_const (by positivity)).comp
    (continuous_id.matrix_det)).comp_aestronglyMeasurable ha |>.aemeasurable

/-- *The principal part under perturbation of the Hessian.* If {lean}`A` is positive definite with
$`\sum_{ij} |A_{ij}| \le K D^*`, $`D^* = (\det A)^{1/n}`, then replacing the operator {lean}`S` by
{lean}`T` in the principal part $`P(S) = \sum_{ij} A_{ij} (S e_j)_i` changes $`P^- / D^*` by at most
$`K \|T - S\|`. -/
theorem negPart_div_det_rpow_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {K : ℝ}
    (hK : ∑ i, ∑ j, |A i j| ≤ K * A.det ^ (Fintype.card ι : ℝ)⁻¹)
    (T S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i)⁻ / A.det ^ (Fintype.card ι : ℝ)⁻¹ ≤
      (∑ i, ∑ j, A i j * S (EuclideanSpace.single j 1) i)⁻ / A.det ^ (Fintype.card ι : ℝ)⁻¹ +
        K * ‖T - S‖ := by
  set PT := ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i
  set PS := ∑ i, ∑ j, A i j * S (EuclideanSpace.single j 1) i
  set D := A.det ^ (Fintype.card ι : ℝ)⁻¹
  have hD : 0 < D := Real.rpow_pos_of_pos hA.det_pos _
  have hsub : PT - PS = ∑ i, ∑ j, A i j * (T - S) (EuclideanSpace.single j 1) i := by
    simp [PT, PS, ← Finset.sum_sub_distrib, mul_sub]
  have habs : |PT - PS| ≤ K * D * ‖T - S‖ :=
    hsub ▸ (Matrix.abs_sum_sum_mul_apply_single_le A (T - S)).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hneg : PT⁻ ≤ PS⁻ + K * D * ‖T - S‖ := by
    rw [negPart_def, negPart_def]
    exact max_le (by linarith [le_max_left (-PS) 0, neg_le_abs (PT - PS)])
      (by linarith [le_max_right (-PS) 0, abs_nonneg (PT - PS)])
  calc PT⁻ / D ≤ (PS⁻ + K * D * ‖T - S‖) / D := div_le_div_of_nonneg_right hneg hD.le
    _ = PS⁻ / D + K * ‖T - S‖ := by field_simp

/-- *From the measure form to the $`L^n` form.* Let {lean}`Ω` be bounded and open, $`x \in \Omega`,
and let {lean}`a` be almost everywhere positive definite on a set {lean}`Γ` with
$`f^- / D^* \in L^n(\Gamma)`, $`D^* = (\det a)^{1/n}`. If a real number {lean}`t` satisfies the
measure estimate
$`|B(0, (t - m) / \operatorname{diam} \Omega)| \le \int_{\Gamma} (f^- / n)^n / \det a`, then
$`t \le m + \operatorname{diam} \Omega / (n \omega_n^{1/n}) \|f^- / D^*\|_{L^n(\Gamma)}`, where
$`\omega_n` is the volume of the unit ball.
-/
theorem le_add_mul_eLpNorm_negPart_div_det_rpow_of_volume_ball_le [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hx : x ∈ Ω) {Γ : Set (EuclideanSpace ℝ ι)}
    {t : ℝ} (ha : ∀ᵐ y ∂(volume.restrict Γ), (a y).PosDef)
    (hg : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Γ))
    (hkey : volume (ball (0 : EuclideanSpace ℝ ι) ((t - m) / diam Ω)) ≤
      ∫⁻ y in Γ, ENNReal.ofReal (((f y)⁻ / Fintype.card ι) ^ Fintype.card ι / (a y).det)) :
    t ≤ m + diam Ω / (Fintype.card ι *
        (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
        (volume.restrict Γ)).toReal := by
  set n := Fintype.card ι
  set g := fun y => (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹
  set N := (eLpNorm g n (volume.restrict Γ)).toReal
  set ω := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  rcases le_or_gt t m with hux | hux
  · exact le_add_of_le_of_nonneg hux (mul_nonneg (div_nonneg diam_nonneg (by positivity)) hN)
  have hd : 0 < diam Ω := hΩ.diam_pos hΩb hx
  set r := (t - m) / diam Ω with hr_def
  have hr : 0 < r := div_pos (sub_pos.2 hux) hd
  have hux' : t - m = r * diam Ω := by
    rw [hr_def]
    field_simp
  clear_value r
  -- The measure estimate, with the right-hand side rewritten through `‖g‖_{Lⁿ(Γ)}`.
  rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace,
    setLIntegral_ofReal_negPart_div_card_pow_div_det_eq ha hg.aestronglyMeasurable] at hkey
  -- Pass to real numbers.
  have hfin : ENNReal.ofReal ((n : ℝ) ^ n)⁻¹ * eLpNorm g n (volume.restrict Γ) ^ n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hg.eLpNorm_lt_top.ne)
  have hreal := ENNReal.toReal_mono hfin hkey
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at hreal
  -- `hreal : rⁿ ω ≤ Nⁿ / nⁿ`, so `r ω^{1/n} ≤ N / n`.
  have hroot : r * ω ^ (n : ℝ)⁻¹ ≤ N / n := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).1 ?_
    rw [mul_pow, Real.rpow_inv_natCast_pow hω.le hn]
    calc r ^ n * ω ≤ ((n : ℝ) ^ n)⁻¹ * N ^ n := hreal
      _ = (N / n) ^ n := by rw [div_pow]; ring
  rw [← sub_le_iff_le_add', hux', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc r * diam Ω * (n * ω ^ (n : ℝ)⁻¹) = diam Ω * n * (r * ω ^ (n : ℝ)⁻¹) := by ring
    _ ≤ diam Ω * n * (N / n) := by gcongr
    _ = diam Ω * N := by field_simp

/-- *The Aleksandrov–Bakelman–Pucci estimate* (Gilbarg–Trudinger, Lemma 9.3 and Theorem 9.1 without
drift). Let $`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be bounded and open, let {lean}`u` be
continuous on {lean}`closure Ω` and $`C^2` in {lean}`Ω`, and let {lean}`m` bound {lean}`u` on
{lean}`frontier Ω`. Suppose that on the upper contact set $`\Gamma^+` the matrices $`a(y)` are
positive definite and $`f(y) \le \sum_{ij} a^{ij}(y) \partial_i \partial_j u(y)`, and that
$`f^- / D^*`, with $`D^* = (\det a)^{1/n}`, lies in $`L^n(\Gamma^+)`. Then on {lean}`Ω`,
$`u \le m + \operatorname{diam} \Omega / (n \omega_n^{1/n}) \|f^- / D^*\|_{L^n(\Gamma^+)}`, where
$`\omega_n` is the volume of the unit ball. -/
theorem le_add_mul_eLpNorm_negPart_div_det_rpow [Nonempty ι] (hΩb : Bornology.IsBounded Ω)
    (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (ha : ∀ y ∈ upperContactSet u Ω, (a y).PosDef)
    (hf : ∀ y ∈ upperContactSet u Ω, f y ≤ ∑ i, ∑ j, a y i j *
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hg : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (upperContactSet u Ω)))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m) (hx : x ∈ Ω) :
    u x ≤ m + diam Ω / (Fintype.card ι *
        (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
        (volume.restrict (upperContactSet u Ω))).toReal :=
  le_add_mul_eLpNorm_negPart_div_det_rpow_of_volume_ball_le hΩb hΩ hx
    ((ae_restrict_mem (measurableSet_upperContactSet hΩ (hu.of_le (by norm_num)))).mono ha) hg
    (volume_ball_le_setLIntegral_upperContactSet hΩb hΩ hcont hu ha hf hm hx)

end PDE

end TauCeti
