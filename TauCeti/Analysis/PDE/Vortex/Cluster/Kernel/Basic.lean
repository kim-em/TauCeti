/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
public import TauCeti.Analysis.PDE.Vortex.Product
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.PDE.Vortex.Kernel.Coercivity
import TauCeti.Analysis.PDE.Vortex.Kernel.Decay
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import TauCeti.Topology.MetricSpace.HausdorffDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel elements of a cluster in a split plane vortex

In the coordinates of {name}`TauCeti.Vortex.equation`, a field $`x = (b_1, b_2, p, q)` has
connection $`a = i (b_1 \, ds + b_2 \, dt)` and section $`\alpha = 2 (p + i q)`. The product field
{forward_lean (ns := TauCeti.Vortex)}`mulField x y` ({module}`TauCeti.Analysis.PDE.Vortex.Product`)
has connection $`a_x + a_y` and section $`\alpha_x \alpha_y`, and a plane vortex whose zero divisor
splits as $`D_1 + D_2`, with the two clusters far apart, is exponentially close to the product of
vortices with divisors $`D_1` and $`D_2`
({module -checked}`TauCeti.Analysis.PDE.Vortex.Cluster.HigherDerivative`). This file carries the
kernel of the gauge-fixed operator $`L_x = d_0^* \oplus d_1` of one cluster into the kernel at such
a nearby vortex.

*The transported variation.* Changing the first factor of
{forward_lean (ns := TauCeti.Vortex)}`mulField x y` by $`k` changes it by
{forward_lean (ns := TauCeti.Vortex)}`mulVariation k y`, which keeps the connection components of
$`k` and multiplies its section by $`\alpha_y` ({forward}`TauCeti.Vortex.mulField_add_sub_mulField`,
{forward}`TauCeti.Vortex.sectionValue_mulVariation`). When the section of $`y` satisfies the
holomorphicity rows, the Leibniz rule gives

$`L_{\operatorname{mulField}(x, y)}(\operatorname{mulVariation}(k, y)) = \operatorname{mulVariation}(L_x k, y) + (|\alpha_y|^2 - 1) Z_x(k)`,

where the complex row of $`L_x k` is multiplied by $`\alpha_y` and $`Z_x(k)` is a zeroth-order term
bilinear in the sections of $`x` and $`k`
({forward}`TauCeti.Vortex.gaugeFixedOperator_mulField_mulVariation`). So a kernel element $`k` of
$`L_x` is carried to a variation on which the operator of the product field is at most
$`(1 - |\alpha_y|^2) |k|` pointwise
({forward}`TauCeti.Vortex.eLpNorm_gaugeFixedOperator_mulField_mulVariation_le`), and the transport
loses at most the $`L^2` norm of $`(1 - |\alpha_y|^2) k`
({forward}`TauCeti.Vortex.eLpNorm_le_eLpNorm_mulVariation_add`).

*Separated clusters.* If $`x` and $`y` are smooth framed vortices with zero divisors $`D_1` and
$`D_2`, every zero of $`D_1` at distance at least $`\delta` from every zero of $`D_2`, then for
every rate $`0 \le c < 1 / 2`

$`\|(1 - |\alpha_y|^2) k\|_2 \le K \exp(-(c \delta)) \|k\|_2`

for every kernel element $`k` of $`L_x`, with $`K` depending only on the degrees and the rate
({forward}`TauCeti.Vortex.exists_eLpNorm_one_sub_normSq_smul_le`). Indeed $`k` decays like
$`\exp (-(c d_1))` in $`L^2` with the distance $`d_1` to the zeros of $`D_1`, uniformly over the
moduli space
({name}`TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel`), and
$`1 - |\alpha_y|^2` decays like $`\exp (-(c d_2))` with the distance $`d_2` to the zeros of $`D_2`
({name}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`), while
$`d_1 + d_2 \ge \delta`.

*The kernel at a nearby vortex.* Let $`X` be a smooth framed vortex within $`\varepsilon` of
{forward_lean (ns := TauCeti.Vortex)}`mulField x y` at every point, such as a vortex with divisor
$`D_1 + D_2` in a suitable gauge. Then $`L_X` differs from the operator of the product field by a
zeroth-order term of size $`O(\varepsilon)`
({name}`TauCeti.Vortex.eLpNorm_gaugeFixedOperator_le_add`), and $`L_X` is coercive modulo its weak
kernel with a constant depending only on the degree
({name}`TauCeti.Vortex.mul_norm_sub_starProjection_sq_le_integral_norm_sq_gaugeFixedOperator_of_memLp`,
{name}`TauCeti.Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`).
Hence the transported variation lies within $`(A \exp(-(c \delta)) + B \varepsilon) \|k\|_2` of the
weak kernel of $`L_X`, with $`A` and $`B` depending only on the degrees and the rate
({forward}`TauCeti.Vortex.exists_norm_sub_starProjection_mulVariation_le`).

## Main results

* {forward}`TauCeti.Vortex.gaugeFixedOperator_mulField_mulVariation`: the gauge-fixed operator of
  the product field on a transported variation.
* {forward}`TauCeti.Vortex.exists_eLpNorm_one_sub_normSq_smul_le`: the defect of one cluster is
  exponentially small on the kernel of the other.
* {forward}`TauCeti.Vortex.exists_norm_sub_starProjection_mulVariation_le`: the kernel of a cluster
  lies near the kernel of every vortex close to the product field.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff

namespace TauCeti.Vortex

/-- The variation of the product field {forward_lean}`mulField x y` along a variation {lean}`k` of
its first factor: it keeps the connection components of {lean}`k` and multiplies its section by the
section $`\alpha_y` of {lean}`y` ({forward}`TauCeti.Vortex.sectionValue_mulVariation`,
{forward}`TauCeti.Vortex.mulField_add_sub_mulField`). -/
def mulVariation (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[k z 0, k z 1, 2 * (k z 2 * y z 2 - k z 3 * y z 3), 2 * (k z 2 * y z 3 + k z 3 * y z 2)]

section MulVariation

variable {k x y : ℂ → EuclideanSpace ℝ (Fin 4)}

@[simp]
theorem mulVariation_apply_zero (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulVariation k y z 0 = k z 0 := (rfl)

@[simp]
theorem mulVariation_apply_one (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulVariation k y z 1 = k z 1 := (rfl)

@[simp]
theorem mulVariation_apply_two (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulVariation k y z 2 = 2 * (k z 2 * y z 2 - k z 3 * y z 3) := (rfl)

@[simp]
theorem mulVariation_apply_three (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulVariation k y z 3 = 2 * (k z 2 * y z 3 + k z 3 * y z 2) := (rfl)

/-- The section of {lean}`mulVariation k y` is the product of the sections of {lean}`k` and
{lean}`y`. -/
@[simp]
theorem sectionValue_mulVariation (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (mulVariation k y) z = sectionValue k z * sectionValue y z := by
  simp only [sectionValue_apply, mulVariation_apply_two, mulVariation_apply_three]
  apply Complex.ext <;>
    simp only [ofReal_mul, ofReal_ofNat, ofReal_sub, ofReal_add, mul_re, mul_im, re_ofNat, im_ofNat,
      add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one,
      add_zero, zero_add, sub_zero, sub_self] <;>
    ring

/-- {lean}`mulVariation k y` is the change of the product field {lean}`(mulField · y)` when its
first factor changes by {lean}`k`. -/
theorem mulField_add_sub_mulField (x k y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    mulField (x + k) y - mulField x y = mulVariation k y := by
  funext z
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.sub_apply, PiLp.sub_apply,
      Pi.add_apply, PiLp.add_apply, mulField_apply_zero, mulField_apply_one, mulField_apply_two,
      mulField_apply_three, mulVariation_apply_zero, mulVariation_apply_one, mulVariation_apply_two,
      mulVariation_apply_three, sectionValue_apply, ofReal_add, mul_re, mul_im, re_ofNat, im_ofNat,
      add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one, add_zero,
      zero_add, sub_zero, sub_self] <;>
    ring

/-- *The product field carries kernel elements of its first factor to the kernel, up to the defect
of the second.* If the section of {lean}`y` satisfies the holomorphicity rows at {lean}`z`, the
gauge-fixed operator of the product field {lean}`mulField x y` acts on the variation
{lean}`mulVariation k y` as $`L_x` acts on {lean}`k`, with its complex row multiplied by
$`\alpha_y`, plus a zeroth-order term carrying the factor $`|\alpha_y|^2 - 1`. -/
theorem gaugeFixedOperator_mulField_mulVariation {z : ℂ}
    (hk₂ : DifferentiableAt ℝ (fun w ↦ k w 2) z) (hk₃ : DifferentiableAt ℝ (fun w ↦ k w 3) z)
    (hy₂ : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hy₃ : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hy : equation y z 1 = 0 ∧ equation y z 2 = 0) :
    gaugeFixedOperator (mulField x y) (mulVariation k y) z =
      mulVariation (gaugeFixedOperator x k) y z +
        (4 * (y z 2 ^ 2 + y z 3 ^ 2) - 1) •
          !₂[x z 2 * k z 3 - x z 3 * k z 2, x z 2 * k z 2 + x z 3 * k z 3, 0, 0] := by
  have d₂ (v : ℂ) : fderiv ℝ (fun w ↦ 2 * (k w 2 * y w 2 - k w 3 * y w 3)) z v =
      2 * (fderiv ℝ (fun w ↦ k w 2) z v * y z 2 + k z 2 * fderiv ℝ (fun w ↦ y w 2) z v -
        (fderiv ℝ (fun w ↦ k w 3) z v * y z 3 + k z 3 * fderiv ℝ (fun w ↦ y w 3) z v)) := by
    rw [(((hk₂.hasFDerivAt.fun_mul hy₂.hasFDerivAt).fun_sub
      (hk₃.hasFDerivAt.fun_mul hy₃.hasFDerivAt)).const_mul 2).fderiv]
    simp only [smul_apply, sub_apply,
      add_apply, smul_eq_mul]
    ring
  have d₃ (v : ℂ) : fderiv ℝ (fun w ↦ 2 * (k w 2 * y w 3 + k w 3 * y w 2)) z v =
      2 * (fderiv ℝ (fun w ↦ k w 2) z v * y z 3 + k z 2 * fderiv ℝ (fun w ↦ y w 3) z v +
        (fderiv ℝ (fun w ↦ k w 3) z v * y z 2 + k z 3 * fderiv ℝ (fun w ↦ y w 2) z v)) := by
    rw [(((hk₂.hasFDerivAt.fun_mul hy₃.hasFDerivAt).fun_add
      (hk₃.hasFDerivAt.fun_mul hy₂.hasFDerivAt)).const_mul 2).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have e₁ := hy.1
  have e₂ := hy.2
  rw [equation_apply_one] at e₁
  rw [equation_apply_two] at e₂
  ext i
  fin_cases i
  · simp [gaugeAdjoint_def, sectionValue_apply]
    ring
  · simp [linearizedEquation_apply_zero, sectionValue_apply]
    ring
  · simp [linearizedEquation_apply_one, sectionValue_apply, d₂, d₃]
    linear_combination (2 * k z 2) * e₁ - (2 * k z 3) * e₂
  · simp [linearizedEquation_apply_two, sectionValue_apply, d₂, d₃]
    linear_combination (2 * k z 2) * e₂ + (2 * k z 3) * e₁

/-- The variation {lean}`mulVariation k y` is as regular as {lean}`k` and {lean}`y`. -/
theorem contDiff_mulVariation {n : WithTop ℕ∞} (hk : ContDiff ℝ n k) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (mulVariation k y) := by
  have hc {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ n u) (i : Fin 4) :
      ContDiff ℝ n fun w ↦ u w i :=
    (contDiff_piLp 2).1 hu i
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i
  · exact hc hk 0
  · exact hc hk 1
  · exact contDiff_const.mul (((hc hk 2).mul (hc hy 2)).sub ((hc hk 3).mul (hc hy 3)))
  · exact contDiff_const.mul (((hc hk 2).mul (hc hy 3)).add ((hc hk 3).mul (hc hy 2)))

/-- {lean}`mulVariation k y` is additive in the variation {lean}`k`. -/
theorem mulVariation_add_left (k k' y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    mulVariation (k + k') y = mulVariation k y + mulVariation k' y := by
  funext z
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, PiLp.add_apply,
      mulVariation_apply_zero, mulVariation_apply_one, mulVariation_apply_two,
      mulVariation_apply_three] <;>
    ring

/-- {lean}`mulVariation k y` is homogeneous in the variation {lean}`k`. -/
theorem mulVariation_smul_left (t : ℝ) (k y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    mulVariation (t • k) y = t • mulVariation k y := by
  funext z
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, PiLp.smul_apply,
      smul_eq_mul, mulVariation_apply_zero, mulVariation_apply_one, mulVariation_apply_two,
      mulVariation_apply_three] <;>
    ring

/-- The variation of the product field along the zero variation vanishes. -/
@[simp]
theorem mulVariation_zero_left (y : ℂ → EuclideanSpace ℝ (Fin 4)) : mulVariation 0 y = 0 := by
  funext z
  ext i
  fin_cases i <;> simp

/-- The section coordinates of a vector contribute at most its squared norm. -/
private theorem sq_add_sq_le_norm_sq (v : EuclideanSpace ℝ (Fin 4)) :
    v 2 ^ 2 + v 3 ^ 2 ≤ ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The variation {lean}`k` scaled by the defect $`1 - |\alpha_y|^2` of {lean}`y` is continuous for
continuous {lean}`k` and {lean}`y`. -/
private theorem continuous_one_sub_normSq_smul (hy : Continuous y) (hk : Continuous k) :
    Continuous fun z ↦ (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z := by
  have hyi (i : Fin 4) : Continuous fun w ↦ y w i := (EuclideanSpace.proj i).continuous.comp hy
  exact (continuous_const.sub (continuous_const.mul (((hyi 2).pow 2).add ((hyi 3).pow 2)))).smul hk

/-- Multiplying the section by $`\alpha_y` scales its squared norm by $`|\alpha_y|^2`: the squared
norm of {lean}`mulVariation k y` falls short of that of {lean}`k` by
$`(1 - |\alpha_y|^2) |\delta\alpha|^2 / 4`. -/
theorem norm_sq_mulVariation (k y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ‖mulVariation k y z‖ ^ 2 =
      ‖k z‖ ^ 2 - (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) * (k z 2 ^ 2 + k z 3 ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
    mulVariation_apply_zero, mulVariation_apply_one, mulVariation_apply_two,
    mulVariation_apply_three]
  ring

/-- Where $`|\alpha_y| \le 1`, the variation {lean}`mulVariation k y` is no longer than {lean}`k`.
-/
theorem norm_mulVariation_le {z : ℂ} (hy : 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) :
    ‖mulVariation k y z‖ ≤ ‖k z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_mulVariation]
  nlinarith [sq_nonneg (k z 2), sq_nonneg (k z 3)]

/-- Where $`|\alpha_y| \le 1`, the variation {lean}`mulVariation k y` falls short of the length of
{lean}`k` by at most $`(1 - |\alpha_y|^2) |k|`. -/
theorem norm_le_norm_mulVariation_add {z : ℂ} (hy : 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) :
    ‖k z‖ ≤ ‖mulVariation k y z‖ + (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) * ‖k z‖ := by
  set t := 1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)
  have ht : t ≤ 1 := by simp only [t]; nlinarith [sq_nonneg (y z 2), sq_nonneg (y z 3)]
  have hk2 := sq_add_sq_le_norm_sq (k z)
  have h : (1 - t) * ‖k z‖ ≤ ‖mulVariation k y z‖ := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)
      two_ne_zero).1 ?_
    rw [norm_sq_mulVariation]
    have ht0 : 0 ≤ t := by simp only [t]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hk2 ht0, sq_nonneg ‖k z‖,
      mul_nonneg ht0 (sq_nonneg ‖k z‖)]
  linarith

/-- Where $`|\alpha_y| \le 1`, the transported variation {lean}`mulVariation k y` of a continuous
$`L^p` field {lean}`k` is in $`L^p`. -/
theorem memLp_mulVariation {p : ℝ≥0∞} (hk : Continuous k) (hkp : MemLp k p volume)
    (hy : Continuous y) (hy₁ : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) :
    MemLp (mulVariation k y) p volume :=
  hkp.of_le (contDiff_mulVariation (n := 0) (contDiff_zero.2 hk)
    (contDiff_zero.2 hy)).continuous.aestronglyMeasurable
    (.of_forall fun _ ↦ norm_mulVariation_le (hy₁ _))

/-- *The defect of a transported kernel element.* Let {lean}`k` be a solution of $`L_x k = 0` at
{lean}`z`, where $`|\alpha_x| \le 1` and the section of {lean}`y` satisfies the holomorphicity rows.
Then the gauge-fixed operator of the product field {lean}`mulField x y` sends
{lean}`mulVariation k y` to a vector of length at most $`|1 - |\alpha_y|^2| \, |k| / 2` at
{lean}`z`. -/
theorem norm_gaugeFixedOperator_mulField_mulVariation_le {z : ℂ}
    (hk₂ : DifferentiableAt ℝ (fun w ↦ k w 2) z) (hk₃ : DifferentiableAt ℝ (fun w ↦ k w 3) z)
    (hy₂ : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hy₃ : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hy : equation y z 1 = 0 ∧ equation y z 2 = 0) (hk : gaugeFixedOperator x k z = 0)
    (hx : 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ 1) :
    ‖gaugeFixedOperator (mulField x y) (mulVariation k y) z‖ ≤
      |1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)| * ‖k z‖ / 2 := by
  have h0 : mulVariation (gaugeFixedOperator x k) y z = 0 := by
    have hi (i : Fin 4) : gaugeFixedOperator x k z i = 0 := by simp [hk]
    ext i
    fin_cases i <;> simp [hi]
  rw [gaugeFixedOperator_mulField_mulVariation hk₂ hk₃ hy₂ hy₃ hy, h0, zero_add, norm_smul,
    Real.norm_eq_abs, abs_sub_comm, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have hk2 := sq_add_sq_le_norm_sq (k z)
  have hZ : ‖!₂[x z 2 * k z 3 - x z 3 * k z 2, x z 2 * k z 2 + x z 3 * k z 3, (0 : ℝ), 0]‖ ^ 2 =
      (x z 2 * k z 3 - x z 3 * k z 2) ^ 2 + (x z 2 * k z 2 + x z 3 * k z 3) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  rw [hZ]
  nlinarith [sq_nonneg (k z 2), sq_nonneg (k z 3), sq_nonneg (x z 2), sq_nonneg (x z 3),
    mul_nonneg (sq_nonneg (x z 2)) (sq_nonneg (k z 2))]

end MulVariation

/-! ### Separated clusters -/

/-- *The defect of one cluster is exponentially small on the kernel of the other.* For degrees
{lean}`m₁`, {lean}`m₂` and a rate $`0 \le c < 1 / 2` there is $`K` with the following property. Let
$`x` and $`y` be smooth plane vortices with the degree-{lean}`m₁` and degree-{lean}`m₂` end framings
and zero divisors $`D_1` and $`D_2`, with every zero of $`D_1` at distance at least $`\delta` from
every zero of $`D_2`. Every $`C^2` square-integrable solution $`k` of $`L_x k = 0` satisfies

$`\|(1 - |\alpha_y|^2) k\|_2 \le K \exp(-(c \delta)) \|k\|_2`.

The constant depends only on the degrees and the rate, not on the vortices or on the positions of
their zeros: $`k` decays exponentially away from the zeros of $`D_1`, uniformly over the moduli
space
({name}`TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel`), and
$`1 - |\alpha_y|^2` away from those of $`D_2`
({name}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`). -/
theorem exists_eLpNorm_one_sub_normSq_smul_le (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → (∀ z, equation x z = 0) → (∀ z, equation y z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D₁.count z) →
      IsZeroMultiplicity (sectionValue y) (fun z ↦ D₂.count z) →
      ∀ δ : ℝ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ k ∈ gaugeFixedKernel x,
        eLpNorm (fun z ↦ (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z) 2 ≤
          K * ENNReal.ofReal (Real.exp (-(c * δ))) * eLpNorm k 2 := by
  obtain ⟨K₁, hK₁⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel m₁ hc
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m₂ hc₀ hc
  refine ⟨K₂.toNNReal * K₁, fun x y D₁ D₂ hx hy hxsol hysol hxframe hyframe hD₁ hD₂ δ hsep k
    hk ↦ ?_⟩
  -- Without zeros, the kernel of `L_x` is trivial.
  rcases eq_or_ne D₁ 0 with rfl | hD₁0
  · rw [gaugeFixedKernel_eq_bot_of_isZeroMultiplicity_zero (hx.of_le (by simp))
      (fun w ↦ by simp [hxsol w]) (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hxframe)
      hD₁, Submodule.mem_bot] at hk
    simp [hk]
  set d : ℂ → ℝ := fun z ↦ infDist z (D₁.toFinset : Set ℂ)
  -- A point at distance `d z` from the zeros of `D₁` is at distance `δ - d z` from those of `D₂`.
  have hsep' (z : ℂ) : ∀ a' ∈ D₂, δ - d z ≤ ‖z - a'‖ := fun a' ha' ↦ by
    have h := le_infDist_add_infDist (x := z)
      (Finset.coe_nonempty.2 (Multiset.toFinset_nonempty.2 hD₁0)) (Set.singleton_nonempty a')
      fun a ha b hb ↦ by
        rw [Set.mem_singleton_iff.1 hb, dist_eq_norm]
        exact hsep a (Multiset.mem_toFinset.1 ha) a' ha'
    rw [infDist_singleton, dist_eq_norm] at h
    linarith
  -- Pointwise, `(1 - |α_y|²) |k| ≤ K₂ exp (-(c δ)) |exp (c d) k|`.
  have hpt (z : ℂ) : ‖(1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z‖ ≤
      K₂ * Real.exp (-(c * δ)) * ‖Real.exp (c * d z) • k z‖ := by
    have hsy := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hy.of_le (by simp)) hysol
      hyframe z
    have h₂ := hK₂ y D₂ hy hysol hyframe hD₂ z _ (hsep' z)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ K₂ * Real.exp (-(c * (δ - d z))) * ‖k z‖ := by gcongr
      _ = _ := by
        rw [show -(c * (δ - d z)) = -(c * δ) + c * d z by ring, Real.exp_add]
        ring
  have hmeas : AEStronglyMeasurable (fun z ↦ (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z) :=
    (continuous_one_sub_normSq_smul hy.continuous
      (mem_gaugeFixedKernel.1 hk).1.continuous).aestronglyMeasurable
  calc _ ≤ ENNReal.ofReal (K₂ * Real.exp (-(c * δ))) *
        eLpNorm (fun z ↦ Real.exp (c * d z) • k z) 2 :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (.of_forall hpt) 2
    _ ≤ ENNReal.ofReal (K₂ * Real.exp (-(c * δ))) * (K₁ * eLpNorm k 2) := by
        gcongr
        exact hK₁ x D₁ hx hxsol hxframe hD₁ k hk
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_right_comm _ _ (K₁ : ℝ≥0∞),
          ENNReal.ofReal, ENNReal.coe_mul]

/-- *The transport of a variation is almost isometric.* Where $`|\alpha_y| \le 1`, the variation
{lean}`mulVariation k y` of the product field is no longer than {lean}`k`
({name}`TauCeti.Vortex.norm_mulVariation_le`), and it falls short of {lean}`k` in $`L^p` by at most
the $`L^p` norm of $`(1 - |\alpha_y|^2) k`:

$`\|k\|_p \le \|\operatorname{mulVariation}(k, y)\|_p + \|(1 - |\alpha_y|^2) k\|_p`.

For a kernel element of a cluster $`x` separated from the zeros of {lean}`y`, the last term is
exponentially small in the separation
({name}`TauCeti.Vortex.exists_eLpNorm_one_sub_normSq_smul_le`). -/
theorem eLpNorm_le_eLpNorm_mulVariation_add {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k y : ℂ → EuclideanSpace ℝ (Fin 4)} (hk : Continuous k) (hyc : Continuous y)
    (hy : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) :
    eLpNorm k p ≤ eLpNorm (mulVariation k y) p +
      eLpNorm (fun z ↦ (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z) p := by
  set f : ℂ → ℝ := fun z ↦ ‖mulVariation k y z‖
  set g : ℂ → ℝ := fun z ↦ ‖(1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z‖
  have hfg : eLpNorm (f + g) p volume ≤ eLpNorm f p volume + eLpNorm g p volume :=
    eLpNorm_add_le hp
  have hpt (z : ℂ) : ‖k z‖ ≤ (f + g) z := by
    simp only [f, g, Pi.add_apply, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hy z))]
    exact norm_le_norm_mulVariation_add (hy z)
  have hV : Continuous (mulVariation k y) :=
    (contDiff_mulVariation (n := 0) (contDiff_zero.2 hk) (contDiff_zero.2 hyc)).continuous
  have hg := continuous_one_sub_normSq_smul hyc hk
  calc eLpNorm k p ≤ eLpNorm (f + g) p volume := eLpNorm_mono_real hk.aestronglyMeasurable hpt
    _ ≤ eLpNorm f p volume + eLpNorm g p volume := hfg
    _ = eLpNorm (mulVariation k y) p + eLpNorm (fun z ↦ (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z) p
      := by
      simp only [f, g, eLpNorm_norm _ hV.aestronglyMeasurable,
        eLpNorm_norm _ hg.aestronglyMeasurable]

/-- *The product field almost annihilates a transported kernel element.* Let {lean}`k` be a $`C^1`
solution of $`L_x k = 0` at a continuous field {lean}`x` with $`|\alpha_x| \le 1`, and let {lean}`y`
be a $`C^1` field whose section satisfies the holomorphicity rows. Then

$`\|L_{\operatorname{mulField}(x, y)}(\operatorname{mulVariation}(k, y))\|_p \le \|(1 - |\alpha_y|^2) k\|_p`.

For separated clusters the right side is exponentially small in the separation
({name}`TauCeti.Vortex.exists_eLpNorm_one_sub_normSq_smul_le`). -/
theorem eLpNorm_gaugeFixedOperator_mulField_mulVariation_le {p : ℝ≥0∞}
    {x y k : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x)
    (hx₁ : ∀ z, 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ 1) (hy : ContDiff ℝ 1 y)
    (hyhol : ∀ z, equation y z 1 = 0 ∧ equation y z 2 = 0) (hk : ContDiff ℝ 1 k)
    (hk0 : ∀ z, gaugeFixedOperator x k z = 0) :
    eLpNorm (gaugeFixedOperator (mulField x y) (mulVariation k y)) p ≤
      eLpNorm (fun z ↦ (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2)) • k z) p := by
  have hyi (i : Fin 4) : Differentiable ℝ fun w ↦ y w i :=
    ((contDiff_piLp 2).1 hy i).differentiable (by simp)
  have hki (i : Fin 4) : Differentiable ℝ fun w ↦ k w i :=
    ((contDiff_piLp 2).1 hk i).differentiable (by simp)
  refine eLpNorm_mono (continuous_gaugeFixedOperator
    (contDiff_mulField (n := 0) (contDiff_zero.2 hx) (contDiff_zero.2 hy.continuous)).continuous
    (contDiff_mulVariation hk hy)).aestronglyMeasurable fun z ↦ ?_
  have h₁ := norm_gaugeFixedOperator_mulField_mulVariation_le (x := x) ((hki 2) z) ((hki 3) z)
    ((hyi 2) z) ((hyi 3) z) (hyhol z) (hk0 z) (hx₁ z)
  rw [norm_smul, Real.norm_eq_abs]
  linarith [mul_nonneg (abs_nonneg (1 - 4 * (y z 2 ^ 2 + y z 3 ^ 2))) (norm_nonneg (k z))]

/-- *The kernel of a cluster lies near the kernel of every vortex close to the product field.* For
degrees {lean}`m₁`, {lean}`m₂`, {lean}`m` and a rate $`0 \le c < 1 / 2` there are constants $`A` and
$`B` with the following property. Let $`x` and $`y` be smooth plane vortices with the
degree-{lean}`m₁` and degree-{lean}`m₂` end framings and zero divisors $`D_1` and $`D_2`, every zero
of $`D_1` at distance at least $`\delta` from every zero of $`D_2`, and let $`X` be a smooth plane
vortex with the degree-{lean}`m` end framing within $`\varepsilon` of the product field
{forward_lean}`mulField x y` at every point. For every $`C^2` square-integrable solution $`k` of
$`L_x k = 0`, the $`L^2` class $`u` of {forward_lean}`mulVariation k y` lies within

$`(A \exp(-(c \delta)) + B \varepsilon) \|k\|_2`

of the weak kernel of $`L_X`. The constants depend only on the degrees and the rate. -/
theorem exists_norm_sub_starProjection_mulVariation_le (m₁ m₂ m : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ A B : ℝ, ∀ (x y X : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ D : Multiset ℂ),
      ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → ContDiff ℝ ∞ X →
      (∀ z, equation x z = 0) → (∀ z, equation y z = 0) → (∀ z, equation X z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue X z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D₁.count z) →
      IsZeroMultiplicity (sectionValue y) (fun z ↦ D₂.count z) →
      IsZeroMultiplicity (sectionValue X) (fun z ↦ D.count z) →
      ∀ ε δ : ℝ, (∀ z, ‖X z - mulField x y z‖ ≤ ε) → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
      ∀ k ∈ gaugeFixedKernel x, ∀ u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        u =ᵐ[volume] mulVariation k y →
        ‖u - (weakGaugeFixedKernel X).starProjection u‖ ≤
          (A * Real.exp (-(c * δ)) + B * ε) * (eLpNorm k 2).toReal := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_one_sub_normSq_smul_le m₁ m₂ hc₀ hc
  obtain ⟨c₀, hc₀pos, hgap⟩ :=
    exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint (μ := volume) m
  set Z := ‖gaugeFixedZerothOrder‖
  refine ⟨(√c₀)⁻¹ * K, (√c₀)⁻¹ * Z, fun x y X D₁ D₂ D hx hy hX hxsol hysol hXsol hxframe hyframe
    hXframe hD₁ hD₂ hD ε δ hε hsep k hk u hu ↦ ?_⟩
  have hk2 : ContDiff ℝ 2 k := (mem_gaugeFixedKernel.1 hk).1
  have hkL : MemLp k 2 volume := (mem_gaugeFixedKernel.1 hk).2.1
  have hZε : 0 ≤ Z * ε :=
    mul_nonneg (norm_nonneg gaugeFixedZerothOrder) ((norm_nonneg _).trans (hε 0))
  have hy₁ : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1 :=
    normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hy.of_le (by simp)) hysol hyframe
  have hV : ContDiff ℝ 1 (mulVariation k y) :=
    contDiff_mulVariation (hk2.of_le (by simp)) (hy.of_le (by simp))
  -- `‖L_X V‖₂ ≤ ‖L_M V‖₂ + Z ε ‖V‖₂ ≤ (K exp (-(c δ)) + Z ε) ‖k‖₂` for `V = mulVariation k y` and
  -- `M = mulField x y`.
  have hLX : eLpNorm (gaugeFixedOperator X (mulVariation k y)) 2 ≤
      ENNReal.ofReal ((K * Real.exp (-(c * δ)) + Z * ε) * (eLpNorm k 2).toReal) := by
    have hVk : eLpNorm (mulVariation k y) 2 ≤ eLpNorm k 2 :=
      eLpNorm_mono hV.continuous.aestronglyMeasurable fun z ↦ norm_mulVariation_le (hy₁ z)
    calc _ ≤ eLpNorm (gaugeFixedOperator (mulField x y) (mulVariation k y)) 2 +
          ENNReal.ofReal (Z * ε) * eLpNorm (mulVariation k y) 2 :=
          eLpNorm_gaugeFixedOperator_le_add one_le_two hX.continuous
            (contDiff_mulField hx hy).continuous hV.continuous hε
      _ ≤ K * ENNReal.ofReal (Real.exp (-(c * δ))) * eLpNorm k 2 +
            ENNReal.ofReal (Z * ε) * eLpNorm k 2 := by
          refine add_le_add ((eLpNorm_gaugeFixedOperator_mulField_mulVariation_le hx.continuous
            (normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hxsol hxframe)
            (hy.of_le (by simp)) (fun z ↦ by simp [hysol z]) (hk2.of_le (by simp))
            (mem_gaugeFixedKernel.1 hk).2.2).trans
            (hK x y D₁ D₂ hx hy hxsol hysol hxframe hyframe hD₁ hD₂ δ hsep k hk)) ?_
          gcongr
      _ = _ := by
          have he : ENNReal.ofReal ((K * Real.exp (-(c * δ)) + Z * ε) * (eLpNorm k 2).toReal) =
              (ENNReal.ofReal (K * Real.exp (-(c * δ))) + ENNReal.ofReal (Z * ε)) *
                eLpNorm k 2 := by
            rw [ENNReal.ofReal_mul (add_nonneg (by positivity) hZε),
              ENNReal.ofReal_toReal hkL.eLpNorm_ne_top, ENNReal.ofReal_add (by positivity) hZε]
          rw [he, ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal, add_mul]
  refine (norm_sub_starProjection_le_of_eLpNorm_gaugeFixedOperator_le hX.continuous hc₀pos
    (hgap X D hX hXsol hXframe hD) hV (mul_nonneg (add_nonneg (by positivity) hZε)
      ENNReal.toReal_nonneg) hLX hu).trans_eq ?_
  ring

end TauCeti.Vortex
