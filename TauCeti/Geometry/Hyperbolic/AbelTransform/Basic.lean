/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Geometry.Euclidean.Volume.Polar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Abel transform of real hyperbolic space

On real hyperbolic space $`\mathbb{H}^{m+1}` in horospherical coordinates
$`(s, v) \in \mathbb{R} \times \mathbb{R}^m`, a point at height $`s` and horocyclic coordinate $`v`
lies at distance $`t` from the base point with $`\cosh t = \cosh s + |v|^2 e^{-s} / 2`, and the
invariant volume is $`e^{-ms} dv ds`. Integrating a radial function $`F(t)` over the horocycle at
height $`s`, normalized by $`e^{-ms/2}`, gives the *Abel transform*

$`\mathcal{A}F(s) = e^{-ms/2} \int_{\mathbb{R}^m} F(\operatorname{arcosh}(\cosh s + |v|^2 e^{-s} / 2)) \, dv`
({forward}`TauCeti.abelTransform`).

The spherical transform of $`\mathbb{H}^{m+1}` is the Euclidean Fourier transform of
$`\mathcal{A}F`, and this is how the Paley–Wiener theorem and the inversion of the spherical
transform reduce to Euclidean statements on the line. The definition only involves $`F` on
$`[0, \infty)`, since {name}`Real.arcosh` takes values there.

This file proves that $`\mathcal{A}F` is even ({forward}`TauCeti.abelTransform_neg`), by the
substitution $`v \mapsto e^{-s} v`, and computes it in closed form for $`m \ge 1`. Polar coordinates
in $`v`, followed by the substitution $`u = \operatorname{cosh}(s) + r^2(e)^{-s} / 2`, give

$`\mathcal{A}F(s) = \omega_{m-1} 2^{m/2-1} \int_{\cosh s}^\infty F(\operatorname{arcosh}(u)) (u - \cosh s)^{m/2-1} \, du`,

with $`\omega_{m-1}` the area of the unit sphere of $`\mathbb{R}^m`
({forward_lean}`TauCeti.roundSphereVolume (m - 1)`); in the radial variable
$`u = \operatorname{cosh}(t)` this is

$`\mathcal{A}F(s) = \omega_{m-1} 2^{m/2-1} \int_{|s|}^\infty F(t) (\cosh t - \cosh s)^{m/2-1} \sinh t \, dt`.

In $`u = \operatorname{cosh}(s)` the Abel transform is therefore a Weyl fractional integral of order
$`m/2` of $`u \mapsto F(\operatorname{arcosh}(u))`. In particular a function $`F` vanishing beyond
$`R` has $`\mathcal{A}F` vanishing on $`|s| > R`
({forward}`TauCeti.abelTransform_eq_zero_of_lt_abs`). For the hyperbolic plane ($`m = 1`) and for
hyperbolic three-space ($`m = 2`) the closed forms are

$`\mathcal{A}F(s) = \sqrt{2} \int_{|s|}^\infty F(t) (\cosh t - \cosh s)^{-1/2} \sinh t \, dt` and
$`\mathcal{A}F(s) = 2\pi \int_{\cosh s}^\infty F(\operatorname{arcosh}(u)) \, du`,

and on $`\mathbb{H}^3` the function $`e^{-\operatorname{cosh}(t)}` has Abel transform
$`2\pi e^{-\cosh s}`.

All identities hold for every $`F`, without integrability hypotheses: each step is a change of
variables, which preserves the junk value $`0` of a non-integrable Bochner integral.

## Main statements

* {forward}`TauCeti.abelTransform_neg`: $`\mathcal{A}F(-s) = \mathcal{A}F(s)`.
* {forward}`TauCeti.abelTransform_zero`: on $`\mathbb{H}^1`, $`\mathcal{A}F(s) = F(|s|)`.
* {forward}`TauCeti.abelTransform_const_smul`, {forward}`TauCeti.abelTransform_zero_fun`:
  $`\mathcal{A}` is homogeneous.
* {forward}`TauCeti.abelTransform_eq_integral_Ioi_cosh`: the closed form in
  $`u = \operatorname{cosh}(t)`.
* {forward}`TauCeti.abelTransform_eq_integral_Ioi_abs`: the closed form in the radius $`t`.
* {forward}`TauCeti.abelTransform_eq_zero_of_lt_abs`,
  {forward}`TauCeti.support_abelTransform_subset`: support.
* {forward}`TauCeti.abelTransform_one`, {forward}`TauCeti.abelTransform_two`: the cases
  $`\mathbb{H}^2` and $`\mathbb{H}^3`.

The same targets are formalized in lean-SFVK ({url}`https://github.com/bjbraams/lean-SFVK`,
Apache-2.0,
[SFVK/RankOne/Spherical.lean](https://github.com/bjbraams/lean-SFVK/blob/main/SFVK/RankOne/Spherical.lean)),
which proves {forward (full := TauCeti.abelTransform_neg)}`abelTransform_neg` and
{forward (full := TauCeti.abelTransform_two)}`abelTransform_two` for $`\mathbb{C}`-valued $`F` under
the same names. The definition here follows its convention, generalized to any real normed space.
The proofs were not ported from it: the evenness proof rescales by $`e^{-s}` rather than $`e^s`, and
the $`\mathbb{H}^3` case is deduced from the general closed form instead of being computed directly.

## References

* G. Heckman, H. Schlichtkrull, _Harmonic Analysis and Special Functions on Symmetric Spaces_,
  Perspectives in Mathematics 16, Academic Press (1994), Part I, §5.4 (5.4.2)–(5.4.5),
  Theorem 5.4.2 and Proposition 5.4.3.
* J. Wawrzyńczyk, _Group Representations and Special Functions_, Reidel (1984), §18.7 (18.7.12).
* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 2,
  Kluwer (1993), §9.1.5 (16)–(18) (horospherical coordinates).
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *Abel transform* of real hyperbolic space $`\mathbb{H}^{m+1}`: the integral of the radial
function {lean}`F` over the horocycle at height {lean}`s`, normalized by $`e^{-ms/2}`,
$`\mathcal{A}F(s) = e^{-ms/2} \int_{\mathbb{R}^m} F(\operatorname{arcosh}(\cosh s + |v|^2 e^{-s} / 2)) \, dv`.
-/
def abelTransform (m : ℕ) (F : ℝ → E) (s : ℝ) : E :=
  exp (-(m * s / 2)) • ∫ v : Fin m → ℝ, F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2))

theorem abelTransform_def (m : ℕ) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s =
      exp (-(m * s / 2)) • ∫ v : Fin m → ℝ, F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2)) :=
  (rfl)

/-- *The Abel transform of $`\mathbb{H}^1`*: with no horocyclic variable,
$`\mathcal{A}F(s) = F(|s|)`. -/
@[simp]
theorem abelTransform_zero [CompleteSpace E] (F : ℝ → E) (s : ℝ) :
    abelTransform 0 F s = F |s| := by
  rw [abelTransform_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_div, add_zero,
    CharP.cast_eq_zero, neg_zero, exp_zero, one_smul]
  rw [integral_const, Measure.real_def, volume_pi, Measure.pi_univ, Finset.univ_eq_empty,
    Finset.prod_empty, ENNReal.toReal_one, one_smul, ← cosh_abs s, arcosh_cosh (abs_nonneg s)]

/-- The Abel transform commutes with scalar multiplication of {lean}`F`:
$`\mathcal{A}(c \cdot F) = c \cdot \mathcal{A}F`. -/
@[simp]
theorem abelTransform_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (m : ℕ) (c : 𝕜) (F : ℝ → E) :
    abelTransform m (c • F) = c • abelTransform m F := by
  ext s
  simp only [abelTransform_def, Pi.smul_apply, integral_smul]
  exact smul_comm _ _ _

/-- The Abel transform of the zero function is zero. -/
@[simp]
theorem abelTransform_zero_fun (m : ℕ) : abelTransform m (0 : ℝ → E) = 0 := by
  ext s
  simp [abelTransform_def]

/-- *The Abel transform is even*: $`\mathcal{A}F(-s) = \mathcal{A}F(s)`. -/
@[simp]
theorem abelTransform_neg (m : ℕ) (F : ℝ → E) (s : ℝ) :
    abelTransform m F (-s) = abelTransform m F s := by
  set g : (Fin m → ℝ) → E := fun v ↦ F (arcosh (cosh s + (∑ i, v i ^ 2) * exp s / 2))
  have hsq : exp (-s) ^ 2 * exp s = exp (-s) := by
    rw [sq, mul_assoc, ← exp_add]
    simp
  have hscale : (∫ v : Fin m → ℝ, F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2))) =
      ∫ v : Fin m → ℝ, g (exp (-s) • v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show (exp (-s) ^ 2 * ∑ i, v i ^ 2) * exp s = (∑ i, v i ^ 2) * exp (-s) by
      linear_combination (∑ i, v i ^ 2) * hsq]
  have hexp : |((exp (-s)) ^ m)⁻¹| = exp (m * s) := by
    rw [← exp_natCast_mul, ← exp_neg, abs_of_pos (exp_pos _)]
    ring_nf
  simp only [abelTransform_def, cosh_neg, neg_neg]
  rw [hscale, Measure.integral_comp_smul, Module.finrank_fin_fun, hexp, smul_smul, ← exp_add]
  congr 2
  ring

/-- *The Abel transform in closed form*, in the variable {forward_lean}`u = cosh t`: for $`m \ge 1`,
$`\mathcal{A}F(s) = \omega_{m-1} 2^{m/2-1} \int_{\cosh s}^\infty (u - \cosh s)^{m/2-1} F(\operatorname{arcosh}(u)) \, du`.
-/
theorem abelTransform_eq_integral_Ioi_cosh {m : ℕ} (hm : m ≠ 0) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s = (roundSphereVolume (m - 1) * 2 ^ ((m : ℝ) / 2 - 1)) •
      ∫ u in Ioi (cosh s), (u - cosh s) ^ ((m : ℝ) / 2 - 1) • F (arcosh u) := by
  have hk : (exp (-s) / 2) ^ ((m : ℝ) / 2 - 1) * exp (-s) =
      exp (-(m * s / 2)) / 2 ^ ((m : ℝ) / 2 - 1) := by
    rw [div_rpow (exp_pos _).le zero_le_two, ← exp_mul, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  rw [abelTransform_def, integral_fun_sum_sq hm
      (fun q ↦ F (arcosh (cosh s + q * exp (-s) / 2))),
    integral_Ioi_pow_smul_comp_add_sq hm (exp_pos (-s)) (cosh s) (fun u ↦ F (arcosh u)), hk,
    smul_smul, smul_smul]
  congr 1
  have : exp (-(m * s / 2)) ≠ 0 := (exp_pos _).ne'
  field_simp

/-- *The Abel transform in closed form*, in the radius $`t`: for $`m \ge 1`,
$`\mathcal{A}F(s) = \omega_{m-1} 2^{m/2-1} \int_{|s|}^\infty (\cosh t - \cosh s)^{m/2-1} \sinh t \, F(t) \, dt`.
-/
theorem abelTransform_eq_integral_Ioi_abs {m : ℕ} (hm : m ≠ 0) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s = (roundSphereVolume (m - 1) * 2 ^ ((m : ℝ) / 2 - 1)) •
      ∫ t in Ioi |s|, ((cosh t - cosh s) ^ ((m : ℝ) / 2 - 1) * sinh t) • F t := by
  have hderiv : ∀ t ∈ Ioi |s|, HasDerivWithinAt cosh (sinh t) (Ioi |s|) t :=
    fun t _ ↦ (hasDerivAt_cosh t).hasDerivWithinAt
  have hinj : InjOn cosh (Ioi |s|) :=
    cosh_injOn.mono fun t ht ↦ (abs_nonneg s).trans (le_of_lt ht)
  rw [abelTransform_eq_integral_Ioi_cosh hm, ← image_cosh_Ioi_abs,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht : 0 < t := (abs_nonneg s).trans_lt ht
  rw [abs_of_pos (sinh_pos_iff.2 ht), arcosh_cosh ht.le, smul_smul, mul_comm (sinh t)]

/-- An {lean}`F` vanishing beyond {lean}`R` has Abel transform vanishing on $`|s| > R`. -/
theorem abelTransform_eq_zero_of_lt_abs {F : ℝ → E} {R : ℝ} (hF : ∀ t, R < t → F t = 0)
    (m : ℕ) {s : ℝ} (hs : R < |s|) : abelTransform m F s = 0 := by
  have h0 : (fun v : Fin m → ℝ ↦ F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2))) =
      fun _ ↦ 0 := funext fun v ↦ by
    refine hF _ (hs.trans_le ?_)
    have hq : 0 ≤ (∑ i, v i ^ 2) * exp (-s) / 2 := by positivity
    exact (abs_le_arcosh_iff ((one_le_cosh s).trans (le_add_of_nonneg_right hq))).2
      (le_add_of_nonneg_right hq)
  rw [abelTransform_def, h0, integral_zero, smul_zero]

/-- *Support of the Abel transform*: if {lean}`F` vanishes beyond {lean}`R`, then $`\mathcal{A}F` is
supported in $`[-R, R]`. -/
theorem support_abelTransform_subset {F : ℝ → E} {R : ℝ} (hF : Function.support F ⊆ Iic R)
    (m : ℕ) : Function.support (abelTransform m F) ⊆ Icc (-R) R := fun s hs ↦ by
  rw [mem_Icc, ← abs_le]
  by_contra h
  refine hs (abelTransform_eq_zero_of_lt_abs (fun t ht ↦ ?_) m (not_le.1 h))
  by_contra hFt
  exact not_le.2 ht (hF hFt)

/-- *The Abel transform of the hyperbolic plane* ($`m = 1`):
$`\mathcal{A}F(s) = \sqrt{2} \int_{|s|}^\infty (\cosh t - \cosh s)^{-1/2} \sinh t \, F(t) \, dt`. -/
theorem abelTransform_one (F : ℝ → E) (s : ℝ) :
    abelTransform 1 F s =
      √2 • ∫ t in Ioi |s|, ((cosh t - cosh s) ^ (-(1 / 2) : ℝ) * sinh t) • F t := by
  have ha : ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  have h2 : roundSphereVolume (1 - 1) * 2 ^ (-(1 / 2) : ℝ) = √2 := by
    rw [Nat.sub_self, roundSphereVolume_zero, rpow_neg zero_le_two, ← sqrt_eq_rpow]
    have h := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
    have hs : √2 ≠ 0 := by positivity
    field_simp
    linarith
  rw [abelTransform_eq_integral_Ioi_abs one_ne_zero, ha, h2]

/-- *The Abel transform of hyperbolic three-space* ($`m = 2`):
$`\mathcal{A}F(s) = 2\pi \int_{\cosh s}^\infty F(\operatorname{arcosh}(u)) \, du`. -/
theorem abelTransform_two (F : ℝ → E) (s : ℝ) :
    abelTransform 2 F s = (2 * π) • ∫ u in Ioi (cosh s), F (arcosh u) := by
  have ha : ((2 : ℕ) : ℝ) / 2 - 1 = 0 := by norm_num
  simp_rw [abelTransform_eq_integral_Ioi_cosh two_ne_zero, ha, rpow_zero, one_smul, mul_one,
    Nat.add_one_sub_one, roundSphereVolume_one]

/-- On $`\mathbb{H}^3` the radial function $`e^{-\operatorname{cosh}(t)}` has Abel transform
$`2\pi e^{-\cosh s}`. -/
theorem abelTransform_two_exp_neg_cosh (s : ℝ) :
    abelTransform 2 (fun t ↦ exp (-cosh t)) s = 2 * π * exp (-cosh s) := by
  rw [abelTransform_two, smul_eq_mul, ← integral_exp_neg_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [cosh_arcosh ((one_le_cosh s).trans (le_of_lt hu))]

end TauCeti
