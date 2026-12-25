/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.LinearAlgebra.Complex.Complexification
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Reflection
import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gaussian norm on the complexification of a real normed space

Let $`X` be a real normed space, $`\gamma_1, \gamma_2` independent standard real Gaussians and
$`0 < p < \infty`. On the complexification $`X_{\mathbb{C}} = X \oplus i X`
({name}`TauCeti.Complexification`) put

$`N_p(x + i y) = \|\gamma_1 x + \gamma_2 y\|_{L^p} / c_p`,  where $`c_p = \|\gamma_1\|_{L^p}`

(its value is {name}`TauCeti.Probability.eLpNorm_id_gaussianReal`).

The law of $`(\gamma_1, \gamma_2)` is the product
{lean}`(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)` on
$`\mathbb{R} \times \mathbb{R}`, which is invariant under rotations
({name}`ProbabilityTheory.IsGaussian.map_rotation_eq_self`). Since multiplying $`x + i y` by
$`c = \|c\| e^{i\theta}` replaces $`(\gamma_1, \gamma_2)` by $`\|c\|` times its rotation by
$`\theta`, this gives complex homogeneity, $`N_p(c (x + i y)) = \|c\| N_p(x + i y)`, for every
exponent. The reflection $`(\gamma_1, \gamma_2) \mapsto (\gamma_1, -\gamma_2)` preserves the law as
well, so $`2 \gamma_1 x` is a sum of two random vectors with the law of $`\gamma_1 x + \gamma_2 y`
and $`\gamma_1 x - \gamma_2 y`; for $`1 \le p < \infty`, Minkowski's inequality then gives

$`\max (\|x\|, \|y\|) \le N_p(x + i y) \le \|x\| + \|y\|`.

Hence $`N_p` is a complex norm on $`X_{\mathbb{C}}` extending the norm of $`X`
({forward}`TauCeti.Complexification.gaussianPairNorm_ofReal`), equivalent to the product norm on
$`X \times X` and complete when $`X` is. For $`X = \mathbb{R}` it is the modulus of $`x + i y`
({forward}`TauCeti.Complexification.gaussianPairNorm_eq_sqrt_sq_add_sq`).

These Gaussian norms are the fibre norms used to complexify a bounded real operator on a Bochner
space $`L^p(\mu; X)` without changing its norm: applied to the real Gaussian combinations
$`\gamma_1 f + \gamma_2 g`, the operator acts coordinatewise and Fubini's theorem compares the
resulting mixed norms.

## Main definitions

* {forward}`TauCeti.Complexification.gaussianPairNorm` applied to $`p` and $`z`: the Gaussian norm
  $`N_p(z)`.
* {forward}`TauCeti.Complexification.gaussianPairAddGroupNorm`: $`N_p` as an {name}`AddGroupNorm` on
  {forward_lean}`TauCeti.Complexification X`, for $`1 \le p < \infty`.

## Main results

* {forward}`TauCeti.Complexification.gaussianPairNorm_smul`: complex homogeneity.
* {forward}`TauCeti.Complexification.gaussianPairNorm_add_le`: the triangle inequality.
* {forward}`TauCeti.Complexification.norm_re_le_gaussianPairNorm`,
  {forward}`TauCeti.Complexification.norm_im_le_gaussianPairNorm` and
  {forward}`TauCeti.Complexification.gaussianPairNorm_le_norm_re_add_norm_im`: comparison with the
  coordinates.
* {forward}`TauCeti.Complexification.completeSpace_gaussianPairAddGroupNorm`: completeness.
* {forward}`TauCeti.Complexification.lintegral_eLpNorm_gaussianPair_rpow`: the mixed-norm identity
  $`\mathbb{E} \|\gamma_1 f + \gamma_2 g\|_{L^p(\mu)}^p = c_p^p \|s \mapsto N_p(f(s) + i g(s))\|_{L^p(\mu)}^p`.
* {forward}`ContinuousLinearMap.eLpNorm_gaussianPairNorm_le` and
  {forward}`ContinuousLinearMap.isLeast_opNNNorm_gaussianPairNorm`: for a bounded real operator $`T`
  from a subspace of $`L^p(\mu; X)` to $`L^p(\nu; Y)`, the coordinatewise extension
  $`f + i g \mapsto T f + i T g` is bounded for the Gaussian fibre norms, with least constant
  $`\|T\|`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, Chapter 2 (operators on Bochner spaces).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (eLpNorm_id_gaussianReal_lt_top eLpNorm_id_gaussianReal_ne_zero
  toReal_eLpNorm_id_gaussianReal_pos)
open scoped ENNReal NNReal

namespace TauCeti.Complexification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Gaussian norm $`N_p(x + i y) = \|\gamma_1 x + \gamma_2 y\|_{L^p} / \|\gamma_1\|_{L^p}` on
the complexification of a real normed space, where $`\gamma_1, \gamma_2` are independent standard
real Gaussians. It is a complex norm for $`1 \le p < \infty`
({forward}`TauCeti.Complexification.gaussianPairAddGroupNorm`). -/
def gaussianPairNorm (p : ℝ≥0∞) (z : Complexification X) : ℝ :=
  (eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1))).toReal /
    (eLpNorm id p (gaussianReal 0 1)).toReal

theorem gaussianPairNorm_def (p : ℝ≥0∞) (z : Complexification X) :
    gaussianPairNorm p z =
      (eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
          ((gaussianReal 0 1).prod (gaussianReal 0 1))).toReal /
        (eLpNorm id p (gaussianReal 0 1)).toReal :=
  (rfl)

/-! ### Gaussian combinations -/

section Combination

variable {p : ℝ≥0∞}

private theorem aestronglyMeasurable_gaussianPair (x y : X) :
    AEStronglyMeasurable (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (by fun_prop : Continuous fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y).aestronglyMeasurable

private theorem eLpNorm_fst_smul (x : X) (p : ℝ≥0∞) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      eLpNorm id p (gaussianReal 0 1) * ‖x‖ₑ := by
  rw [measurable_fst.aestronglyMeasurable.eLpNorm_smul_const x p]
  exact congrArg (· * ‖x‖ₑ)
    (eLpNorm_comp_measurePreserving aestronglyMeasurable_id measurePreserving_fst)

private theorem eLpNorm_snd_smul (y : X) (p : ℝ≥0∞) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.2 • y) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      eLpNorm id p (gaussianReal 0 1) * ‖y‖ₑ := by
  rw [measurable_snd.aestronglyMeasurable.eLpNorm_smul_const y p]
  exact congrArg (· * ‖y‖ₑ)
    (eLpNorm_comp_measurePreserving aestronglyMeasurable_id measurePreserving_snd)

private theorem eLpNorm_gaussianPair_lt_top (hp : p ≠ ⊤) (x y : X) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) < ⊤ := by
  have hx : eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) <
      ⊤ := by
    rw [eLpNorm_fst_smul]
    exact ENNReal.mul_lt_top (eLpNorm_id_gaussianReal_lt_top 0 1 hp) eNorm_lt_top
  have hy : eLpNorm (fun a : ℝ × ℝ ↦ a.2 • y) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) <
      ⊤ := by
    rw [eLpNorm_snd_smul]
    exact ENNReal.mul_lt_top (eLpNorm_id_gaussianReal_lt_top 0 1 hp) eNorm_lt_top
  exact eLpNorm_add_lt_top hx hy

/-- Multiplication by $`c = \|c\| e^{i\theta}` replaces the Gaussian pair by $`\|c\|` times its
rotation by $`\theta`, which has the same law up to the factor $`\|c\|`. -/
private theorem eLpNorm_gaussianPair_smul (p : ℝ≥0∞) (c : ℂ) (z : Complexification X) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • (c • z).re + a.2 • (c • z).im) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ‖c‖ₑ * eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set θ := Complex.arg c
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1)
      (by simp [integral_id_gaussianReal]) θ⟩
  have hfun : (fun a : ℝ × ℝ ↦ a.1 • (c • z).re + a.2 • (c • z).im) =
      ‖c‖ • ((fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) ∘ ContinuousLinearMap.rotation θ) := by
    funext a
    simp only [smul_re, smul_im, ← Complex.norm_mul_cos_arg c, ← Complex.norm_mul_sin_arg c,
      Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.rotation_apply, smul_eq_mul, θ]
    module
  rw [hfun, eLpNorm_const_smul, eNorm_norm,
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_gaussianPair z.re z.im) hrot]

/-- For $`1 \le p`, the $`L^p` norm of $`\gamma_1 x` is at most that of $`\gamma_1 x + \gamma_2 y`.
-/
private theorem eLpNorm_fst_smul_le (hp : 1 ≤ p) (x y : X) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  exact eLpNorm_le_eLpNorm_add_of_measurePreserving hp
    ((MeasurePreserving.id (gaussianReal 0 1)).prod
      (Measure.measurePreserving_neg (gaussianReal 0 1)))
    (.of_forall fun _ ↦ rfl) (.of_forall fun a ↦ by simp)

end Combination

/-! ### The Gaussian norm -/

section Norm

variable {p : ℝ≥0∞}

theorem gaussianPairNorm_nonneg (p : ℝ≥0∞) (z : Complexification X) :
    0 ≤ gaussianPairNorm p z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

@[simp]
theorem gaussianPairNorm_zero (p : ℝ≥0∞) : gaussianPairNorm p (0 : Complexification X) = 0 := by
  simp [gaussianPairNorm_def]

/-- The Gaussian norm is complex homogeneous, for every exponent. -/
@[simp]
theorem gaussianPairNorm_smul (p : ℝ≥0∞) (c : ℂ) (z : Complexification X) :
    gaussianPairNorm p (c • z) = ‖c‖ * gaussianPairNorm p z := by
  rw [gaussianPairNorm_def, eLpNorm_gaussianPair_smul, ENNReal.toReal_mul, toReal_eNorm,
    mul_div_assoc, ← gaussianPairNorm_def]

@[simp]
theorem gaussianPairNorm_neg (p : ℝ≥0∞) (z : Complexification X) :
    gaussianPairNorm p (-z) = gaussianPairNorm p z := by
  rw [← neg_one_smul ℂ z, gaussianPairNorm_smul, norm_neg, norm_one, one_mul]

/-- Conjugation preserves the Gaussian norm. -/
@[simp] theorem gaussianPairNorm_conj (p : ℝ≥0∞) (z : Complexification X) :
    gaussianPairNorm p (conj X z) = gaussianPairNorm p z := by
  have h := eLpNorm_comp_measurePreserving (aestronglyMeasurable_gaussianPair z.re z.im)
    ((MeasurePreserving.id (gaussianReal 0 1)).prod
      (Measure.measurePreserving_neg (gaussianReal 0 1))) (p := p)
  simpa [gaussianPairNorm_def, Function.comp_def] using congrArg
      (fun a : ℝ≥0∞ ↦ a.toReal / (eLpNorm id p (gaussianReal 0 1)).toReal) h

/-- The Gaussian norm extends the norm of {lean}`X`. -/
@[simp]
theorem gaussianPairNorm_ofReal (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (x : X) :
    gaussianPairNorm p (ofReal x) = ‖x‖ := by
  simp only [gaussianPairNorm_def, ofReal_re, ofReal_im, smul_zero, add_zero, eLpNorm_fst_smul,
    ENNReal.toReal_mul, toReal_eNorm]
  rw [mul_div_cancel_left₀ _ (toReal_eLpNorm_id_gaussianReal_pos 0 one_ne_zero hp₀ hp).ne']

/-- The triangle inequality for the Gaussian norm, by Minkowski's inequality in $`L^p`. -/
theorem gaussianPairNorm_add_le (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z w : Complexification X) :
    gaussianPairNorm p (z + w) ≤ gaussianPairNorm p z + gaussianPairNorm p w := by
  simp only [gaussianPairNorm_def, ← add_div, add_re, add_im]
  gcongr
  refine ENNReal.toReal_le_add ?_ (eLpNorm_gaussianPair_lt_top hfin _ _).ne
    (eLpNorm_gaussianPair_lt_top hfin _ _).ne
  have hfun : (fun a : ℝ × ℝ ↦ a.1 • (z.re + w.re) + a.2 • (z.im + w.im)) =
      (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) + fun a : ℝ × ℝ ↦ a.1 • w.re + a.2 • w.im := by
    funext a
    simp only [Pi.add_apply, smul_add]
    abel
  rw [hfun]
  exact eLpNorm_add_le hp

/-- For $`1 \le p < \infty`, the Gaussian norm dominates the norm of the real part. -/
theorem norm_re_le_gaussianPairNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z : Complexification X) :
    ‖z.re‖ ≤ gaussianPairNorm p z := by
  have hc := toReal_eLpNorm_id_gaussianReal_pos 0 one_ne_zero (zero_lt_one.trans_le hp).ne' hfin
  rw [gaussianPairNorm_def, le_div_iff₀ hc]
  have h := ENNReal.toReal_mono (eLpNorm_gaussianPair_lt_top hfin z.re z.im).ne
    (eLpNorm_fst_smul_le hp z.re z.im)
  rwa [eLpNorm_fst_smul, ENNReal.toReal_mul, toReal_eNorm, mul_comm] at h

/-- For $`1 \le p < \infty`, the Gaussian norm dominates the norm of the imaginary part. -/
theorem norm_im_le_gaussianPairNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z : Complexification X) :
    ‖z.im‖ ≤ gaussianPairNorm p z := by
  simpa [smul_re] using norm_re_le_gaussianPairNorm hp hfin (Complex.I • z)

/-- For $`1 \le p < \infty`, the Gaussian norm of $`x + i y` is at most $`\|x\| + \|y\|`. -/
theorem gaussianPairNorm_le_norm_re_add_norm_im (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    (z : Complexification X) :
    gaussianPairNorm p z ≤ ‖z.re‖ + ‖z.im‖ := by
  have hc := toReal_eLpNorm_id_gaussianReal_pos 0 one_ne_zero (zero_lt_one.trans_le hp).ne' hfin
  rw [gaussianPairNorm_def, div_le_iff₀ hc]
  have hlt := (eLpNorm_id_gaussianReal_lt_top 0 1 hfin).ne
  have h : eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      eLpNorm id p (gaussianReal 0 1) * ‖z.re‖ₑ + eLpNorm id p (gaussianReal 0 1) * ‖z.im‖ₑ := by
    rw [← eLpNorm_fst_smul, ← eLpNorm_snd_smul]
    exact eLpNorm_add_le hp
  have h' := ENNReal.toReal_le_add h (ENNReal.mul_ne_top hlt eNorm_ne_top)
    (ENNReal.mul_ne_top hlt eNorm_ne_top)
  simp only [ENNReal.toReal_mul, toReal_eNorm] at h'
  linarith

/-- For $`1 \le p < \infty`, the Gaussian norm of $`x + i y` is at most $`2 \cdot \max \|x\| \|y\|`.
-/
theorem gaussianPairNorm_le_two_mul_max (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z : Complexification X) :
    gaussianPairNorm p z ≤ 2 * max ‖z.re‖ ‖z.im‖ :=
  (gaussianPairNorm_le_norm_re_add_norm_im hp hfin z).trans <| by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- For the complexification of $`\mathbb{R}`, the Gaussian norm of $`x + i y` is the modulus
$`\sqrt{x^2 + y^2}`. -/
theorem gaussianPairNorm_eq_sqrt_sq_add_sq (hp₀ : p ≠ 0) (hp : p ≠ ⊤)
    (z : Complexification ℝ) :
    gaussianPairNorm p z = √(z.re ^ 2 + z.im ^ 2) := by
  have hz : z = (⟨z.re, z.im⟩ : ℂ) • ofReal (1 : ℝ) := by
    ext <;> simp [smul_re, smul_im]
  rw [hz, gaussianPairNorm_smul, gaussianPairNorm_ofReal hp₀ hp, norm_one, mul_one,
    Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
  simp

/-- The Gaussian norm $`N_p` on the complexification, for $`1 \le p < \infty`, as an additive group
norm. It is complex homogeneous ({name}`TauCeti.Complexification.gaussianPairNorm_smul`). -/
def gaussianPairAddGroupNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) : AddGroupNorm (Complexification X) where
  toFun := gaussianPairNorm p
  map_zero' := gaussianPairNorm_zero p
  add_le' := gaussianPairNorm_add_le hp hfin
  neg' := gaussianPairNorm_neg p
  eq_zero_of_map_eq_zero' z hz := by
    ext
    · exact norm_le_zero_iff.1 (hz ▸ norm_re_le_gaussianPairNorm hp hfin z)
    · exact norm_le_zero_iff.1 (hz ▸ norm_im_le_gaussianPairNorm hp hfin z)

@[simp]
theorem coe_gaussianPairAddGroupNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    ⇑(gaussianPairAddGroupNorm (X := X) hp hfin) = gaussianPairNorm p :=
  (rfl)

/-- The complexification of a real Banach space is complete for the Gaussian norm, since the
Gaussian norm is equivalent to the product norm on $`X \times X`. -/
theorem completeSpace_gaussianPairAddGroupNorm [CompleteSpace X] (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    @CompleteSpace (Complexification X)
      (gaussianPairAddGroupNorm (X := X) hp hfin).toNormedAddCommGroup.toUniformSpace := by
  let _ := (gaussianPairAddGroupNorm (X := X) hp hfin).toNormedAddCommGroup
  -- The norm of `AddGroupNorm.toNormedAddCommGroup` is the underlying function by definition;
  -- Mathlib states no lemma for this, so `rfl` unfolds the instance.
  have hnorm (z : Complexification X) : ‖z‖ = gaussianPairNorm p z := rfl
  have hlip := AddMonoidHomClass.lipschitz_of_bound (equivProdLm X) 1 fun z ↦ by
    rw [one_mul, hnorm, equivProdLm_apply, Prod.norm_def]
    exact max_le (norm_re_le_gaussianPairNorm hp hfin z) (norm_im_le_gaussianPairNorm hp hfin z)
  have hanti := AddMonoidHomClass.antilipschitz_of_bound (equivProdLm X) (K := 2) fun z ↦ by
    rw [hnorm, equivProdLm_apply, Prod.norm_def, NNReal.coe_ofNat]
    exact gaussianPairNorm_le_two_mul_max hp hfin z
  exact (completeSpace_congr (e := (equivProdLm X).toEquiv)
    (hanti.isUniformEmbedding hlip.uniformContinuous)).2 inferInstance


/-- The Gaussian norm of $`x + i y` depends continuously on $`(x, y)`. -/
theorem continuous_gaussianPairNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    Continuous fun q : X × X ↦ gaussianPairNorm p ⟨q.1, q.2⟩ := by
  refine (LipschitzWith.of_dist_le_mul fun q q' ↦ ?_).continuous (K := 2)
  have h := abs_sub_map_le_sub (gaussianPairAddGroupNorm (X := X) hp hfin) ⟨q.1, q.2⟩ ⟨q'.1, q'.2⟩
  rw [coe_gaussianPairAddGroupNorm] at h
  refine (h.trans (gaussianPairNorm_le_two_mul_max hp hfin _)).trans_eq ?_
  rw [sub_re, sub_im, ← dist_eq_norm, ← dist_eq_norm, NNReal.coe_ofNat, Prod.dist_eq]

end Norm

/-! ### Mixed norms and the complexification of operators

Write $`c_p = \|\gamma_1\|_{L^p}`. For functions $`f, g : S \to X`, Tonelli's theorem identifies the
$`p`-th power of the $`L^p(\mu)` norm of $`s \mapsto N_p(f s + i g s)`, multiplied by $`c_p^p`, with
the average over the Gaussian pair $`(a_1, a_2)` of $`\|a_1 f + a_2 g\|_{L^p(\mu)}^p`. A bounded
real-linear $`T` with values in $`L^p(\nu; Y)` maps $`a_1 f + a_2 g` to $`a_1 T f + a_2 T g`, so its
complexification has the same bound for the Gaussian fibre norms. -/

section Operator

variable {S R Y : Type*} [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞}

/-- $`c_p^p` times the {lean}`p`-th power of the Gaussian norm of $`x + i y` is the {lean}`p`-th
moment of $`\gamma_1 x + \gamma_2 y`. -/
private theorem rpow_mul_eNorm_gaussianPairNorm_rpow (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (x y : X) :
    eLpNorm id p (gaussianReal 0 1) ^ p.toReal *
        ‖gaussianPairNorm p (⟨x, y⟩ : Complexification X)‖ₑ ^ p.toReal =
      eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ^ p.toReal := by
  have hc := toReal_eLpNorm_id_gaussianReal_pos 0 one_ne_zero hp₀ hp
  have hcne := eLpNorm_id_gaussianReal_ne_zero 0 one_ne_zero hp₀
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    Real.eNorm_of_nonneg (gaussianPairNorm_nonneg p _), gaussianPairNorm_def,
    ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_toReal (eLpNorm_gaussianPair_lt_top hp x y).ne,
    ENNReal.ofReal_toReal (eLpNorm_id_gaussianReal_lt_top 0 1 hp).ne,
    ENNReal.mul_div_cancel hcne (eLpNorm_id_gaussianReal_lt_top 0 1 hp).ne]

/-- *Mixed norms of Gaussian combinations.* For a.e. strongly measurable $`f, g : S \to X`, the
average over the Gaussian pair $`(a_1, a_2)` of $`\|a_1 f + a_2 g\|_{L^p(\mu)}^p` is $`c_p^p` times
the {lean}`p`-th power of the $`L^p(\mu)` norm of $`s \mapsto N_p(f s + i g s)`, where
$`c_p = \|\gamma_1\|_{L^p}`. -/
theorem lintegral_eLpNorm_gaussianPair_rpow [SFinite μ] (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    {f g : S → X} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ a, eLpNorm (fun s ↦ a.1 • f s + a.2 • g s) p μ ^ p.toReal
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      eLpNorm id p (gaussianReal 0 1) ^ p.toReal *
        eLpNorm (fun s ↦ gaussianPairNorm p (⟨f s, g s⟩ : Complexification X)) p μ ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- Stated without an expected type, which would make unification unfold `gaussianPairNorm`.
  have hN := (continuous_gaussianPairNorm (X := X) hp hfin).comp_aestronglyMeasurable
    (hf.prodMk hg)
  dsimp only at hN
  have hprod : AEMeasurable
      (Function.uncurry fun (s : S) (a : ℝ × ℝ) ↦ ‖a.1 • f s + a.2 • g s‖ₑ ^ p.toReal)
      (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    have hfst : AEStronglyMeasurable (fun q : S × (ℝ × ℝ) ↦ q.2.1)
        (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by fun_prop
    have hsnd : AEStronglyMeasurable (fun q : S × (ℝ × ℝ) ↦ q.2.2)
        (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by fun_prop
    exact ((hfst.smul hf.comp_fst).add (hsnd.smul hg.comp_fst)).eNorm.pow_const _
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hfin hN,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (eLpNorm_id_gaussianReal_lt_top 0 1 hfin).ne)]
  simp_rw [rpow_mul_eNorm_gaussianPairNorm_rpow hp₀ hfin, ← lintegral_rpow_enorm_eq_eLpNorm_rpow
    hp₀ hfin (aestronglyMeasurable_gaussianPair _ _)]
  rw [lintegral_lintegral_swap hprod]
  refine lintegral_congr fun a ↦ ?_
  exact (lintegral_rpow_enorm_eq_eLpNorm_rpow (f := fun s ↦ a.1 • f s + a.2 • g s) hp₀ hfin
    ((hf.const_smul a.1).add (hg.const_smul a.2))).symm

end Operator

end TauCeti.Complexification

namespace ContinuousLinearMap

open TauCeti TauCeti.Complexification

variable {X Y S R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Gaussian fibre norms of $`u + i 0` have $`L^p` norm {lean}`‖u‖ₑ`. -/
private theorem eLpNorm_gaussianPairNorm_mk_zero {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace W] {m : Measure W} (hp : p ≠ ⊤) (u : Lp E p m) :
    eLpNorm (fun s ↦ gaussianPairNorm p (⟨u s, (0 : Lp E p m) s⟩ : Complexification E)) p m =
      ‖u‖ₑ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.eNorm_def, ← eLpNorm_norm (u : W → E) (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_zero E p m] with s hs
  rw [hs, Pi.zero_apply, ← gaussianPairNorm_ofReal hp₀ hp (u s)]
  congr 1
  ext <;> simp

/-- In $`L^p`, the combination $`a_1 T f + a_2 T g` is $`T(a_1 f + a_2 g)`, so its norm is at most
$`\|T\| \|a_1 f + a_2 g\|`. -/
private theorem eLpNorm_smul_add_smul_apply_le {M : Submodule ℝ (Lp X p μ)}
    (T : M →L[ℝ] Lp Y p ν) (f g : M) (a : ℝ × ℝ) :
    eLpNorm (fun t ↦ a.1 • T f t + a.2 • T g t) p ν ≤
      ‖T‖ₑ * eLpNorm (fun s ↦ a.1 • (f : Lp X p μ) s + a.2 • (g : Lp X p μ) s) p μ := by
  rw [Lp.eLpNorm_smul_add_smul_coeFn, Lp.eLpNorm_smul_add_smul_coeFn, ← map_smul, ← map_smul,
    ← map_add, ← Submodule.coe_smul, ← Submodule.coe_smul, ← Submodule.coe_add,
    Submodule.eNorm_coe]
  exact T.le_opENorm _

/-- *Complexification of a bounded real operator on Bochner spaces.* Let {lean}`T` be a bounded real
operator from a subspace {lean}`M` of $`L^p(\mu; X)` to $`L^p(\nu; Y)`, $`1 \le p < \infty`. For the
Gaussian fibre norms $`N_p` on the complexifications, the coordinatewise extension
$`f + i g \mapsto T f + i T g` has norm at most $`\|T\|`. -/
theorem eLpNorm_gaussianPairNorm_le [SFinite μ] [SFinite ν] (hp : p ≠ ⊤)
    {M : Submodule ℝ (Lp X p μ)} (T : M →L[ℝ] Lp Y p ν) (f g : M) :
    eLpNorm (fun t ↦ gaussianPairNorm p (⟨T f t, T g t⟩ : Complexification Y)) p ν ≤
      ‖T‖ₑ * eLpNorm (fun s ↦
        gaussianPairNorm p (⟨(f : Lp X p μ) s, (g : Lp X p μ) s⟩ : Complexification X)) p μ := by
  have hp₁ : 1 ≤ p := Fact.out
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₁).ne' hp
  have hlt := eLpNorm_id_gaussianReal_lt_top 0 1 hp
  set c := eLpNorm id p (gaussianReal 0 1) ^ p.toReal
  have hc₀ : c ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2
    (eLpNorm_id_gaussianReal_ne_zero 0 one_ne_zero (zero_lt_one.trans_le hp₁).ne')) hlt.ne).ne'
  have hc₁ : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hlt.ne
  rw [← ENNReal.rpow_le_rpow_iff hP, ← ENNReal.mul_le_mul_iff_right hc₀ hc₁,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, mul_left_comm,
    ← lintegral_eLpNorm_gaussianPair_rpow hp₁ hp (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _),
    ← lintegral_eLpNorm_gaussianPair_rpow hp₁ hp (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      eNorm_ne_top)]
  refine lintegral_mono fun a ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  gcongr
  exact T.eLpNorm_smul_add_smul_apply_le f g a

/-- *The complexified operator has the same norm.* For a bounded real operator {lean}`T` from a
subspace {lean}`M` of $`L^p(\mu; X)` to $`L^p(\nu; Y)`, $`1 \le p < \infty`, the least constant in
the bound of {name}`ContinuousLinearMap.eLpNorm_gaussianPairNorm_le` for the Gaussian fibre norms is
$`\|T\|`.
-/
theorem isLeast_opNNNorm_gaussianPairNorm [SFinite μ] [SFinite ν] (hp : p ≠ ⊤)
    {M : Submodule ℝ (Lp X p μ)} (T : M →L[ℝ] Lp Y p ν) :
    IsLeast {C : ℝ≥0 | ∀ f g : M,
      eLpNorm (fun t ↦ gaussianPairNorm p (⟨T f t, T g t⟩ : Complexification Y)) p ν ≤
        C * eLpNorm (fun s ↦
          gaussianPairNorm p (⟨(f : Lp X p μ) s, (g : Lp X p μ) s⟩ : Complexification X)) p μ}
      ‖T‖₊ := by
  refine ⟨fun f g ↦ T.eLpNorm_gaussianPairNorm_le hp f g, fun C hC ↦ ?_⟩
  refine T.opNNNorm_le_bound C fun f ↦ ?_
  have h := hC f 0
  rw [map_zero] at h
  rw [Submodule.coe_zero, eLpNorm_gaussianPairNorm_mk_zero hp, eLpNorm_gaussianPairNorm_mk_zero hp,
    Submodule.eNorm_coe, eNorm_eq_nnNorm, eNorm_eq_nnNorm] at h
  exact_mod_cast h

end ContinuousLinearMap
