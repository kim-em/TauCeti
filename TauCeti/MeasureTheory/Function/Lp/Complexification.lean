/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex Lebesgue spaces as complexifications of real ones

Every complex function is $`f + i g` for real functions $`f` and $`g`, its real and imaginary parts,
and $`f + i g` lies in $`L^p(\mu; \mathbb{C})` exactly when $`f` and $`g` lie in
$`L^p(\mu; \mathbb{R})`. So $`L^p(\mu; \mathbb{C})` is the complexification of
$`L^p(\mu; \mathbb{R})`. This file records it as the continuous complex-linear equivalence
{forward}`MeasureTheory.Lp.complexificationEquiv` from the $`L^2` complexification
$`\operatorname{WithLp}(2, \operatorname{Complexification}(L^p(\mu; \mathbb{R})))` of
{module}`TauCeti.Analysis.InnerProductSpace.Complexification`, sending $`f + i g` to the complex
function $`f + i g`. Its inverse takes the real and imaginary parts
({forward}`MeasureTheory.Lp.complexificationEquiv_symm_apply`).

Composed with the complexification {name}`ContinuousLinearMap.complexifyL2` of a bounded real
operator $`T` from $`X` to $`L^p(\mu; \mathbb{R})`, it turns $`T` into the complex-linear operator
$`x + i y \mapsto T x + i T y` from the $`L^2` complexification of $`X` into
$`L^p(\mu; \mathbb{C})`. This is how a real space of functions, given with its inclusion into
$`L^p(\mu; \mathbb{R})`, becomes a complex space of complex functions.

The equivalence is not isometric for $`p \ne 2`: the $`L^2` complexification carries the norm
$`\sqrt{\|f\|_p^2 + \|g\|_p^2}`, which is within a factor $`\sqrt{2}` of $`\|f + i g\|_p`
({forward}`MeasureTheory.Lp.norm_complexificationEquiv_le`,
{forward}`MeasureTheory.Lp.norm_complexificationEquiv_symm_le`).

## Main declarations

* {forward}`MeasureTheory.Lp.complexificationEquiv`: the continuous $`\mathbb{C}`-linear equivalence
  $`\operatorname{WithLp}_2(\operatorname{Complexification}(L^p(\mu; \mathbb{R})))
  \simeq_{L[\mathbb{C}]} L^p(\mu; \mathbb{C})`.
* {forward}`MeasureTheory.Lp.complexificationEquiv_apply` and
  {forward}`MeasureTheory.Lp.coeFn_complexificationEquiv`: it sends $`f + i g` to $`f + i g`, as an
  element of $`L^p` and almost everywhere.
* {forward}`MeasureTheory.Lp.reCLM_compLp_complexificationEquiv` and
  {forward}`MeasureTheory.Lp.imCLM_compLp_complexificationEquiv`: the real and imaginary parts of
  the image of $`f + i g` are $`f` and $`g`.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} {_ : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α} [Fact (1 ≤ p)]

/-- The complex-linear map $`f + i g \mapsto f + i g` from the $`L^2` complexification of
$`L^p(\mu; \mathbb{R})` to $`L^p(\mu; \mathbb{C})`. -/
private def ofComplexificationₗ : WithLp 2 (Complexification (Lp ℝ p μ)) →ₗ[ℂ] Lp ℂ p μ where
  toFun z := (RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.re +
    Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.im
  map_add' z w := by
    simp only [ofLp_add, Complexification.add_re, Complexification.add_im, map_add, smul_add]
    abel
  map_smul' c z := by
    simp only [ofLp_smul, Complexification.smul_re, Complexification.smul_im, map_sub, map_add,
      map_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> simp only [Complex.coe_algebraMap]
    · ring
    · linear_combination (-(c.im : ℂ)) * Complex.I_sq

/-- The complex-linear map $`F \mapsto \operatorname{Re} F + i \operatorname{Im} F` from
$`L^p(\mu; \mathbb{C})` to the $`L^2` complexification of $`L^p(\mu; \mathbb{R})`. -/
private def toComplexificationₗ : Lp ℂ p μ →ₗ[ℂ] WithLp 2 (Complexification (Lp ℝ p μ)) where
  toFun F := toLp 2 ⟨(RCLike.reCLM (K := ℂ)).compLpL p μ F,
    (RCLike.imCLM (K := ℂ)).compLpL p μ F⟩
  map_add' F G := by
    apply ofLp_injective 2
    ext <;> simp
  map_smul' c F := by
    apply ofLp_injective 2
    ext
    · simp [Lp.reCLM_compLp_smul]
    · simp [Lp.imCLM_compLp_smul, add_comm]

/-- The map $`f + i g \mapsto f + i g` is bounded with constant $`\sqrt{2}`. -/
private theorem norm_ofComplexificationₗ_le (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    ‖ofComplexificationₗ z‖ ≤ √2 * ‖z‖ := by
  have hre : ‖(RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.re‖ = ‖z.ofLp.re‖ := by
    simp
  have him : ‖Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.im‖ = ‖z.ofLp.im‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    simp
  have hsq := complexification_norm_sq_eq z
  refine (norm_add_le _ _).trans ?_
  rw [hre, him]
  -- `(a + b)² ≤ 2 (a² + b²)`.
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two, hsq]
  nlinarith [sq_nonneg (‖z.ofLp.re‖ - ‖z.ofLp.im‖)]

/-- The map $`F \mapsto \operatorname{Re} F + i \operatorname{Im} F` is bounded with constant
$`\sqrt{2}`. -/
private theorem norm_toComplexificationₗ_le (F : Lp ℂ p μ) :
    ‖toComplexificationₗ F‖ ≤ √2 * ‖F‖ := by
  have hsq := complexification_norm_sq_eq (toComplexificationₗ F)
  have hre : ‖(toComplexificationₗ F).ofLp.re‖ ≤ ‖F‖ := Lp.norm_reCLM_compLp_le F
  have him : ‖(toComplexificationₗ F).ofLp.im‖ ≤ ‖F‖ := Lp.norm_imCLM_compLp_le F
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two, hsq]
  nlinarith [norm_nonneg (toComplexificationₗ F).ofLp.re,
    norm_nonneg (toComplexificationₗ F).ofLp.im]

/-- $`f + i g \mapsto f + i g` is a left inverse of
$`F \mapsto \operatorname{Re} F + i \operatorname{Im} F`. -/
private theorem ofComplexificationₗ_toComplexificationₗ (F : Lp ℂ p μ) :
    ofComplexificationₗ (toComplexificationₗ F) = F := by
  simp only [ofComplexificationₗ, toComplexificationₗ, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]
  exact Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM F

/-- $`F \mapsto \operatorname{Re} F + i \operatorname{Im} F` is a left inverse of
$`f + i g \mapsto f + i g`. -/
private theorem toComplexificationₗ_ofComplexificationₗ
    (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    toComplexificationₗ (ofComplexificationₗ z) = z := by
  apply ofLp_injective 2
  ext <;> simp [ofComplexificationₗ, toComplexificationₗ, Lp.reCLM_compLp_smul,
    Lp.imCLM_compLp_smul, RCLike.reCLM_comp_ofRealCLM, RCLike.imCLM_comp_ofRealCLM]

variable (p μ) in
/-- *$`L^p(\mu; \mathbb{C})` is the complexification of $`L^p(\mu; \mathbb{R})`*: the continuous
complex-linear equivalence from the $`L^2` complexification of $`L^p(\mu; \mathbb{R})` to
$`L^p(\mu; \mathbb{C})` sending $`f + i g` to the complex function $`f + i g`. Its inverse takes the
real and imaginary parts. -/
def complexificationEquiv : WithLp 2 (Complexification (Lp ℝ p μ)) ≃L[ℂ] Lp ℂ p μ :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { ofComplexificationₗ with
      invFun := toComplexificationₗ
      left_inv := toComplexificationₗ_ofComplexificationₗ
      right_inv := ofComplexificationₗ_toComplexificationₗ }
    (√2) (√2) norm_ofComplexificationₗ_le norm_toComplexificationₗ_le

/-- {name}`MeasureTheory.Lp.complexificationEquiv` sends $`f + i g` to $`f + i g`. -/
theorem complexificationEquiv_apply (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    complexificationEquiv p μ z = (RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.re +
      Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.im := by
  -- Mathlib has no `apply` lemma for `LinearEquiv.toContinuousLinearEquivOfBounds`: its forward
  -- map is the underlying linear equivalence by definition.
  change ofComplexificationₗ z = _
  simp only [ofComplexificationₗ, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]

/-- The inverse of {name}`MeasureTheory.Lp.complexificationEquiv` takes the real and imaginary
parts. -/
@[simp]
theorem complexificationEquiv_symm_apply (F : Lp ℂ p μ) :
    (complexificationEquiv p μ).symm F =
      toLp 2 ⟨(RCLike.reCLM (K := ℂ)).compLp F, (RCLike.imCLM (K := ℂ)).compLp F⟩ := by
  -- As above, the inverse is the inverse of the underlying linear equivalence by definition.
  change toComplexificationₗ F = _
  simp only [toComplexificationₗ, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]

/-- The image of $`f + i g` under {name}`MeasureTheory.Lp.complexificationEquiv` is the function
$`x \mapsto f x + i g x`. -/
theorem coeFn_complexificationEquiv (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    complexificationEquiv p μ z =ᵐ[μ] fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * z.ofLp.im x := by
  rw [complexificationEquiv_apply]
  filter_upwards [Lp.coeFn_add ((RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.re)
      (Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.im),
    Lp.coeFn_smul Complex.I ((RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.im),
    (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp z.ofLp.re,
    (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp z.ofLp.im] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]
  simp

/-- The real part of the image of $`f + i g` under {name}`MeasureTheory.Lp.complexificationEquiv`
is $`f`. -/
@[simp]
theorem reCLM_compLp_complexificationEquiv (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    (RCLike.reCLM (K := ℂ)).compLp (complexificationEquiv p μ z) = z.ofLp.re := by
  have h := congrArg (fun w ↦ w.ofLp.re) ((complexificationEquiv p μ).symm_apply_apply z)
  simpa only [complexificationEquiv_symm_apply, ofLp_toLp] using h

/-- The imaginary part of the image of $`f + i g` under
{name}`MeasureTheory.Lp.complexificationEquiv` is $`g`. -/
@[simp]
theorem imCLM_compLp_complexificationEquiv (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    (RCLike.imCLM (K := ℂ)).compLp (complexificationEquiv p μ z) = z.ofLp.im := by
  have h := congrArg (fun w ↦ w.ofLp.im) ((complexificationEquiv p μ).symm_apply_apply z)
  simpa only [complexificationEquiv_symm_apply, ofLp_toLp] using h

/-- {name}`MeasureTheory.Lp.complexificationEquiv` multiplies norms by at most $`\sqrt{2}`. -/
theorem norm_complexificationEquiv_le (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    ‖complexificationEquiv p μ z‖ ≤ √2 * ‖z‖ :=
  norm_ofComplexificationₗ_le z

/-- The inverse of {name}`MeasureTheory.Lp.complexificationEquiv` multiplies norms by at most
$`\sqrt{2}`. -/
theorem norm_complexificationEquiv_symm_le (F : Lp ℂ p μ) :
    ‖(complexificationEquiv p μ).symm F‖ ≤ √2 * ‖F‖ :=
  norm_toComplexificationₗ_le F

end MeasureTheory.Lp
