/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The operators $`\partial\operatorname{bar}` and $`\partial` on functions over an almost complex
manifold

Let $`j` be a smooth almost complex structure on a manifold $`M` and $`F` a complex normed space.
Functions $`M \to F` are the sections of the trivial bundle $`M \times F`, and their
$`\partial\operatorname{bar}`, $`\partial\operatorname{bar}(\sigma) = (d\sigma)^{0,1}`, is the
$`(0,1)`-part of the canonical connection of the trivial bundle. So it is a complex linear real
Cauchy–Riemann operator:
$`\partial\operatorname{bar}(g(\sigma)) = g \partial\operatorname{bar}(\sigma) + (\partial\operatorname{bar}(g)) \otimes \sigma`
for real valued $`g`. The complementary operator
$`\partial \sigma = d\sigma - \partial\operatorname{bar}(\sigma) = (d\sigma)^{1,0}` is also defined
here; its values are $`(1,0)`-forms. On a nonempty base with nontrivial tangent model and target, it
is not a real Cauchy–Riemann operator. On a complex normed space with multiplication by $`i` as its
almost complex structure, $`\partial\operatorname{bar}` and $`\partial` are the conjugate Wirtinger
derivative and the Wirtinger derivative.

## Main declarations

* {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction`: the operator
  $`\sigma \mapsto (d\sigma)^{0,1}` on $`F`-valued functions.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_dbarFunction`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_dbarFunction`: it is a
  complex linear real Cauchy–Riemann operator on the trivial bundle.
* {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_const_smul`: it commutes with
  multiplication by a constant scalar, such as a real or complex number, with no differentiability
  hypothesis.
* {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_smul`: the Leibniz rule
  $`\partial\operatorname{bar}(f(\sigma)) = f \partial\operatorname{bar}(\sigma) + (\partial\operatorname{bar}(f)) \otimes \sigma`
  for a complex valued function $`f`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.contMDiffCovariantDerivativeOn_dbarFunction`: it is
  smooth, sending $`C^{n + 1}` functions to $`C^n` one-forms.
* {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff_isPseudoholomorphicAt`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_eq_zero_iff`: its
  kernel at a point consists of the functions whose differential is complex linear there. Among the
  functions real differentiable at the point, these are the pseudoholomorphic functions, which on a
  complex manifold are the holomorphic ones; a function that is not differentiable there has zero
  differential and so also lies in the kernel.
* {forward}`TauCeti.SmoothAlmostComplexStructure.delFunction`: the operator
  $`\sigma \mapsto (d\sigma)^{1,0}` on $`F`-valued functions.
* {forward}`TauCeti.SmoothAlmostComplexStructure.delFunction_add_dbarFunction`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.delFunction_apply_almostComplex`:
  $`d\sigma = \partial \sigma + \partial\operatorname{bar}(\sigma)`, and $`\partial \sigma` is a
  $`(1,0)`-form.
* {forward}`TauCeti.SmoothAlmostComplexStructure.delFunction_smul`: the Leibniz rule for
  $`\partial`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_delFunction`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.contMDiffCovariantDerivativeOn_delFunction`:
  $`\partial` is a complex linear operator, and it is smooth.
* {forward}`TauCeti.SmoothAlmostComplexStructure.not_isRealCauchyRiemannOperator_delFunction`:
  $`\partial` is not a real Cauchy–Riemann operator on a nonempty manifold of positive dimension
  with nonzero target.
* {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.delFunction_ofComplexManifold_self_apply`: on a
  complex normed space with multiplication by $`i`, $`\partial\operatorname{bar}` and $`\partial`
  are the Wirtinger derivatives.

* {forward}`TauCeti.conjSMulForm`: the real-linear coefficient
  $`\xi \mapsto \operatorname{conj}(\xi) \cdot \eta` for a one-form $`\eta`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_dbarFunction_add_conjSMulForm`:
  $`\partial\operatorname{bar}(\sigma) + \operatorname{conj}(\sigma) \cdot \eta` is a real
  Cauchy–Riemann operator for every $`(0,1)`-form $`\eta`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.sectionComplexLinearPart_dbarFunction_add_conjSMulForm`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.antilinearPart_dbarFunction_add_conjSMulForm`: its
  complex part is $`\partial\operatorname{bar}` and its antilinear part is the conjugate
  coefficient.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_dbarFunction_add_conjSMulForm_iff`:
  this operator is complex linear exactly when $`\eta` vanishes everywhere.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1, Definition C.1.5 and Exercise C.1.7.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

section ConjugateCoefficient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The real-linear coefficient $`\xi \mapsto \operatorname{conj}(\xi) \cdot \eta(x)` for a
complex-valued one-form {lean}`η`. It takes values in continuous real linear forms on the tangent
space. -/
def conjSMulForm (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (x : M) :
    ℂ →L[ℝ] TangentSpace I x →L[ℝ] ℂ :=
  -- Real components use the existing real scalar action on tangent covectors; a direct
  -- complex `smulRight` would require an additional joint complex scalar-action instance.
  Complex.reCLM.smulRight (η x) - Complex.imCLM.smulRight (Complex.I • η x)

@[simp]
theorem conjSMulForm_apply (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (x : M) (ξ : ℂ) :
    conjSMulForm η x ξ = starRingEnd ℂ ξ • η x := by
  simp only [conjSMulForm, sub_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  simpa only [Complex.conj_re, Complex.conj_im, neg_smul, sub_eq_add_neg] using
    Complex.re_smul_add_im_smul (starRingEnd ℂ ξ) (η x)

/-- The coefficient $`\xi \mapsto \operatorname{conj}(\xi) \cdot \eta(x)` is complex antilinear. -/
theorem conjSMulForm_complex_I_smul (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (x : M) (ξ : ℂ) : conjSMulForm η x (Complex.I • ξ) = -(Complex.I • conjSMulForm η x ξ) := by
  ext v
  simp only [conjSMulForm_apply, smul_apply, _root_.neg_apply, smul_eq_mul, map_mul,
    Complex.conj_I]
  ring

end ConjugateCoefficient

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The operator $`\partial\operatorname{bar}(\sigma) = (d\sigma)^{0,1}` on functions
$`\sigma : M \to F` into a complex normed space, the sections of the trivial bundle $`M \times F`:
$`\partial\operatorname{bar}(\sigma)(v) = \frac{1}{2}(d\sigma(v) + i \cdot d\sigma(j(v)))`
({forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_apply`). It is the $`(0,1)`-part of the
canonical connection {name}`CovariantDerivative.trivial` of the trivial bundle. -/
def dbarFunction (σ : M → F) (x : M) : TangentSpace I x →L[ℝ] F :=
  j.zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x)

/-- $`\partial\operatorname{bar}(\sigma)` is the $`(0,1)`-part of the differential $`d\sigma`. -/
theorem dbarFunction_eq_zeroOnePart (σ : M → F) (x : M) :
    j.dbarFunction σ x = j.zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x) := by
  rw [dbarFunction]

/-- $`\partial\operatorname{bar}(\sigma)` at {lean}`x` depends only on the germ of {lean}`σ` at
{lean}`x`. -/
theorem _root_.Filter.EventuallyEq.dbarFunction_eq {σ₁ σ : M → F} {x : M} (h : σ₁ =ᶠ[𝓝 x] σ) :
    j.dbarFunction σ₁ x = j.dbarFunction σ x := by
  rw [dbarFunction_eq_zeroOnePart, dbarFunction_eq_zeroOnePart, h.mvfderiv_eq]

theorem dbarFunction_apply (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction σ x v =
      (2⁻¹ : ℝ) • (mvfderiv I σ x v + Complex.I • mvfderiv I σ x (j x v)) :=
  j.zeroOnePart_apply (V := Bundle.Trivial M F) _ v

/-- $`\partial\operatorname{bar}(\sigma)` is a $`(0,1)`-form:
$`\partial\operatorname{bar}(\sigma, j(v)) = -(i \cdot \partial\operatorname{bar}(\sigma, v))`. -/
@[simp]
theorem dbarFunction_apply_almostComplex (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction σ x (j x v) = -(Complex.I • j.dbarFunction σ x v) :=
  isZeroOneForm_iff.1 (j.isZeroOneForm_zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x)) v

/-- $`\partial\operatorname{bar}(\sigma)` vanishes at {lean}`x` exactly when the differential of
{lean}`σ` at {lean}`x` is complex linear: $`d\sigma(j(v)) = i \cdot d\sigma(v)`. -/
theorem dbarFunction_eq_zero_iff (σ : M → F) (x : M) :
    j.dbarFunction σ x = 0 ↔ ∀ v, mvfderiv I σ x (j x v) = Complex.I • mvfderiv I σ x v := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · -- The zero functional on the type synonym `TangentSpace I x` evaluates to `0`.
    have hv : (2⁻¹ : ℝ) • (mvfderiv I σ x v + Complex.I • mvfderiv I σ x (j x v)) = 0 :=
      (j.dbarFunction_apply σ x v).symm.trans (by rw [h]; rfl)
    rw [smul_eq_zero, add_eq_zero_iff_eq_neg] at hv
    rw [hv.resolve_left (by norm_num), smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      _root_.neg_neg]
  · rw [j.dbarFunction_apply σ x v, h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
      smul_zero, zero_apply]

/-- At a point where {lean}`σ` is differentiable, $`\partial\operatorname{bar}(\sigma)` vanishes
exactly when {lean}`σ` is pseudoholomorphic there, for the almost complex structure of the complex
normed space {lean}`F`. -/
theorem dbarFunction_eq_zero_iff_isPseudoholomorphicAt {σ : M → F} {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x) :
    j.dbarFunction σ x = 0 ↔ IsPseudoholomorphicAt j (ofComplexManifold F F) σ x := by
  -- `mvfderiv` reads `mfderiv` in the model space `F` through the identity `fromTangentSpace`.
  rw [dbarFunction_eq_zero_iff, isPseudoholomorphicAt_iff_mfderiv, and_iff_right hσ]
  exact forall_congr' fun v ↦ Eq.congr_right
    (ofComplexManifold_apply (E := F) (M := F) (σ x) (mvfderiv I σ x v)).symm

/-- $`\partial\operatorname{bar}` vanishes on constant functions. -/
@[simp]
theorem dbarFunction_const (c : F) (x : M) : j.dbarFunction (fun _ ↦ c) x = 0 := by
  rw [dbarFunction, mvfderiv_const, zeroOnePart_zero]

/-- $`\partial\operatorname{bar}` of a constant function vanishes on every tangent vector. Not
{attr}`@[simp]`: {tactic}`simp` proves it from {name}`dbarFunction_const` and {name}`zero_apply`,
but this form also rewrites applications to a vector of the model space that is only defeq to the
tangent space. -/
theorem dbarFunction_const_apply (c : F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction (fun _ ↦ c) x v = 0 := by
  rw [dbarFunction_const, zero_apply]

/-- $`\partial\operatorname{bar}` vanishes on the zero function. -/
@[simp]
theorem dbarFunction_zero (x : M) : j.dbarFunction (0 : M → F) x = 0 :=
  j.dbarFunction_const 0 x

/-- $`\partial\operatorname{bar}` on functions is additive on functions differentiable at the point.
-/
theorem dbarFunction_add {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.dbarFunction (σ + τ) x = j.dbarFunction σ x + j.dbarFunction τ x := by
  rw [dbarFunction, mvfderiv_add hσ hτ, zeroOnePart_add, dbarFunction, dbarFunction]

/-- $`\partial\operatorname{bar}` on functions commutes with multiplication by a constant scalar,
such as a real or a complex number. -/
@[simp]
theorem dbarFunction_const_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [SMulCommClass ℂ R F] [ContinuousConstSMul R F] (c : R) (σ : M → F)
    (x : M) : j.dbarFunction (c • σ) x = c • j.dbarFunction σ x := by
  rw [dbarFunction, dbarFunction, mvfderiv_const_smul_field]
  ext v
  simp only [zeroOnePart_apply, smul_apply, smul_add, smul_comm (2⁻¹ : ℝ) c,
    smul_comm Complex.I c]

/-- $`\partial\operatorname{bar}` on functions commutes with negation. -/
@[simp]
theorem dbarFunction_neg (σ : M → F) (x : M) : j.dbarFunction (-σ) x = -j.dbarFunction σ x := by
  simpa using j.dbarFunction_const_smul (-1 : ℝ) σ x

/-- $`\partial\operatorname{bar}` on functions commutes with subtraction of functions differentiable
at the point. -/
theorem dbarFunction_sub {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.dbarFunction (σ - τ) x = j.dbarFunction σ x - j.dbarFunction τ x := by
  rw [sub_eq_add_neg, dbarFunction_add j hσ hτ.neg, dbarFunction_neg, sub_eq_add_neg]

/-- The Leibniz rule for $`\partial\operatorname{bar}` on functions:
$`\partial\operatorname{bar}(f(\sigma)) = f \partial\operatorname{bar}(\sigma) + (\partial\operatorname{bar}(f)) \otimes \sigma`
for a complex valued function {lean}`f`, at a point where {lean}`f` and {lean}`σ` are
differentiable. -/
theorem dbarFunction_smul {f : M → ℂ} {σ : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x) :
    j.dbarFunction (f • σ) x =
      f x • j.dbarFunction σ x + (j.dbarFunction f x).smulRight (σ x) := by
  rw [dbarFunction, dbarFunction, dbarFunction, mvfderiv_smul_algebra hf hσ, zeroOnePart_add,
    zeroOnePart_complex_smul, add_right_inj]
  ext v
  simp only [zeroOnePart_apply, ContinuousLinearMap.smulRight_apply, add_smul, smul_assoc]

/-- $`\partial\operatorname{bar}` on functions is the $`(0,1)`-part of the canonical connection of
the trivial bundle. -/
theorem dbarFunction_eq_zeroOnePart_trivial :
    j.dbarFunction (F := F) = fun σ x ↦
      j.zeroOnePart (V := Bundle.Trivial M F) (CovariantDerivative.trivial (I := I) F σ x) := by
  funext σ x
  rw [CovariantDerivative.trivial_apply]
  rfl

/-- $`\partial\operatorname{bar}` on functions is a real Cauchy–Riemann operator on the trivial
bundle: its values are $`(0,1)`-forms, and
$`\partial\operatorname{bar}(g(\sigma)) = g \partial\operatorname{bar}(\sigma) + (\partial\operatorname{bar}(g)) \otimes \sigma`
for real valued $`g`. -/
theorem isRealCauchyRiemannOperator_dbarFunction :
    IsRealCauchyRiemannOperator F j (V := Bundle.Trivial M F) j.dbarFunction := by
  rw [dbarFunction_eq_zeroOnePart_trivial]
  exact (CovariantDerivative.trivial (I := I) (M := M) F).isCovariantDerivativeOnUniv
    |>.isRealCauchyRiemannOperator_zeroOnePart j

/-- $`\partial\operatorname{bar}` on functions is a complex linear operator on the trivial bundle.
-/
theorem isComplexLinearOperator_dbarFunction :
    IsComplexLinearOperator F (V := Bundle.Trivial M F) j.dbarFunction := by
  rw [dbarFunction_eq_zeroOnePart_trivial]
  refine (CovariantDerivative.trivial (I := I) (M := M) F).isCovariantDerivativeOnUniv
    |>.isComplexLinearOperator_zeroOnePart j fun σ x hσ ↦ ?_
  rw [Trivial.mdifferentiableAt_section_iff] at hσ
  simp only [CovariantDerivative.trivial_apply]
  exact mvfderiv_const_smul hσ Complex.I

/-- Multiplying a $`(0,1)`-form by the conjugate coefficient gives a $`(0,1)`-form. -/
theorem isZeroOneForm_conjSMulForm (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (hη : ∀ x, j.IsZeroOneForm (V := Trivial M ℂ) (η x)) (x : M) (ξ : ℂ) :
    j.IsZeroOneForm (V := Trivial M ℂ) (conjSMulForm η x ξ) := by
  refine isZeroOneForm_iff.2 fun v ↦ ?_
  rw [conjSMulForm_apply, smul_apply, isZeroOneForm_iff.1 (hη x) v, smul_neg, smul_comm]
  simp only [smul_apply]

/-- $`\partial\operatorname{bar}(\sigma) + \operatorname{conj}(\sigma) \cdot \eta` is a real
Cauchy–Riemann operator when {lean}`η` is a $`(0,1)`-form. -/
theorem isRealCauchyRiemannOperator_dbarFunction_add_conjSMulForm
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (hη : ∀ x, j.IsZeroOneForm (V := Trivial M ℂ) (η x)) :
    IsRealCauchyRiemannOperator ℂ j (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) := by
  simpa only [conjSMulForm_apply] using
    j.isRealCauchyRiemannOperator_dbarFunction.add_zeroOrder (conjSMulForm η)
      (j.isZeroOneForm_conjSMulForm η hη)

/-- The complex-linear part of
$`\partial\operatorname{bar}(\sigma) + \operatorname{conj}(\sigma) \cdot \eta` is
$`\partial\operatorname{bar}`, for every function {lean}`σ`, including at points where it is not
differentiable. -/
@[simp]
theorem sectionComplexLinearPart_dbarFunction_add_conjSMulForm
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (σ : M → ℂ) (x : M) :
    sectionComplexLinearPart (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) σ x = j.dbarFunction σ x := by
  have hi := conjSMulForm_complex_I_smul η x (σ x)
  simp only [conjSMulForm_apply] at hi
  rw [sectionComplexLinearPart_apply, dbarFunction_const_smul, Pi.smul_apply, hi]
  simp only [smul_add, smul_neg, smul_smul Complex.I Complex.I, Complex.I_mul_I]
  module

/-- The operator $`\partial\operatorname{bar}(\sigma) + \operatorname{conj}(\sigma) \cdot \eta` is
complex linear exactly when the coefficient form vanishes everywhere. This includes the empty
manifold. -/
theorem isComplexLinearOperator_dbarFunction_add_conjSMulForm_iff
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) :
    IsComplexLinearOperator ℂ (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) ↔ ∀ x, η x = 0 := by
  constructor
  · intro h x
    have hσ : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun _ : M ↦ (1 : ℂ)) x := mdifferentiableAt_const
    have h₁ := (h.sectionComplexLinearPart_eq
      (Trivial.mdifferentiableAt_section_iff.2 hσ)).symm.trans
        (j.sectionComplexLinearPart_dbarFunction_add_conjSMulForm η (fun _ ↦ (1 : ℂ)) x)
    have h₂ : starRingEnd ℂ 1 • η x = 0 := add_eq_left.1 h₁
    simpa only [map_one, one_smul] using h₂
  · intro hη
    have heq : (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) = j.dbarFunction := by
      funext σ x
      ext v
      simp only [add_apply, smul_apply, hη, zero_apply, smul_zero, add_zero]
    rw [heq]
    exact j.isComplexLinearOperator_dbarFunction

/-- The antilinear zeroth-order part of
$`\partial\operatorname{bar}(\sigma) + \operatorname{conj}(\sigma) \cdot \eta` in McDuff–Salamon
Exercise C.1.7 is $`\xi \mapsto \operatorname{conj}(\xi) \cdot \eta`. -/
@[simp]
theorem antilinearPart_dbarFunction_add_conjSMulForm
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (hD : IsRealCauchyRiemannOperator ℂ j (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x)) (x : M) :
    hD.antilinearPart x = conjSMulForm η x :=
  hD.antilinearPart_eq_of_eq_add j.isComplexLinearOperator_dbarFunction (conjSMulForm η)
    (conjSMulForm_complex_I_smul η) (fun _ _ _ ↦ by rw [conjSMulForm_apply]) x

/-- $`\partial\operatorname{bar}` on functions is smooth: it sends $`C^{n + 1}` functions to $`C^n`
sections of the bundle $`\operatorname{Hom}(TM, M \times F)`. -/
theorem contMDiffCovariantDerivativeOn_dbarFunction
    {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiffCovariantDerivativeOn F n (V := Bundle.Trivial M F) j.dbarFunction Set.univ := by
  rw [dbarFunction_eq_zeroOnePart_trivial]
  have htriv : (CovariantDerivative.trivial (I := I) (M := M) F).ContMDiffCovariantDerivative n :=
    inferInstance
  exact htriv.contMDiff.zeroOnePart j hn

/-- The operator $`\partial \sigma = (d\sigma)^{1,0} = d\sigma - \partial\operatorname{bar}(\sigma)`
on functions $`\sigma : M \to F` into a complex normed space:
$`\partial \sigma(v) = \frac{1}{2}(d\sigma(v) - i \cdot d\sigma(j(v)))`
({forward}`TauCeti.SmoothAlmostComplexStructure.delFunction_apply`). -/
def delFunction (σ : M → F) (x : M) : TangentSpace I x →L[ℝ] F :=
  mvfderiv I σ x - j.dbarFunction σ x

/-- $`\partial \sigma` is the differential $`d\sigma` minus $`\partial\operatorname{bar}(\sigma)`.
-/
theorem delFunction_eq_sub (σ : M → F) (x : M) :
    j.delFunction σ x = mvfderiv I σ x - j.dbarFunction σ x := by
  rw [delFunction]

theorem delFunction_apply (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.delFunction σ x v =
      (2⁻¹ : ℝ) • (mvfderiv I σ x v - Complex.I • mvfderiv I σ x (j x v)) :=
  ((sub_apply _ _ v).trans (congrArg (mvfderiv I σ x v - ·) (j.dbarFunction_apply σ x v))).trans
    (by module)

/-- The differential splits as $`d\sigma = \partial \sigma + \partial\operatorname{bar}(\sigma)`. -/
@[simp]
theorem delFunction_add_dbarFunction (σ : M → F) (x : M) :
    j.delFunction σ x + j.dbarFunction σ x = mvfderiv I σ x :=
  sub_add_cancel _ _

/-- $`\partial` vanishes on constant functions. -/
@[simp]
theorem delFunction_const (c : F) (x : M) : j.delFunction (fun _ ↦ c) x = 0 := by
  rw [delFunction, dbarFunction_const, mvfderiv_const, sub_zero]

/-- $`\partial` vanishes on the zero function. -/
@[simp]
theorem delFunction_zero (x : M) : j.delFunction (0 : M → F) x = 0 :=
  j.delFunction_const 0 x

/-- $`\partial` on functions is additive on functions differentiable at the point. -/
theorem delFunction_add {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.delFunction (σ + τ) x = j.delFunction σ x + j.delFunction τ x := by
  rw [delFunction, mvfderiv_add hσ hτ, dbarFunction_add j hσ hτ, delFunction, delFunction,
    add_sub_add_comm]

/-- $`\partial` on functions commutes with multiplication by a constant scalar, such as a real or a
complex number. -/
@[simp]
theorem delFunction_const_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [SMulCommClass ℂ R F] [ContinuousConstSMul R F] (c : R) (σ : M → F)
    (x : M) : j.delFunction (c • σ) x = c • j.delFunction σ x := by
  rw [delFunction, delFunction, mvfderiv_const_smul_field, dbarFunction_const_smul, smul_sub]

/-- $`\partial` on functions commutes with negation. -/
@[simp]
theorem delFunction_neg (σ : M → F) (x : M) : j.delFunction (-σ) x = -j.delFunction σ x := by
  simpa using j.delFunction_const_smul (-1 : ℝ) σ x

/-- $`\partial` on functions commutes with subtraction of functions differentiable at the point. -/
theorem delFunction_sub {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.delFunction (σ - τ) x = j.delFunction σ x - j.delFunction τ x := by
  rw [delFunction, mvfderiv_sub hσ hτ, dbarFunction_sub j hσ hτ, delFunction, delFunction,
    sub_sub_sub_comm]

/-- $`\partial` on functions is a complex linear operator on the trivial bundle. -/
theorem isComplexLinearOperator_delFunction :
    IsComplexLinearOperator F (V := Bundle.Trivial M F) j.delFunction where
  add hσ hσ' := by
    rw [Trivial.mdifferentiableAt_section_iff] at hσ hσ'
    exact j.delFunction_add hσ hσ'
  smul_const a _ _ _ := j.delFunction_const_smul a _ _
  complex_I_smul _ := j.delFunction_const_smul Complex.I _ _

/-- $`\partial` on functions is smooth: it sends $`C^{n + 1}` functions to $`C^n` sections of the
bundle $`\operatorname{Hom}(TM, M \times F)`. -/
theorem contMDiffCovariantDerivativeOn_delFunction
    {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiffCovariantDerivativeOn F n (V := Bundle.Trivial M F) j.delFunction Set.univ where
  contMDiff {σ} hσ := by
    have htriv : (CovariantDerivative.trivial (I := I) (M := M) F).ContMDiffCovariantDerivative n :=
      inferInstance
    have hd := htriv.contMDiff.contMDiff hσ
    refine (hd.sub_section ((j.contMDiffCovariantDerivativeOn_dbarFunction hn).contMDiff
      hσ)).congr fun y _ ↦ ?_
    rw [Pi.sub_apply, CovariantDerivative.trivial_apply, delFunction]

/-- The Leibniz rule for $`\partial` on functions:
$`\partial (f \sigma) = f \partial \sigma + (\partial f) \otimes \sigma` for a complex valued
function {lean}`f`, at a point where {lean}`f` and {lean}`σ` are differentiable. -/
theorem delFunction_smul {f : M → ℂ} {σ : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x) :
    j.delFunction (f • σ) x =
      f x • j.delFunction σ x + (j.delFunction f x).smulRight (σ x) := by
  ext v
  rw [delFunction, sub_apply, mvfderiv_smul_algebra hf hσ, dbarFunction_smul j hf hσ]
  simp only [delFunction, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_sub, sub_smul]
  abel

/-- $`\partial \sigma` is a $`(1,0)`-form: it is complex linear,
$`\partial \sigma(j(v)) = i \cdot \partial \sigma(v)`. -/
@[simp]
theorem delFunction_apply_almostComplex (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.delFunction σ x (j x v) = Complex.I • j.delFunction σ x v := by
  rw [delFunction, dbarFunction, sub_apply, sub_apply, zeroOnePart_apply, zeroOnePart_apply,
    apply_apply, map_neg]
  simp only [smul_sub, smul_add, smul_neg, smul_comm Complex.I (2⁻¹ : ℝ),
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
  module

/-- The operator $`\partial` on functions into a nonzero complex normed space, over a nonempty
manifold of positive dimension, is not a real Cauchy–Riemann operator: its values are not all
$`(0,1)`-forms. -/
theorem not_isRealCauchyRiemannOperator_delFunction [Nontrivial E] [Nontrivial F] [Nonempty M] :
    ¬IsRealCauchyRiemannOperator F j (V := Bundle.Trivial M F) j.delFunction := by
  -- Read `z = f (φ y) • w` in the chart `φ` at `x₀`, for a real linear form `f` and `w ≠ 0`. If
  -- `∂ z` were a `(0,1)`-form at `x₀` it would vanish, being a `(1,0)`-form, so `dz = ∂bar z`
  -- would be a `(0,1)`-form; but `dz (j v) = f (j v) • w` is not `-(i • f v • w)` if `f v ≠ 0`.
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  set z : M → F := f.smulRight w ∘ extChartAt I x₀
  have hdz (u : TangentSpace I x₀) : mvfderiv I z x₀ u = f u • w := by
    rw [ContinuousLinearMap.mvfderiv_comp_apply _
      (mdifferentiableAt_extChartAt (mem_chart_source H x₀)),
      mvfderiv_apply_of_eventuallyEq_extChartAt .rfl]
    -- The tangent vector `u` is read as a vector of the model space `E`.
    rfl
  have hdel (u : TangentSpace I x₀) : j.delFunction z x₀ u = 0 := by
    have h₁ := isZeroOneForm_iff.1 (h.isZeroOneForm z x₀) u
    rw [delFunction_apply_almostComplex, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero,
      smul_eq_zero] at h₁
    simpa [Complex.I_ne_zero] using h₁
  have hdbar (u : TangentSpace I x₀) : j.dbarFunction z x₀ u = f u • w := by
    rw [← hdz, ← delFunction_add_dbarFunction, add_apply, hdel, zero_add]
  have h₂ := dbarFunction_apply_almostComplex j z x₀ v
  rw [hdbar (j x₀ v), hdbar v] at h₂
  have h₃ : ((f (j x₀ v) : ℂ) + Complex.I * f v) • w = 0 := by
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, h₂, neg_add_cancel]
  have h₄ := congrArg Complex.im ((smul_eq_zero.1 h₃).resolve_right hw)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at h₄
  rw [hf, RCLike.ofReal_real_eq_id, id, norm_eq_zero] at h₄
  exact hv h₄

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Functions on a complex manifold -/

/-- On a complex manifold {lean}`M`, at a point where a function $`\sigma : M \to F` is real
differentiable, $`\partial\operatorname{bar}(\sigma)` vanishes exactly when {lean}`σ` is holomorphic
there. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_eq_zero_iff {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {σ : M → F}
    {x : M} (hσ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) σ x) :
    (ofComplexManifold E M).dbarFunction σ x = 0 ↔ MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) σ x := by
  rw [dbarFunction_eq_zero_iff_isPseudoholomorphicAt _ hσ,
    isPseudoholomorphicAt_ofComplexManifold_iff]

/-- *$`\partial\operatorname{bar}` of a holomorphic family of complex linear maps applied to a
function.* On a complex manifold, if {lean}`A` is a family of continuous complex linear maps
$`F \to F'` which is holomorphic at {lean}`x`, then
$`\partial\operatorname{bar}(z \mapsto A(z)(g(z))) = A(x) \circ \partial\operatorname{bar}(g)` at
{lean}`x` for every {lean}`g` real differentiable at {lean}`x`: the variation of {lean}`A` is
complex linear, so it has no $`(0,1)`-part. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_clm_apply {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] {A : M → F →L[ℂ] F'} {g : M → F} {x : M}
    (hA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F') A x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g x) :
    (ofComplexManifold E M).dbarFunction (fun z ↦ A z (g z)) x =
      ((A x).restrictScalars ℝ).comp ((ofComplexManifold E M).dbarFunction g x) := by
  set j := ofComplexManifold E M
  -- Read `A` as a real differentiable family `B` of real linear maps.
  have hAℝ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F') A x := by
    simpa only [modelWithCornersSelf_restrictScalars] using hA.restrictScalars ℝ
  set B : M → F →L[ℝ] F' := fun z ↦ (A z).restrictScalars ℝ
  have hB : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F') B x :=
    (ContinuousLinearMap.restrictScalarsL ℂ F F' ℝ ℝ).mdifferentiableAt.comp x hAℝ
  -- For a fixed vector `w`, the map `z ↦ A z w` is holomorphic, so its `∂bar` vanishes.
  have hAw (w : F) : j.dbarFunction (fun z ↦ B z w) x = 0 := by
    have hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F') (fun z ↦ A z w) x :=
      (ContinuousLinearMap.apply ℂ F' w).mdifferentiableAt.comp x hA
    have hcℝ := hc.restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hcℝ
    exact (dbarFunction_ofComplexManifold_eq_zero_iff hcℝ).2 hc
  ext v
  have h₁ := mvfderiv_clm_apply hB hg v
  have h₂ := mvfderiv_clm_apply hB hg (j x v)
  have h₃ := DFunLike.congr_fun (hAw (g x)) v
  rw [dbarFunction_apply, mvfderiv_clm_apply_const hB, mvfderiv_clm_apply_const hB] at h₃
  -- The product rule `mvfderiv_clm_apply` is stated for the real linear family `B`, which agrees
  -- with `A` pointwise; restate the goal through `B`.
  change j.dbarFunction (fun z ↦ B z (g z)) x v = _
  rw [dbarFunction_apply, h₁, h₂, ContinuousLinearMap.comp_apply, dbarFunction_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearMapClass.map_smul_of_tower (A x), map_add,
    map_smul]
  -- The terms carrying the variation of `A` form `∂bar (z ↦ A z (g x))`, which vanishes; `h₃`
  -- reads its value at `v` as the zero form applied to `v`, which is `0`.
  rw [zero_apply] at h₃
  linear_combination (norm := module) h₃

/-! ### Functions on a complex normed space -/

section ComplexNormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- On a complex normed space {lean}`E`, with multiplication by $`i` as its almost complex
structure, $`\partial\operatorname{bar}` on functions is the conjugate Wirtinger derivative. -/
@[simp]
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply (σ : E → F)
    (x v : E) :
    (ofComplexManifold E E).dbarFunction σ x v = conjWirtingerDeriv σ x v := by
  refine ((ofComplexManifold E E).dbarFunction_apply σ x v).trans ?_
  rw [ofComplexManifold_apply, conjWirtingerDeriv_apply, mvfderiv_eq_fderiv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  -- `mvfderiv_eq_fderiv_apply` cannot rewrite here: its vector lives in the type synonym
  -- `TangentSpace 𝓘(ℝ, E) x` of `E`, and composing with `fromTangentSpace`, the identity of `E`,
  -- is the identity.
  rfl

/-- On a complex normed space {lean}`E`, with multiplication by $`i` as its almost complex
structure, $`\partial` on functions is the Wirtinger derivative. -/
@[simp]
theorem SmoothAlmostComplexStructure.delFunction_ofComplexManifold_self_apply (σ : E → F)
    (x v : E) :
    (ofComplexManifold E E).delFunction σ x v = wirtingerDeriv σ x v := by
  refine ((ofComplexManifold E E).delFunction_apply σ x v).trans ?_
  rw [ofComplexManifold_apply, wirtingerDeriv_apply, mvfderiv_eq_fderiv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  -- As for `dbarFunction_ofComplexManifold_self_apply`, `fromTangentSpace` is the identity of `E`.
  rfl

end ComplexNormedSpace

end TauCeti
