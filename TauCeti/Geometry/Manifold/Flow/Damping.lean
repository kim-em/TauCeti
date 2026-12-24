/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.Reparam
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Damping a vector field to make it complete

The negative gradient flow of a proper function bounded below need not be complete: for
$`f x = x^2 + x^4` on $`\mathbb{R}` with the Euclidean metric, the trajectory through $`1` escapes
to infinity in finite backward time
({name (scope := "TauCeti.Examples.Analysis.Calculus.Morse.NoncompactLine")}`TauCeti.NoncompactLineExample.exists_isIntegralCurveOn_Icc_iff`).
Completeness is restored by slowing the field down where $`f` changes fast along it. This file does
so without changing the field near its zeros.

The *damping factor* $`\operatorname{rateDamping}(s) = (1 + \tau(s^2 - 1) s^2)^{-1}`, where $`\tau`
is Mathlib's smooth transition function {name}`Real.smoothTransition`, is a smooth function of $`s`
with values in $`(0, 1]`, equal to $`1` for $`|s| \le 1`, and such that
{forward_lean (ns := TauCeti)}`|s * rateDamping s| ≤ 2`. For a function $`f : M \to \mathbb{R}` and
a vector field $`v`, the *damped field*

$`\operatorname{rateDampedField}(f, v, x) = \operatorname{rateDamping}(df_x(v(x))) \cdot v(x)`

is a positive multiple of $`v`, equal to $`v` wherever $`|df(v)| \le 1`, in particular near the
zeros of $`v` and near the critical points of $`f`. Along it $`f` changes at rate at most $`2`, so
it is complete as soon as $`f` is proper ({forward}`TauCeti.isCompleteVectorField_rateDampedField`),
by the completeness criterion
{name}`TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`. It is $`C^n` when $`f` is
$`C^{n+1}` and $`v` is $`C^n`. Since it is a positive multiple of $`v` with factor at most $`1`,
every global integral curve of $`v` is reparametrized by an order automorphism of $`\mathbb{R}` into
an integral curve of the damped field
({forward}`IsMIntegralCurve.exists_orderIso_isMIntegralCurve_comp_rateDampedField`), with the same
image run in the same direction and the same limits at $`\pm\infty`.

This is the rescaling to a complete pseudo-gradient used to run Morse theory on noncompact
manifolds with a proper Morse function.

## Main declarations

* {forward}`TauCeti.rateDamping`: the damping factor, with
  {forward (full := TauCeti.rateDamping_pos)}`rateDamping_pos`,
  {forward (full := TauCeti.rateDamping_le_one)}`rateDamping_le_one`,
  {forward (full := TauCeti.rateDamping_of_abs_le_one)}`rateDamping_of_abs_le_one`,
  {forward (full := TauCeti.abs_mul_rateDamping_le_two)}`abs_mul_rateDamping_le_two` and
  {forward (full := TauCeti.contDiff_rateDamping)}`contDiff_rateDamping`.
* {forward}`TauCeti.rateDampedField`: the damped field $`\operatorname{rateDamping}(df(v)) \cdot v`.
* {forward}`TauCeti.rateDampedField_of_abs_le_one`: it agrees with $`v` where $`|df(v)| \le 1`.
* {forward}`TauCeti.mvfderiv_rateDampedField`,
  {forward}`TauCeti.abs_mvfderiv_rateDampedField_le_two`: the rate of change of $`f` along it is
  $`\operatorname{rateDamping}(df(v)) \cdot df(v)`, at most $`2` in absolute value.
* {forward}`TauCeti.contMDiff_rateDampedField`: it is $`C^n` when $`f` is $`C^{n+1}` and $`v` is
  $`C^n`.
* {forward}`TauCeti.isCompleteVectorField_rateDampedField`: it is complete when $`f` is proper.
* {forward}`IsMIntegralCurve.exists_orderIso_isMIntegralCurve_comp_rateDampedField`: global integral
  curves of $`v` are reparametrized integral curves of the damped field.

## References

* J. Milnor, _Morse theory_, Annals of Mathematics Studies *51*, Princeton University Press,
  1963, Lemma 2.4 and the proof of Theorem 3.1 (multiplying a gradient field by a function to
  control its flow, and completeness of compactly supported fields).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The damping factor -/

/-- The *damping factor* $`s \mapsto (1 + \tau(s^2 - 1) s^2)^{-1}`, where
{forward_lean}`τ = Real.smoothTransition` vanishes on $`(-\infty, 0]` and equals $`1` on
$`[1, \infty)`. It is smooth, takes values in $`(0, 1]`, equals $`1` for $`|s| \le 1` and equals
$`(1 + s^2)^{-1}` for $`s^2 \ge 2`, so that {forward_lean (ns := TauCeti)}`|s * rateDamping s| ≤ 2`.
-/
def rateDamping (s : ℝ) : ℝ :=
  (1 + Real.smoothTransition (s ^ 2 - 1) * s ^ 2)⁻¹

theorem rateDamping_def (s : ℝ) :
    rateDamping s = (1 + Real.smoothTransition (s ^ 2 - 1) * s ^ 2)⁻¹ :=
  (rfl)

/-- The denominator of the damping factor is at least $`1`. -/
private theorem one_le_one_add_smoothTransition_mul (s : ℝ) :
    1 ≤ 1 + Real.smoothTransition (s ^ 2 - 1) * s ^ 2 :=
  le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg s))

theorem rateDamping_pos (s : ℝ) : 0 < rateDamping s :=
  inv_pos.2 (zero_lt_one.trans_le (one_le_one_add_smoothTransition_mul s))

theorem rateDamping_le_one (s : ℝ) : rateDamping s ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_one_add_smoothTransition_mul s)

/-- The damping factor is $`1` on $`[-1, 1]`. -/
theorem rateDamping_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : rateDamping s = 1 := by
  have hs2 : s ^ 2 - 1 ≤ 0 := by
    rw [sub_nonpos, ← sq_abs]
    exact pow_le_one₀ (abs_nonneg s) hs
  rw [rateDamping, Real.smoothTransition.zero_of_nonpos hs2, zero_mul, add_zero, inv_one]

/-- *The damping bound* {forward_lean (ns := TauCeti)}`|s * rateDamping s| ≤ 2`. For $`s^2 \le 4`
this follows from {lean}`rateDamping s ≤ 1`, and for $`s^2 \ge 2` the factor is $`(1 + s^2)^{-1}`.
-/
theorem abs_mul_rateDamping_le_two (s : ℝ) : |s * rateDamping s| ≤ 2 := by
  rw [abs_mul, abs_of_pos (rateDamping_pos s)]
  rcases le_or_gt (s ^ 2) 4 with hs | hs
  · have hs' : |s| ≤ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    nlinarith [rateDamping_le_one s, rateDamping_pos s, abs_nonneg s]
  · rw [rateDamping, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [sq_abs s, abs_nonneg s]

theorem contDiff_rateDamping {n : ℕ∞} : ContDiff ℝ n rateDamping :=
  (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.pow 2).sub contDiff_const)).mul (contDiff_id.pow 2))).inv
    fun s ↦ (zero_lt_one.trans_le (one_le_one_add_smoothTransition_mul s)).ne'

/-! ### The damped field -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {v : (x : M) → TangentSpace I x}

variable (I) in
/-- The *damped field* $`\operatorname{rateDamping}(df(v)) \cdot v` of a vector field {lean}`v` with
respect to a function {lean}`f`: a positive multiple of {lean}`v`, equal to {lean}`v` where
$`|df(v)| \le 1`, along which {lean}`f` changes at rate at most $`2`. -/
def rateDampedField (f : M → ℝ) (v : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  rateDamping (mvfderiv I f x (v x)) • v x

theorem rateDampedField_apply (x : M) :
    rateDampedField I f v x = rateDamping (mvfderiv I f x (v x)) • v x :=
  (rfl)

/-- The damped field agrees with {lean}`v` where $`|df(v)| \le 1`, in particular at the zeros of
{lean}`v` and at the critical points of {lean}`f`. -/
theorem rateDampedField_of_abs_le_one {x : M} (hx : |mvfderiv I f x (v x)| ≤ 1) :
    rateDampedField I f v x = v x := by
  rw [rateDampedField_apply, rateDamping_of_abs_le_one hx, one_smul]

/-- The damped field vanishes exactly where {lean}`v` does. -/
@[simp]
theorem rateDampedField_eq_zero_iff {x : M} : rateDampedField I f v x = 0 ↔ v x = 0 := by
  rw [rateDampedField_apply, smul_eq_zero, or_iff_right (rateDamping_pos _).ne']

/-- The derivative of {lean}`f` along the damped field is the damped derivative along {lean}`v`. -/
theorem mvfderiv_rateDampedField (x : M) :
    mvfderiv I f x (rateDampedField I f v x) =
      rateDamping (mvfderiv I f x (v x)) * mvfderiv I f x (v x) := by
  rw [rateDampedField_apply, map_smul, smul_eq_mul]

/-- {lean}`f` changes at rate at most $`2` along the damped field. -/
theorem abs_mvfderiv_rateDampedField_le_two (x : M) :
    |mvfderiv I f x (rateDampedField I f v x)| ≤ 2 := by
  rw [mvfderiv_rateDampedField, mul_comm]
  exact abs_mul_rateDamping_le_two _

/-- The damped field is $`C^n` when {lean}`f` is $`C^{n+1}` and {lean}`v` is $`C^n`. -/
theorem contMDiff_rateDampedField [IsManifold I 1 M] {n : ℕ∞}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f)
    (hv : ContMDiff I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, rateDampedField I f v x⟩ : TangentBundle I M)) := by
  have hdf : ContMDiff I 𝓘(ℝ) n (fun x ↦ mvfderiv I f x (v x)) :=
    (hf.contMDiff_mvfderiv_apply le_rfl).comp hv
  exact (contDiff_rateDamping.comp_contMDiff hdf).smul_section hv

/-- *The damped field of a proper function is complete.* If {lean}`f` is proper and $`C^2` and
{lean}`v` is $`C^1`, then {lean}`f` changes at rate at most $`2` along
$`\operatorname{rateDamping}(df(v)) \cdot v`, so this field is complete by
{name}`TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`. No lower bound on {lean}`f`
and no growth condition on {lean}`v` is needed. -/
theorem isCompleteVectorField_rateDampedField [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] (hfp : IsProperMap f)
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    IsCompleteVectorField (rateDampedField I f v) :=
  isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le
    (contMDiff_rateDampedField (n := 1) hf hv) hfp (hf.mdifferentiable (by norm_num))
    abs_mvfderiv_rateDampedField_le_two

end TauCeti

open TauCeti in
/-- *The damped field has the trajectories of {lean}`v`.* If {lean}`f` is $`C^1` and {lean}`v` is
continuous, every global integral curve {lean}`γ` of {lean}`v` becomes an integral curve of the
damped field $`\operatorname{rateDamping}(df(v)) \cdot v` after an increasing change of time
$`\psi : \mathbb{R} \simeq o \mathbb{R}` fixing $`0`. So $`\gamma \circ \psi` has the image of
{lean}`γ`, runs in the same direction, and has the same limits at $`\pm\infty`. -/
theorem IsMIntegralCurve.exists_orderIso_isMIntegralCurve_comp_rateDampedField
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {f : M → ℝ} {v : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hv : ContMDiff I I.tangent 0 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurve γ v) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ IsMIntegralCurve (γ ∘ ψ) (rateDampedField I f v) :=
  hγ.exists_orderIso_isMIntegralCurve_comp
    ((contDiff_rateDamping (n := 0)).continuous.comp
      (((hf.contMDiff_mvfderiv_apply (m := 0) (by simp)).comp hv).continuous.comp hγ.continuous))
    (fun _ ↦ rateDamping_pos _) (fun _ ↦ rateDamping_le_one _) fun _ ↦ rateDampedField_apply _
